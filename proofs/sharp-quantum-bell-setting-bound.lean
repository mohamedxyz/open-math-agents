import OMAStatements.S_sharp_quantum_bell_setting_bound
import Mathlib

/-!
# The Bell locality setting bound is sharp for finite-dimensional quantum behaviors

For all `X, A, B ≥ 2` and `K = A^X - X (A-1)` there is a finite-dimensional quantum behavior that is
nonlocal on Bob's `K` settings and local after deleting any one of them.

## Proof
* `Facet` packages a Bell inequality `F = g + ∑ y, b_y l_y ≥ 0` with `g`, `l_y` additive in Alice's
  response string, `g = -∑ y, min 0 l_y`, a rigidity property, and a two-qubit violation.
* `Facet.pair_cF_q`: a maximally entangled qubit pair gives `F = -1/5`, by reduction to CHSH.
* `Facet.key`, `Facet.coeffs`: after deleting any setting, the quantum behavior is a real combination
  of the saturating deterministic strategies. Dually, a functional vanishing on them vanishes on it.
* `sharp_of_facet`: mix the uniform average of the saturating strategies with a small weight `ε` of
  the quantum behavior. The mixture is quantum, has `F = -ε/5 < 0`, and all weights of the local
  models after a deletion are nonnegative.
* `facet2` (two settings for Alice) and `facetM` (at least three) supply the data.

## Credit
The bound, the question and the facets are from E. Zambrini Cruzeiro and N. Gisin, arXiv:2611.37893.
No priority is claimed. The positive answer was public before this file: J. Brox, J. Nasser
(doi:10.5281/zenodo.25050734), V. Levin and Z. He, as credited in arXiv:2612.25647, and the Lean
developments by M. Delfin and J. Li (github.com/marchonmarchon/quantum-bell-sharpness) and
github.com/riderdecade/bell-setting-bound. The first proof merged here is by @chelindos-eng (PR 371160);
this file is a shorter replacement. This formalization was written separately, with AI
assistance, and copies no code from them.
-/

namespace BellSharp
open scoped BigOperators ComplexOrder
open Matrix Finset

noncomputable section
open Classical

/-! ### Linear algebra: a span criterion -/

theorem exists_coeffs {I J : Type*} [Fintype I] [Fintype J] (v : I → J → ℝ) (q : J → ℝ)
    (h : ∀ c : J → ℝ, (∀ i, ∑ j, c j * v i j = 0) → ∑ j, c j * q j = 0) :
    ∃ t : I → ℝ, ∀ j, ∑ i, t i * v i j = q j := by
  have key : q ∈ Submodule.span ℝ (Set.range v) := by
    by_contra hn
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem hn
    have hrep : ∀ u : J → ℝ, φ u = ∑ j, φ (Pi.single j 1) * u j := by
      intro u
      conv_lhs => rw [pi_eq_sum_univ' u]
      simp [map_sum, mul_comm]
    apply hφ
    rw [hrep]
    apply h
    intro i
    rw [← hrep]
    exact hker (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 key
  refine ⟨t, fun j => ?_⟩
  have := congrFun ht j
  simpa [Finset.sum_apply] using this

/-! ### Additive functions on Alice's response strings -/

variable {ι A Y B : Type*} [Fintype ι] [Fintype A] [Fintype Y] [Fintype B]

/-- The additive function on strings with coefficients `u`. -/
def val (u : ι → A → ℝ) (α : ι → A) : ℝ := ∑ x, u x (α x)

theorem val_update (u : ι → A → ℝ) (α : ι → A) (x : ι) (a : A) :
    val u (Function.update α x a) = val u α + (u x a - u x (α x)) := by
  unfold val
  rw [← Finset.add_sum_erase _ _ (mem_univ x), ← Finset.add_sum_erase _ (fun k => u k (α k)) (mem_univ x)]
  have : ∑ k ∈ univ.erase x, u k (Function.update α x a k) = ∑ k ∈ univ.erase x, u k (α k) :=
    sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
  rw [this, Function.update_self]; ring

theorem additive_zero [Nonempty A] (u m : ι → A → ℝ) (M : ℝ) (hu : ∀ α, val u α = 0)
    (hm : ∀ x, ∑ a, m x a = M) : ∑ x, ∑ a, u x a * m x a = 0 := by
  obtain ⟨z⟩ := ‹Nonempty A›
  have hc : ∀ x a, u x a = u x z := by
    intro x a
    have h := val_update u (fun _ => z) x a
    rw [hu, hu] at h; linarith
  have h0 : ∑ x, u x z = 0 := hu fun _ => z
  calc ∑ x, ∑ a, u x a * m x a = ∑ x, u x z * M := by
        refine sum_congr rfl fun x _ => ?_
        rw [← hm x, mul_sum]; exact sum_congr rfl fun a _ => by rw [hc x a]
    _ = 0 := by rw [← sum_mul, h0, zero_mul]

/-! ### Two-qubit effects -/

abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

/-- `⟨φ⁺| m ⊗ n |φ⁺⟩` for real matrices. -/
def T (m n : M2) : ℝ := (∑ i, ∑ j, m i j * n i j) / 2

def P : M2 := !![0, 0; 0, 1]
def Q : M2 := !![1/2, -1/2; -1/2, 1/2]
def N1 : M2 := !![9/10, 3/10; 3/10, 1/10]
def N2 : M2 := !![9/10, -3/10; -3/10, 1/10]

/-- Real orthogonal projection. -/
def Proj (m : M2) : Prop := mᵀ = m ∧ m * m = m

theorem proj_zero : Proj 0 := by simp [Proj]
theorem proj_one : Proj 1 := by simp [Proj]
theorem Proj.compl {m : M2} (h : Proj m) : Proj (1 - m) := by
  refine ⟨by simp [h.1], ?_⟩
  simp [sub_mul, mul_sub, h.2]
theorem proj_P : Proj P := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply]
theorem proj_Q : Proj Q := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply]
theorem proj_N1 : Proj N1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [N1, Matrix.mul_apply]
theorem proj_N2 : Proj N2 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [N2, Matrix.mul_apply]

theorem T_add_left (m m' n : M2) : T (m + m') n = T m n + T m' n := by
  simp only [T, Matrix.add_apply, Fin.sum_univ_two]; ring
theorem T_sub_left (m m' n : M2) : T (m - m') n = T m n - T m' n := by
  simp only [T, Matrix.sub_apply, Fin.sum_univ_two]; ring
theorem T_sub_right (m n n' : M2) : T m (n - n') = T m n - T m n' := by
  simp only [T, Matrix.sub_apply, Fin.sum_univ_two]; ring
@[simp] theorem T_zero_left (n : M2) : T 0 n = 0 := by simp [T]
@[simp] theorem T_zero_right (n : M2) : T n 0 = 0 := by simp [T]
theorem T_one_one : T 1 1 = 1 := by simp [T, Fin.sum_univ_two]
theorem T_sum_left {S : Type*} (s : Finset S) (m : S → M2) (n : M2) :
    T (∑ a ∈ s, m a) n = ∑ a ∈ s, T (m a) n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, T_add_left, ih]

/-- Two-outcome measurement embedded in a larger outcome set. -/
def two (z o a : A) (m : M2) : M2 := if a = z then 1 - m else if a = o then m else 0

theorem two_proj (z o a : A) {m : M2} (h : Proj m) : Proj (two z o a m) := by
  unfold two; split_ifs
  exacts [h.compl, h, proj_zero]

theorem sum_two {z o : A} (hzo : z ≠ o) (u : A → ℝ) (m n : M2) :
    ∑ a, u a * T (two z o a m) n = u z * T 1 n + (u o - u z) * T m n := by
  have : ∀ a, u a * T (two z o a m) n =
      (if a = z then u z * T (1 - m) n else 0) + (if a = o then u o * T m n else 0) := by
    intro a; unfold two
    by_cases h1 : a = z
    · subst h1; simp [hzo]
    · by_cases h2 : a = o
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [sum_congr rfl fun a _ => this a, sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, if_true, T_sub_left]; ring

theorem sum_two_one {z o : A} (hzo : z ≠ o) (m n : M2) :
    ∑ a, T (two z o a m) n = T 1 n := by
  simpa using sum_two hzo (fun _ => 1) m n

theorem sum_two_mat {z o : A} (hzo : z ≠ o) (m : M2) : ∑ a, two z o a m = 1 := by
  have : ∀ a, two z o a m = (if a = z then 1 - m else 0) + (if a = o then m else 0) := by
    intro a; unfold two
    by_cases h1 : a = z
    · subst h1; simp [hzo]
    · by_cases h2 : a = o
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [sum_congr rfl fun a _ => this a, sum_add_distrib]
  simp

end
end BellSharp

namespace BellSharp
open scoped BigOperators ComplexOrder
open Matrix Finset OMA.S_sharp_quantum_bell_setting_bound
noncomputable section
open Classical

/-! ### Quantum realisation of finite mixtures of two-qubit strategies -/

/-- Block-diagonal complex matrix built from real two-by-two blocks. -/
def blk {J : Type*} (m : J → M2) : Matrix (J × Fin 2) (J × Fin 2) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then ((m p.1 p.2 q.2 : ℝ) : ℂ) else 0

theorem blk_psd {J : Type*} [Fintype J] (m : J → M2) (h : ∀ j, Proj (m j)) :
    (blk m).PosSemidef := by
  have e : blk m = (blk m)ᴴ * blk m := by
    ext ⟨j, s⟩ ⟨k, t⟩
    simp only [blk, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · by_cases hjk : j = k
      · subst hjk
        have h1 : ∀ a b, m j a b = m j b a := fun a b => congrFun (congrFun (h j).1 b) a
        have h2 := congrFun (congrFun (h j).2 s) t
        rw [Matrix.mul_apply] at h2
        simp only [if_true]
        rw [← h2]
        push_cast
        refine sum_congr rfl fun i _ => ?_
        rw [h1 s i]
        simp
      · simp [hjk]
    · intro b _ hb; simp [hb]
    · simp
  rw [e]; exact Matrix.posSemidef_conjTranspose_mul_self _

theorem blk_one {J : Type*} [Fintype J] : blk (fun _ : J => (1 : M2)) = 1 := by
  ext ⟨j, s⟩ ⟨k, t⟩
  by_cases h : j = k <;> by_cases h' : s = t <;> simp [blk, Matrix.one_apply, h, h']

theorem blk_sum {J S : Type*} [Fintype S] (m : S → J → M2) :
    ∑ a, blk (m a) = blk (fun j => ∑ a, m a j) := by
  ext p q
  simp only [blk, Matrix.sum_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- Unnormalised maximally entangled vector in block `j`. -/
def vec {J : Type*} (j : J) : (J × Fin 2) × (J × Fin 2) → ℂ :=
  fun p => if p.1.1 = j ∧ p.2.1 = j ∧ p.1.2 = p.2.2 then 1 else 0

def state {J : Type*} [Fintype J] (w : J → ℝ) :
    Matrix ((J × Fin 2) × (J × Fin 2)) ((J × Fin 2) × (J × Fin 2)) ℂ :=
  ∑ j, ((w j / 2 : ℝ) : ℂ) • Matrix.vecMulVec (vec j) (star (vec j))

theorem state_psd {J : Type*} [Fintype J] (w : J → ℝ) (h : ∀ j, 0 ≤ w j) :
    (state w).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun j _ => ?_
  refine (Matrix.posSemidef_vecMulVec_self_star (vec j)).smul ?_
  exact_mod_cast div_nonneg (h j) (by norm_num)

theorem state_trace {J : Type*} [Fintype J] (w : J → ℝ) (m n : J → M2) :
    (state w * Matrix.kroneckerMap (· * ·) (blk m) (blk n)).trace
      = ((∑ j, w j * T (m j) (n j) : ℝ) : ℂ) := by
  unfold state
  rw [Finset.sum_mul, Matrix.trace_sum]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have : (Matrix.vecMulVec (vec j) (star (vec j)) *
      Matrix.kroneckerMap (· * ·) (blk m) (blk n)).trace
      = ∑ s : Fin 2, ∑ t : Fin 2, ((m j s t * n j s t : ℝ) : ℂ) := by
    rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
    simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Pi.star_apply]
    simp only [Fintype.sum_prod_type, vec, blk, Matrix.of_apply, Fin.sum_univ_two]
    simp [ite_and, apply_ite (starRingEnd ℂ), sum_add_distrib]
  rw [this]
  simp only [T, Fin.sum_univ_two]; push_cast; ring

theorem quantum_of_mix {X A B : ℕ} {J : Type} [Fintype J] [Nonempty J]
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (m : J → Fin X → Fin A → M2) (n : J → Fin (bellK X A) → Fin B → M2)
    (hm : ∀ j x a, Proj (m j x a)) (hn : ∀ j y b, Proj (n j y b))
    (hm1 : ∀ j x, ∑ a, m j x a = 1) (hn1 : ∀ j y, ∑ b, n j y b = 1) :
    IsQuantumBehavior X A B (fun x y a b => ∑ j, w j * T (m j x a) (n j y b)) := by
  let e := (Fintype.equivFin (J × Fin 2)).symm
  let ee := e.prodCongr e
  have re : ∀ M : Matrix ((J × Fin 2) × (J × Fin 2)) ((J × Fin 2) × (J × Fin 2)) ℂ,
      (M.submatrix ee ee).trace = M.trace := fun M => by
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact Equiv.sum_comp ee fun i => M i i
  refine ⟨_, _, Fintype.card_pos, Fintype.card_pos, (state w).submatrix ee ee,
    fun x a => (blk fun j => m j x a).submatrix e e,
    fun y b => (blk fun j => n j y b).submatrix e e, (state_psd w hw).submatrix _, ?_,
    fun x a => (blk_psd _ fun j => hm j x a).submatrix _, fun x => ?_,
    fun y b => (blk_psd _ fun j => hn j y b).submatrix _, fun y => ?_, fun x y a b => ?_⟩
  · rw [re]
    have h := state_trace w (fun _ => 1) (fun _ => 1)
    rw [blk_one] at h
    have h1 : Matrix.kroneckerMap (· * ·) (1 : Matrix (J × Fin 2) (J × Fin 2) ℂ)
      (1 : Matrix (J × Fin 2) (J × Fin 2) ℂ) = 1 := Matrix.one_kronecker_one
    rw [h1, mul_one] at h
    rw [h]; simp [T_one_one, hw1]
  · have : ∑ a, (blk fun j => m j x a).submatrix e e
        = (∑ a, blk fun j => m j x a).submatrix e e := by
      ext i k; simp [Matrix.sum_apply]
    rw [this, blk_sum]; simp only [hm1, blk_one]; simp
  · have : ∑ b, (blk fun j => n j y b).submatrix e e
        = (∑ b, blk fun j => n j y b).submatrix e e := by
      ext i k; simp [Matrix.sum_apply]
    rw [this, blk_sum]; simp only [hn1, blk_one]; simp
  · rw [← state_trace]
    have : Matrix.kroneckerMap (· * ·) ((blk fun j => m j x a).submatrix e e)
        ((blk fun j => n j y b).submatrix e e)
        = (Matrix.kroneckerMap (· * ·) (blk fun j => m j x a) (blk fun j => n j y b)).submatrix ee ee := by
      ext i k; rfl
    rw [this, Matrix.submatrix_mul_equiv, re]

/-! ### Local models from labelled mixtures -/

theorem local_of_mix {X A B : ℕ} {I : Type} [Fintype I] (S : Finset (Fin (bellK X A)))
    (p : Fin X → Fin (bellK X A) → Fin A → Fin B → ℝ) (W : I → ℝ)
    (f : I → Fin X → Fin A) (g : I → Fin (bellK X A) → Fin B)
    (hW : ∀ i, 0 ≤ W i) (hW1 : ∑ i, W i = 1)
    (hp : ∀ x, ∀ y ∈ S, ∀ a b, p x y a b = ∑ i, if f i x = a ∧ g i y = b then W i else 0) :
    IsLocalOn X A B S p := by
  have key : ∀ C : (Fin X → Fin A) → (S → Fin B) → Prop,
      (∑ f', ∑ g' : S → Fin B, if C f' g' then
        (∑ i, if f' = f i ∧ g' = (fun y : S => g i y.1) then W i else 0) else 0)
      = ∑ i, if C (f i) (fun y => g i y.1) then W i else 0 := by
    intro C
    calc _ = ∑ f', ∑ g' : S → Fin B, ∑ i,
        if f' = f i ∧ g' = (fun y : S => g i y.1) then (if C f' g' then W i else 0) else 0 := by
          refine sum_congr rfl fun f' _ => sum_congr rfl fun g' _ => ?_
          split_ifs with h
          · rfl
          · simp
      _ = ∑ i, ∑ f', ∑ g' : S → Fin B,
        if f' = f i ∧ g' = (fun y : S => g i y.1) then (if C f' g' then W i else 0) else 0 := by
          symm; rw [sum_comm]; exact sum_congr rfl fun f' _ => sum_comm
      _ = _ := by
          refine sum_congr rfl fun i _ => ?_
          rw [sum_eq_single (f i), sum_eq_single (fun y : S => g i y.1)]
          · simp
          · intro b _ hb; simp [hb]
          · simp
          · intro b _ hb; simp [hb]
          · simp
  refine ⟨fun f' g' => ∑ i, if f' = f i ∧ g' = (fun y : S => g i y.1) then W i else 0,
    fun f' g' => sum_nonneg fun i _ => by split_ifs; exacts [hW i, le_rfl], ?_, ?_⟩
  · have := key fun _ _ => True
    simpa [hW1] using this
  · intro x y a b
    rw [hp x y.1 y.2 a b]
    have h := key fun f' g' => f' x = a ∧ g' y = b
    convert h.symm

end
end BellSharp

namespace BellSharp
open scoped BigOperators ComplexOrder
open Matrix Finset OMA.S_sharp_quantum_bell_setting_bound
noncomputable section
open Classical

variable {ι A Y B : Type*} [Fintype ι] [Fintype A] [Fintype Y] [Fintype B]

/-- Combinatorial data of a facet Bell inequality `g + ∑ y, b_y l_y ≥ 0` that needs every setting
of Bob, together with a two-qubit violation. -/
structure Facet (ι A Y : Type*) [Fintype ι] [Fintype A] [Fintype Y] where
  g : ι → A → ℝ
  l : Y → ι → A → ℝ
  tight : ∀ α, val g α + ∑ y, min 0 (val (l y) α) = 0
  rigid : ∀ y (e : ι → A → ℝ), (∀ α, val (l y) α = 0 → val e α = 0) →
    ∃ w : ℝ, ∀ α, val e α = w * val (l y) α
  const : ∀ (w : Y → ℝ) (d : ι → A → ℝ), (∀ α, val d α = ∑ y, w y * min 0 (val (l y) α)) →
    ∀ y y', w y = w y'
  nonzero : ∀ y, ∃ α, val (l y) α ≠ 0
  z : A
  o : A
  hzo : z ≠ o
  x1 : ι
  x2 : ι
  hx : x1 ≠ x2
  ya : Y
  yb : Y
  O : Y → Prop
  hab : ya ≠ yb
  hOa : ¬ O ya
  hOb : ¬ O yb
  G0 : ∑ x, g x z + ∑ y, (if O y then ∑ x, l y x z else 0) = 1
  G1 : (g x1 o - g x1 z) + ∑ y, (if O y then l y x1 o - l y x1 z else 0) = -1
  G2 : (g x2 o - g x2 z) + ∑ y, (if O y then l y x2 o - l y x2 z else 0) = 0
  a0 : ∑ x, l ya x z = -1
  a1 : l ya x1 o - l ya x1 z = 1
  a2 : l ya x2 o - l ya x2 z = 1
  b0 : ∑ x, l yb x z = 0
  b1 : l yb x1 o - l yb x1 z = 1
  b2 : l yb x2 o - l yb x2 z = -1

/-- Relabel Bob's settings. -/
def Facet.reindex {Y' : Type*} [Fintype Y'] (F : Facet ι A Y) (e : Y' ≃ Y) : Facet ι A Y' where
  g := F.g
  l y := F.l (e y)
  tight α := (congrArg (val F.g α + ·) (Equiv.sum_comp e fun y => min 0 (val (F.l y) α))).trans (F.tight α)
  rigid y := F.rigid (e y)
  const w d h y y' := by
    have := F.const (fun y => w (e.symm y)) d (fun α => by
      rw [h α, ← Equiv.sum_comp e]; simp) (e y) (e y')
    simpa using this
  nonzero y := F.nonzero (e y)
  z := F.z
  o := F.o
  hzo := F.hzo
  x1 := F.x1
  x2 := F.x2
  hx := F.hx
  ya := e.symm F.ya
  yb := e.symm F.yb
  O y := F.O (e y)
  hab h := F.hab (e.symm.injective h)
  hOa := by simpa using F.hOa
  hOb := by simpa using F.hOb
  G0 := (congrArg (∑ x, F.g x F.z + ·)
    (Equiv.sum_comp e fun y => if F.O y then ∑ x, F.l y x F.z else 0)).trans F.G0
  G1 := (congrArg (F.g F.x1 F.o - F.g F.x1 F.z + ·)
    (Equiv.sum_comp e fun y => if F.O y then F.l y F.x1 F.o - F.l y F.x1 F.z else 0)).trans F.G1
  G2 := (congrArg (F.g F.x2 F.o - F.g F.x2 F.z + ·)
    (Equiv.sum_comp e fun y => if F.O y then F.l y F.x2 F.o - F.l y F.x2 F.z else 0)).trans F.G2
  a0 := by simpa using F.a0
  a1 := by simpa using F.a1
  a2 := by simpa using F.a2
  b0 := by simpa using F.b0
  b1 := by simpa using F.b1
  b2 := by simpa using F.b2

/-- Pairing of coefficients with a behavior. -/
def pair (c p : ι → Y → A → B → ℝ) : ℝ := ∑ x, ∑ y, ∑ a, ∑ b, c x y a b * p x y a b

theorem pair_sum {J : Type*} [Fintype J] (c : ι → Y → A → B → ℝ) (w : J → ℝ)
    (v : J → ι → Y → A → B → ℝ) :
    pair c (fun x y a b => ∑ j, w j * v j x y a b) = ∑ j, w j * pair c (v j) := by
  simp only [pair, mul_sum]
  symm
  rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
  exact sum_congr rfl fun j _ => by ring

/-- Deterministic behavior. -/
def det (f : ι → A) (h : Y → B) : ι → Y → A → B → ℝ :=
  fun x y a b => if f x = a ∧ h y = b then 1 else 0

theorem pair_det (c : ι → Y → A → B → ℝ) (f : ι → A) (h : Y → B) :
    pair c (det f h) = ∑ x, ∑ y, c x y (f x) (h y) := by
  simp [pair, det, ite_and]

theorem sum_det (f : ι → A) (h : Y → B) (x : ι) (y : Y) : ∑ a, ∑ b, det f h x y a b = 1 := by
  simp [det, ite_and]

/-- For a no-signalling behavior whose Bob outcomes are `β0, β1`, the pairing splits. -/
theorem pair_ns (c q : ι → Y → A → B → ℝ) (β0 β1 : B) (hβ : β0 ≠ β1) (pA : ι → A → ℝ)
    (hq : ∀ x y a b, b ≠ β0 → b ≠ β1 → q x y a b = 0)
    (hA : ∀ x y a, q x y a β0 = pA x a - q x y a β1) :
    pair c q = (∑ x, ∑ a, (∑ y, c x y a β0) * pA x a)
      + ∑ y, ∑ x, ∑ a, (c x y a β1 - c x y a β0) * q x y a β1 := by
  have h1 : ∀ x y a, ∑ b, c x y a b * q x y a b
      = c x y a β0 * pA x a + (c x y a β1 - c x y a β0) * q x y a β1 := by
    intro x y a
    rw [← Finset.sum_subset (Finset.subset_univ {β0, β1}), sum_pair hβ, hA]
    · ring
    · intro b _ hb
      simp only [mem_insert, mem_singleton, not_or] at hb
      rw [hq x y a b hb.1 hb.2, mul_zero]
  simp only [pair, h1, sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun a _ => (sum_mul ..).symm
  · exact sum_comm

end
end BellSharp

namespace BellSharp
open scoped BigOperators ComplexOrder
open Matrix Finset OMA.S_sharp_quantum_bell_setting_bound
noncomputable section
open Classical

variable {ι A Y B : Type*} [Fintype ι] [Fintype A] [Fintype Y] [Fintype B]

namespace Facet
variable (F : Facet ι A Y)

/-- Alice's two-qubit effects. -/
def mq (x : ι) (a : A) : M2 :=
  two F.z F.o a (if x = F.x1 then P else if x = F.x2 then Q else 0)

/-- Bob's effect for outcome `β1`. -/
def nq (y : Y) : M2 := if y = F.ya then N1 else if y = F.yb then N2 else if F.O y then 1 else 0

theorem mq_proj (x : ι) (a : A) : Proj (F.mq x a) := by
  unfold mq; apply two_proj; split_ifs
  exacts [proj_P, proj_Q, proj_zero]

theorem nq_proj (y : Y) : Proj (F.nq y) := by
  unfold nq; split_ifs
  exacts [proj_N1, proj_N2, proj_one, proj_zero]

theorem comb (u : ι → A → ℝ) (n : M2) : ∑ x, ∑ a, u x a * T (F.mq x a) n
    = (∑ x, u x F.z) * T 1 n + (u F.x1 F.o - u F.x1 F.z) * T P n
      + (u F.x2 F.o - u F.x2 F.z) * T Q n := by
  have : ∀ x, ∑ a, u x a * T (F.mq x a) n = u x F.z * T 1 n
      + (if x = F.x1 then (u F.x1 F.o - u F.x1 F.z) * T P n else 0)
      + (if x = F.x2 then (u F.x2 F.o - u F.x2 F.z) * T Q n else 0) := by
    intro x
    unfold mq
    rw [sum_two F.hzo]
    by_cases h1 : x = F.x1
    · subst h1; simp [F.hx]
    · by_cases h2 : x = F.x2
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [sum_congr rfl fun x _ => this x]
  simp only [sum_add_distrib, sum_mul, sum_ite_eq', mem_univ, if_true]

variable (β0 β1 : B)

/-- The two-qubit behavior. -/
def q : ι → Y → A → B → ℝ := fun x y a b => T (F.mq x a) (two β0 β1 b (F.nq y))

/-- Coefficients of the Bell functional. -/
def cF : ι → Y → A → B → ℝ :=
  fun x y a b => (if y = F.ya then F.g x a else 0) + if b = β1 then F.l y x a else 0

variable {β0 β1}

theorem pair_cF_det (f : ι → A) (h : Y → B) :
    pair (F.cF β1) (det f h) = val F.g f + ∑ y, if h y = β1 then val (F.l y) f else 0 := by
  rw [pair_det]
  simp only [cF, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> simp [val]

theorem q_split (hβ : β0 ≠ β1) (c : ι → Y → A → B → ℝ) :
    pair c (F.q β0 β1) = (∑ x, ∑ a, (∑ y, c x y a β0) * T (F.mq x a) 1)
      + ∑ y, ∑ x, ∑ a, (c x y a β1 - c x y a β0) * T (F.mq x a) (F.nq y) := by
  rw [pair_ns c (F.q β0 β1) β0 β1 hβ fun x a => T (F.mq x a) 1]
  · simp [q, two, hβ.symm]
  · intro x y a b h0 h1; simp [q, two, h0, h1]
  · intro x y a; simp [q, two, hβ.symm, T_sub_right]

theorem pair_cF_q (hβ : β0 ≠ β1) : pair (F.cF β1) (F.q β0 β1) = -1/5 := by
  rw [F.q_split hβ]
  simp only [cF, hβ, if_false, add_zero, if_true, add_sub_cancel_left, sum_ite_eq', mem_univ]
  rw [F.comb]
  have hy : ∀ y, ∑ x, ∑ a, F.l y x a * T (F.mq x a) (F.nq y)
      = (if y = F.ya then (-1) * T 1 N1 + 1 * T P N1 + 1 * T Q N1 else 0)
      + (if y = F.yb then 0 * T 1 N2 + 1 * T P N2 + (-1) * T Q N2 else 0)
      + ((if F.O y then ∑ x, F.l y x F.z else 0) * T 1 1
        + (if F.O y then F.l y F.x1 F.o - F.l y F.x1 F.z else 0) * T P 1
        + (if F.O y then F.l y F.x2 F.o - F.l y F.x2 F.z else 0) * T Q 1) := by
    intro y
    rw [F.comb]
    by_cases ha : y = F.ya
    · subst ha; simp [nq, F.hOa, F.hab, F.a0, F.a1, F.a2]
    · by_cases hb : y = F.yb
      · subst hb; simp [nq, F.hOb, F.hab.symm, F.b0, F.b1, F.b2]
      · by_cases hO : F.O y <;> simp [nq, ha, hb, hO]
  rw [sum_congr rfl fun y _ => hy y]
  simp only [sum_add_distrib, ← sum_mul, sum_ite_eq', mem_univ, if_true]
  have e : T 1 1 = 1 ∧ T P 1 = 1/2 ∧ T Q 1 = 1/2 ∧ T 1 N1 = 1/2 ∧ T 1 N2 = 1/2 ∧
      T P N1 = 1/20 ∧ T Q N1 = 1/10 ∧ T P N2 = 1/20 ∧ T Q N2 = 2/5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [T, P, Q, N1, N2, Fin.sum_univ_two]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := e
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  linarith [F.G0, F.G1, F.G2]

/-! ### Saturating strategies -/

variable (β0 β1)

/-- Bob's output in the saturating strategy `(α, k)`: minimal, with one tie flipped. -/
def bob (i : (ι → A) × Option Y) (y : Y) : B :=
  if val (F.l y) i.1 < 0 ∨ (i.2 = some y ∧ val (F.l y) i.1 = 0) then β1 else β0

variable {β0 β1}

theorem pair_cF_sat (hβ : β0 ≠ β1) (i : (ι → A) × Option Y) :
    pair (F.cF β1) (det i.1 (F.bob β0 β1 i)) = 0 := by
  rw [F.pair_cF_det]
  refine Eq.trans ?_ (F.tight i.1)
  congr 1
  refine sum_congr rfl fun y _ => ?_
  unfold bob
  rcases lt_trichotomy (val (F.l y) i.1) 0 with h | h | h
  · simp [h, min_eq_right h.le]
  · simp [h]
  · simp [h.ne', not_lt.2 h.le, hβ, min_eq_left h.le]

theorem key (hβ : β0 ≠ β1) (y0 : Y) (c : ι → Y → A → B → ℝ)
    (hc : ∀ x a b, c x y0 a b = 0)
    (h : ∀ i, pair c (det i.1 (F.bob β0 β1 i)) = 0) : pair c (F.q β0 β1) = 0 := by
  let e : Y → ι → A → ℝ := fun y x a => c x y a β1 - c x y a β0
  let d : ι → A → ℝ := fun x a => ∑ y, c x y a β0
  have hd : ∀ i : (ι → A) × Option Y, val d i.1 + ∑ y,
      (if val (F.l y) i.1 < 0 ∨ (i.2 = some y ∧ val (F.l y) i.1 = 0) then val (e y) i.1 else 0)
      = 0 := by
    intro i
    refine Eq.trans ?_ (h i)
    rw [pair_det]
    have h1 : val d i.1 = ∑ y, ∑ x, c x y (i.1 x) β0 := by simp only [val, d]; exact sum_comm
    rw [h1, sum_comm (s := (univ : Finset ι)), ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    unfold bob
    split_ifs
    · rw [val, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by simp [e]
    · simp
  have tie : ∀ y α, val (F.l y) α = 0 → val (e y) α = 0 := by
    intro y α hy
    have h1 := hd (α, some y)
    have h2 := hd (α, none)
    have h3 : ∑ y', (if val (F.l y') α < 0 ∨ ((some y : Option Y) = some y' ∧ val (F.l y') α = 0)
          then val (e y') α else 0)
        = ∑ y', (if val (F.l y') α < 0 ∨ ((none : Option Y) = some y' ∧ val (F.l y') α = 0)
          then val (e y') α else 0) + ∑ y', if y' = y then val (e y) α else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y' _ => ?_
      by_cases hh : y' = y
      · subst hh; simp [hy]
      · simp [hh, Ne.symm hh]
    simp only [sum_ite_eq', mem_univ, if_true] at h3
    simp only at h1 h2
    linarith
  choose w hw using fun y => F.rigid y (e y) (tie y)
  have hD : ∀ α, val d α = ∑ y, (-w y) * min 0 (val (F.l y) α) := by
    intro α
    have h2 := hd (α, none)
    have : ∑ y, (-w y) * min 0 (val (F.l y) α) = - ∑ y,
        (if val (F.l y) α < 0 ∨ ((none : Option Y) = some y ∧ val (F.l y) α = 0)
          then val (e y) α else 0) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun y _ => ?_
      by_cases hh : val (F.l y) α < 0
      · simp [hh, min_eq_right hh.le, hw]
      · simp [hh, min_eq_left (not_lt.1 hh)]
    rw [this]; simp only at h2; linarith
  have w0 : w y0 = 0 := by
    obtain ⟨α, hα⟩ := F.nonzero y0
    have h1 := hw y0 α
    have h2 : val (e y0) α = 0 := by simp [val, e, hc]
    rw [h2] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right hα
  have wz : ∀ y, w y = 0 := fun y => by
    have := F.const _ d hD y y0
    linarith
  have : Nonempty A := ⟨F.z⟩
  rw [F.q_split hβ]
  have t1 := additive_zero d (fun x a => T (F.mq x a) 1) 1 (fun α => by rw [hD]; simp [wz])
    (fun x => by unfold mq; rw [sum_two_one F.hzo, T_one_one])
  have t2 : ∀ y, ∑ x, ∑ a, e y x a * T (F.mq x a) (F.nq y) = 0 := fun y =>
    additive_zero (e y) (fun x a => T (F.mq x a) (F.nq y)) (T 1 (F.nq y))
      (fun α => by rw [hw]; simp [wz]) (fun x => by unfold mq; rw [sum_two_one F.hzo])
  simp only [d, e] at t1 t2
  rw [t1, sum_congr rfl fun y _ => t2 y]; simp

theorem coeffs [DecidableEq ι] (hβ : β0 ≠ β1) (y0 : Y) : ∃ t : (ι → A) × Option Y → ℝ,
    ∀ x y a b, y ≠ y0 → ∑ i, t i * det i.1 (F.bob β0 β1 i) x y a b = F.q β0 β1 x y a b := by
  let r : (ι → Y → A → B → ℝ) → (ι × Y × A × B → ℝ) :=
    fun p j => if j.2.1 = y0 then 0 else p j.1 j.2.1 j.2.2.1 j.2.2.2
  have hr : ∀ (c : ι × Y × A × B → ℝ) p, ∑ j, c j * r p j
      = pair (fun x y a b => if y = y0 then 0 else c (x, y, a, b)) p := by
    intro c p
    simp only [Fintype.sum_prod_type, pair, r]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun a _ =>
      sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  obtain ⟨t, ht⟩ := exists_coeffs (fun i : (ι → A) × Option Y => r (det i.1 (F.bob β0 β1 i)))
    (r (F.q β0 β1)) (fun c h => by
      rw [hr]
      refine F.key hβ y0 _ (by simp) fun i => ?_
      rw [← hr]; exact h i)
  refine ⟨t, fun x y a b hy => ?_⟩
  simpa [r, hy] using ht (x, y, a, b)

end Facet
end
end BellSharp

namespace BellSharp
open scoped BigOperators ComplexOrder
open Matrix Finset OMA.S_sharp_quantum_bell_setting_bound
noncomputable section
open Classical

/-- The assembly: every facet datum yields a behavior with the required property. -/
theorem sharp_of_facet {X A B : ℕ} (F : Facet (Fin X) (Fin A) (Fin (bellK X A)))
    (β0 β1 : Fin B) (hβ : β0 ≠ β1) :
    ∃ p : Fin X → Fin (bellK X A) → Fin A → Fin B → ℝ,
      IsQuantumBehavior X A B p ∧ ¬ IsLocalOn X A B Finset.univ p ∧
      ∀ y₀ : Fin (bellK X A), IsLocalOn X A B (Finset.univ.erase y₀) p := by
  let I := (Fin X → Fin A) × Option (Fin (bellK X A))
  have : Nonempty I := ⟨(fun _ => F.z, none)⟩
  choose t ht using fun y0 => F.coeffs hβ y0
  let N : ℝ := Fintype.card I
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  let S : ℝ := ∑ y0, ∑ i, |t y0 i|
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hle : ∀ y0 i, -S ≤ t y0 i := by
    intro y0 i
    have h1 : |t y0 i| ≤ ∑ i, |t y0 i| :=
      single_le_sum (f := fun i => |t y0 i|) (fun _ _ => abs_nonneg _) (mem_univ i)
    have h2 : ∑ i, |t y0 i| ≤ S := single_le_sum (f := fun y0 => ∑ i, |t y0 i|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ y0)
    linarith [neg_abs_le (t y0 i)]
  let ε : ℝ := 1 / (1 + N * S)
  have hD : 0 < 1 + N * S := by positivity
  have hε : 0 < ε := by positivity
  have hε1 : (1 - ε) / N = ε * S := by simp only [ε]; field_simp; ring
  let v : I → Fin X → Fin (bellK X A) → Fin A → Fin B → ℝ := fun i => det i.1 (F.bob β0 β1 i)
  let w : Option I → ℝ := fun j => j.elim ε fun _ => ε * S
  let c : Option I → Fin X → Fin (bellK X A) → Fin A → Fin B → ℝ :=
    fun j => j.elim (F.q β0 β1) v
  let p : Fin X → Fin (bellK X A) → Fin A → Fin B → ℝ := fun x y a b => ∑ j, w j * c j x y a b
  have hw : ∀ j, 0 ≤ w j := by
    intro j; cases j
    · exact hε.le
    · exact mul_nonneg hε.le hS
  have hNS : N * (ε * S) + ε = 1 := by simp only [ε]; field_simp; ring
  have hw1 : ∑ j, w j = 1 := by
    rw [Fintype.sum_option]; simp only [w, Option.elim, sum_const, card_univ, nsmul_eq_mul]
    linarith
  refine ⟨p, ?_, ?_, ?_⟩
  · -- quantum
    let m : Option I → Fin X → Fin A → M2 := fun j => j.elim F.mq fun i x a => if i.1 x = a then 1 else 0
    let n : Option I → Fin (bellK X A) → Fin B → M2 :=
      fun j => j.elim (fun y b => two β0 β1 b (F.nq y)) fun i y b => if F.bob β0 β1 i y = b then 1 else 0
    have hp : p = fun x y a b => ∑ j, w j * T (m j x a) (n j y b) := by
      funext x y a b
      refine sum_congr rfl fun j _ => ?_
      congr 1
      cases j with
      | none => rfl
      | some i =>
        simp only [c, m, n, v, Option.elim, det]
        by_cases h1 : i.1 x = a <;> by_cases h2 : F.bob β0 β1 i y = b <;> simp [h1, h2, T_one_one]
    rw [hp]
    refine quantum_of_mix w hw hw1 m n ?_ ?_ ?_ ?_
    · intro j x a; cases j with
      | none => exact F.mq_proj x a
      | some i => simp only [m, Option.elim]; split_ifs; exacts [proj_one, proj_zero]
    · intro j y b; cases j with
      | none => exact two_proj _ _ _ (F.nq_proj y)
      | some i => simp only [n, Option.elim]; split_ifs; exacts [proj_one, proj_zero]
    · intro j x; cases j with
      | none => exact sum_two_mat F.hzo _
      | some i => simp [m]
    · intro j y; cases j with
      | none => exact sum_two_mat hβ _
      | some i => simp [n]
  · -- nonlocal
    rintro ⟨u, hu, hu1, hu2⟩
    have h1 : pair (F.cF β1) p = -(ε / 5) := by
      rw [show p = fun x y a b => ∑ j, w j * c j x y a b from rfl, pair_sum, Fintype.sum_option]
      simp only [w, c, Option.elim, v, F.pair_cF_q hβ, F.pair_cF_sat hβ]
      simp; ring
    let J := (Fin X → Fin A) × ({y // y ∈ (univ : Finset (Fin (bellK X A)))} → Fin B)
    have h2 : p = fun x y a b => ∑ j : J, u j.1 j.2 *
        det j.1 (fun y => j.2 ⟨y, mem_univ y⟩) x y a b := by
      funext x y a b
      rw [hu2 x ⟨y, mem_univ y⟩ a b, Fintype.sum_prod_type]
      refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
      simp only [det]; split_ifs <;> simp
    have h3 : 0 ≤ pair (F.cF β1) p := by
      rw [h2, pair_sum]
      refine sum_nonneg fun j _ => mul_nonneg (hu _ _) ?_
      refine (F.tight j.1).symm.le.trans ?_
      rw [F.pair_cF_det]
      refine add_le_add le_rfl (sum_le_sum fun y _ => ?_)
      split_ifs
      · exact min_le_right (0:ℝ) _
      · exact min_le_left (0:ℝ) _
    linarith
  · -- local after deleting `y₀`
    intro y₀
    obtain ⟨y1, hy1⟩ : ∃ y1, y1 ≠ y₀ := by
      by_cases h : F.ya = y₀
      · exact ⟨F.yb, fun h' => F.hab (h.trans h'.symm)⟩
      · exact ⟨F.ya, h⟩
    have hsum : ∀ y ≠ y₀, ∑ i, t y₀ i = 1 := by
      intro y hy
      have h1 : ∀ i : I, ∑ a, ∑ b, det i.1 (F.bob β0 β1 i) F.x1 y a b = 1 := by
        intro i; exact sum_det _ _ _ _
      have h2 : ∑ a, ∑ b, F.q β0 β1 F.x1 y a b = 1 := by
        have : ∀ a, ∑ b, F.q β0 β1 F.x1 y a b = T (F.mq F.x1 a) 1 := by
          intro a
          have e : ∀ m n : M2, T m n = T n m := fun m n => by
            simp only [T]; congr 1; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
          simp only [Facet.q]
          rw [sum_congr rfl fun b _ => e _ _, ← T_sum_left, sum_two_mat hβ, e]
        rw [sum_congr rfl fun a _ => this a]
        unfold Facet.mq; rw [sum_two_one F.hzo, T_one_one]
      calc ∑ i, t y₀ i = ∑ i, t y₀ i * ∑ a, ∑ b, det i.1 (F.bob β0 β1 i) F.x1 y a b :=
            sum_congr rfl fun i _ => by rw [h1 i, mul_one]
        _ = ∑ a, ∑ b, ∑ i, t y₀ i * det i.1 (F.bob β0 β1 i) F.x1 y a b := by
            simp only [mul_sum]
            rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm
        _ = 1 := by
            rw [← h2]
            exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => ht y₀ F.x1 y a b hy
    refine local_of_mix (I := I) _ p (fun i => ε * S + ε * t y₀ i) (fun i => i.1)
      (fun i => F.bob β0 β1 i) ?_ ?_ ?_
    · intro i
      have := mul_le_mul_of_nonneg_left (hle y₀ i) hε.le
      linarith
    · rw [sum_add_distrib, sum_const, ← mul_sum, hsum y1 hy1, card_univ, nsmul_eq_mul]; linarith
    · intro x y hy a b
      have hy' := ne_of_mem_erase hy
      show ∑ j, w j * c j x y a b = _
      rw [Fintype.sum_option]
      simp only [w, c, Option.elim, v]
      rw [← ht y₀ x y a b hy', mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [det]; split_ifs <;> ring

end
end BellSharp

namespace BellSharp
open scoped BigOperators ComplexOrder
open Matrix Finset OMA.S_sharp_quantum_bell_setting_bound
noncomputable section
open Classical

/-! ### Two settings for Alice -/

abbrev Y2 (m : ℕ) := Option (Fin (m+1) × Fin (m+1))

def l2 (m : ℕ) : Y2 m → Fin 2 → Fin (m+2) → ℝ
  | none, _, a => (if a = 0 then 0 else 1) - 1/2
  | some (i, j), x, a => if x = 0 then (if a = i.succ then -1 else 0) else if a = j.succ then 1 else 0

def g2 (m : ℕ) : Fin 2 → Fin (m+2) → ℝ :=
  fun x a => if x = 0 then 1 + (if a = 0 then 0 else (m:ℝ)) else if a = 0 then 0 else -1

theorem val2 {A : Type*} (u : Fin 2 → A → ℝ) (α : Fin 2 → A) : val u α = u 0 (α 0) + u 1 (α 1) := by
  simp [val, Fin.sum_univ_two]

theorem l2_none (m : ℕ) (α : Fin 2 → Fin (m+2)) : val (l2 m none) α
    = (if α 0 = 0 then 0 else 1) + (if α 1 = 0 then 0 else 1) - 1 := by
  rw [val2]; simp only [l2]; ring
theorem l2_some (m : ℕ) (i j) (α : Fin 2 → Fin (m+2)) : val (l2 m (some (i, j))) α
    = (if α 1 = j.succ then 1 else 0) - (if α 0 = i.succ then 1 else 0) := by
  rw [val2]; simp only [l2]; norm_num; split_ifs <;> norm_num

/-- Weighted sums of negative parts. -/
theorem min_sum (m : ℕ) (w : Y2 m → ℝ) (a b : Fin (m+2)) :
    ∑ y, w y * min 0 (val (l2 m y) ![a, b])
      = (if a = 0 ∧ b = 0 then -w none else 0)
        + ∑ i, ∑ j, if a = i.succ ∧ b ≠ j.succ then -w (some (i, j)) else 0 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  congr 1
  · rw [l2_none]; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [l2_some]; by_cases ha : a = i.succ <;> by_cases hb : b = j.succ <;> simp [ha, hb]

theorem vec2 {A : Type*} (α : Fin 2 → A) : α = ![α 0, α 1] := by
  funext x; fin_cases x <;> rfl

/-- Bob's settings that always answer `1` in the quantum strategy. -/
def O2 (m : ℕ) (y : Y2 m) : Prop := ∃ j, j ≠ 0 ∧ y = some (0, j)

def facet2 (m : ℕ) : Facet (Fin 2) (Fin (m+2)) (Y2 m) where
  g := g2 m
  l := l2 m
  tight α := by
    have h := min_sum m (fun _ => 1) (α 0) (α 1)
    simp only [one_mul] at h
    rw [← vec2] at h
    rw [h, val2]
    generalize α 0 = a; generalize α 1 = b
    simp only [g2]
    induction a using Fin.cases with
    | zero => induction b using Fin.cases <;> simp [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
    | succ i =>
      have e : ∀ b : Fin (m+2), (∑ i' : Fin (m+1), ∑ j : Fin (m+1),
          if i.succ = i'.succ ∧ b ≠ j.succ then (-1:ℝ) else 0) = ∑ j : Fin (m+1), if b ≠ j.succ then (-1:ℝ) else 0 := by
        intro b
        rw [sum_eq_single i]
        · simp
        · intro k _ hk; simp [Fin.succ_inj, Ne.symm hk]
        · simp
      rw [e]
      induction b using Fin.cases with
      | zero => simp [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]; ring
      | succ j =>
        have : ∀ j', (if j.succ ≠ (j' : Fin (m+1)).succ then (-1:ℝ) else 0) = -1 + if j = j' then 1 else 0 := by
          intro j'; by_cases h : j = j' <;> simp [h, Fin.succ_inj]
        simp only [this, sum_add_distrib]
        simp [Fin.succ_ne_zero]
  rigid y e h := by
    have h' : ∀ a b, val (l2 m y) ![a, b] = 0 → e 0 a + e 1 b = 0 := fun a b hab => by
      have := h _ hab; rwa [val2] at this
    rcases y with _ | ⟨i, j⟩
    · refine ⟨-(e 0 0 + e 1 0), fun α => ?_⟩
      rw [val2, l2_none]
      have t1 : ∀ a, a ≠ 0 → e 0 a + e 1 0 = 0 := fun a ha => h' a 0 (by rw [l2_none]; simp [ha])
      have t2 : ∀ b, b ≠ 0 → e 0 0 + e 1 b = 0 := fun b hb => h' 0 b (by rw [l2_none]; simp [hb])
      by_cases ha : α 0 = 0 <;> by_cases hb : α 1 = 0
      · simp [ha, hb]
      · simp [ha, hb, t2 _ hb]
      · simp [ha, hb, t1 _ ha]
      · simp only [ha, hb, if_false]; linarith [t1 _ ha, t2 _ hb]
    · refine ⟨e 0 0 - e 0 i.succ, fun α => ?_⟩
      rw [val2, l2_some]
      have t1 : ∀ a b, a ≠ i.succ → b ≠ j.succ → e 0 a + e 1 b = 0 :=
        fun a b ha hb => h' a b (by rw [l2_some]; simp [ha, hb])
      have t2 : e 0 i.succ + e 1 j.succ = 0 := h' _ _ (by rw [l2_some]; simp)
      have ni := (Fin.succ_ne_zero i).symm
      have nj := (Fin.succ_ne_zero j).symm
      by_cases ha : α 0 = i.succ <;> by_cases hb : α 1 = j.succ
      · simp [ha, hb, t2]
      · simp only [ha, hb, if_false, if_true]; linarith [t1 0 _ ni hb]
      · simp only [ha, hb, if_false, if_true]; linarith [t1 _ 0 ha nj, t1 0 0 ni nj]
      · simp [ha, hb, t1 _ _ ha hb]
  const w d h := by
    have hh : ∀ a b, d 0 a + d 1 b = (if a = 0 ∧ b = 0 then -w none else 0)
        + ∑ i, ∑ j, if a = i.succ ∧ b ≠ j.succ then -w (some (i, j)) else 0 := by
      intro a b
      have := h ![a, b]
      rw [min_sum, val2] at this; exact this
    have hs : ∀ i j, w (some (i, j)) = w none := by
      intro i j
      have e00 := hh 0 0
      have e0j := hh 0 j.succ
      have ei0 := hh i.succ 0
      have eij := hh i.succ j.succ
      have r : ∀ b : Fin (m+2), (∑ i' : Fin (m+1), ∑ j' : Fin (m+1),
          if i.succ = i'.succ ∧ b ≠ j'.succ then -w (some (i', j')) else 0)
          = ∑ j' : Fin (m+1), if b ≠ j'.succ then -w (some (i, j')) else 0 := by
        intro b
        rw [sum_eq_single i]
        · simp
        · intro k _ hk; simp [Fin.succ_inj, Ne.symm hk]
        · simp
      rw [r] at ei0 eij
      have s : (∑ j' : Fin (m+1), if j.succ ≠ j'.succ then -w (some (i, j')) else 0)
          = (∑ j' : Fin (m+1), if (0 : Fin (m+2)) ≠ j'.succ then -w (some (i, j')) else 0) + w (some (i, j)) := by
        have : ∀ j' : Fin (m+1), (if j.succ ≠ j'.succ then -w (some (i, j')) else 0)
            = (if (0 : Fin (m+2)) ≠ j'.succ then -w (some (i, j')) else 0) + if j = j' then w (some (i, j)) else 0 := by
          intro j'
          by_cases hj : j = j'
          · subst hj; simp [Ne.symm (Fin.succ_ne_zero _)]
          · simp [hj, Fin.succ_inj, Ne.symm (Fin.succ_ne_zero _)]
        rw [sum_congr rfl fun j' _ => this j', sum_add_distrib]; simp
      rw [s] at eij
      simp only [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _), false_and, and_false, if_false,
        sum_const_zero, and_self, if_true, zero_add, add_zero] at e00 e0j ei0 eij
      linarith
    have : ∀ y, w y = w none := fun y => by
      rcases y with _ | ⟨i, j⟩
      · rfl
      · exact hs i j
    intro y y'; rw [this y, this y']
  nonzero y := by
    rcases y with _ | ⟨i, j⟩
    · exact ⟨![0, 0], by rw [l2_none]; simp⟩
    · exact ⟨![i.succ, 0], by rw [l2_some]; simp [Ne.symm (Fin.succ_ne_zero _)]⟩
  z := 0
  o := (0 : Fin (m+1)).succ
  hzo := (Fin.succ_ne_zero _).symm
  x1 := 1
  x2 := 0
  hx := by decide
  ya := none
  yb := some (0, 0)
  O := O2 m
  hab := by simp
  hOa := by simp [O2]
  hOb := by simp [O2]
  G0 := by
    have : ∀ y : Y2 m, (if O2 m y then ∑ x, l2 m y x 0 else 0) = 0 := by
      intro y; split_ifs with h
      · obtain ⟨j, _, rfl⟩ := h; simp [l2, Fin.sum_univ_two, Ne.symm (Fin.succ_ne_zero _)]
      · rfl
    rw [sum_congr rfl fun y _ => this y]; simp [g2, Fin.sum_univ_two]
  G1 := by
    have : ∀ y : Y2 m, (if O2 m y then
        l2 m y 1 (0 : Fin (m+1)).succ - l2 m y 1 0 else 0) = 0 := by
      intro y; split_ifs with h
      · obtain ⟨j, hj, rfl⟩ := h
        have h1 : (0 : Fin (m+1)).succ ≠ j.succ := fun h => hj (Fin.succ_injective _ h).symm
        simp only [l2, h1, Ne.symm (Fin.succ_ne_zero j), if_false]; simp
      · rfl
    rw [sum_congr rfl fun y _ => this y]; simp [g2]
  G2 := by
    have : ∀ i j : Fin (m+1), (if O2 m (some (i, j)) then
        l2 m (some (i, j)) 0 (0 : Fin (m+1)).succ - l2 m (some (i, j)) 0 0 else 0)
        = if i = 0 then (-1 + if j = 0 then 1 else 0) else 0 := by
      intro i j
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj; simp [O2]
        · simp [O2, hj, l2, Ne.symm (Fin.succ_ne_zero _), -Fin.succ_zero_eq_one]
      · simp [O2, hi]
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => this i j]
    simp [O2, g2, sum_add_distrib]
  a0 := by simp [l2, Fin.sum_univ_two]
  a1 := by simp [l2]
  a2 := by simp [l2]
  b0 := by simp [l2, Fin.sum_univ_two]
  b1 := by simp [l2]
  b2 := by simp [l2]

end
end BellSharp

namespace BellSharp
open scoped BigOperators ComplexOrder
open Matrix Finset OMA.S_sharp_quantum_bell_setting_bound
noncomputable section
open Classical

/-! ### At least three settings for Alice

`s : ι → ι` is a cyclic successor. The strings are partitioned into the lines
`{unit i with coordinate s i free}` and singletons; `canon` picks one representative per cell. -/

variable {ι A : Type*} [Fintype ι] [Fintype A]

section
variable (s : ι → ι) (z o : A)

def unit (i : ι) : ι → A := fun k => if k = i then o else z

/-- Representatives: strings that are not a line representative with modified free coordinate. -/
def canon (y : ι → A) : Prop :=
  ¬ ∃ i a, a ≠ z ∧ y = Function.update (unit z o i) (s i) a

def Free (y : ι → A) (x : ι) : Prop := ∃ i, s i = x ∧ y = unit z o i

/-- Mismatch indicator. -/
def mis (y : ι → A) (x : ι) (a : A) : ℝ := if Free s z o y x ∨ a = y x then 0 else 1

abbrev YM := {y : ι → A // canon s z o y}

def lM (y : YM s z o) (x : ι) (a : A) : ℝ := mis s z o y.1 x a - 1 / Fintype.card ι
end

variable {s : ι → ι} {z o : A}

theorem unit_inj (hzo : z ≠ o) {i j : ι} (h : unit z o i = unit z o j) : i = j := by
  by_contra hn
  have := congrFun h i
  simp [unit, hn] at this
  exact hzo this.symm

theorem canon_unit (hzo : z ≠ o) (h1 : ∀ i, s i ≠ i) (i : ι) : canon s z o (unit z o i) := by
  rintro ⟨j, a, ha, h⟩
  have e1 := congrFun h j
  rw [Function.update_of_ne (h1 j).symm] at e1
  have hij : j = i := by
    by_contra hn; simp [unit, hn] at e1; exact hzo e1
  subst hij
  have e2 := congrFun h (s j)
  simp [unit, h1 j] at e2
  exact ha e2.symm

/-- The lines are pairwise disjoint. -/
theorem line_inj (hzo : z ≠ o) (h1 : ∀ i, s i ≠ i) (h2 : ∀ i, s (s i) ≠ i) {i j : ι} {a b : A}
    (h : Function.update (unit z o i) (s i) a = Function.update (unit z o j) (s j) b) :
    i = j ∧ a = b := by
  have hij : i = j := by
    by_contra hn
    have e1 := congrFun h i
    have e2 := congrFun h j
    rw [Function.update_of_ne (h1 i).symm] at e1
    rw [Function.update_of_ne (h1 j).symm] at e2
    have k1 : i = s j := by
      by_contra hk
      rw [Function.update_of_ne hk] at e1
      simp [unit, hn] at e1; exact hzo e1.symm
    have k2 : j = s i := by
      by_contra hk
      rw [Function.update_of_ne hk] at e2
      simp [unit, Ne.symm hn] at e2; exact hzo e2
    exact h2 j (by rw [← k1, ← k2])
  subst hij
  exact ⟨rfl, by simpa using congrFun h (s i)⟩

theorem unit_eq_update (h1 : ∀ i, s i ≠ i) (i : ι) :
    Function.update (unit z o i) (s i) z = unit z o i := by
  rw [Function.update_eq_self_iff]; simp [unit, h1 i]

/-- Every string lies in the cell of exactly one representative. -/
theorem cell_exists (hzo : z ≠ o) (h1 : ∀ i, s i ≠ i) (h2 : ∀ i, s (s i) ≠ i) (α : ι → A) :
    ∃ y : YM s z o, ∀ y' : YM s z o,
      (∀ x, Free s z o y'.1 x ∨ α x = y'.1 x) ↔ y' = y := by
  have fr : ∀ i x, Free s z o (unit z o i) x ↔ x = s i := by
    intro i x
    constructor
    · rintro ⟨j, hj, h⟩; rw [unit_inj hzo h]; exact hj.symm
    · rintro rfl; exact ⟨i, rfl, rfl⟩
  have line : ∀ (y' : YM s z o), (∀ x, Free s z o y'.1 x ∨ α x = y'.1 x) →
      α = y'.1 ∨ ∃ i, y'.1 = unit z o i ∧ α = Function.update (unit z o i) (s i) (α (s i)) := by
    intro y' h
    by_cases hf : ∃ i, y'.1 = unit z o i
    · obtain ⟨i, hi⟩ := hf
      right; refine ⟨i, hi, ?_⟩
      funext x
      by_cases hx : x = s i
      · subst hx; simp
      · rw [Function.update_of_ne hx]
        have := h x
        rw [hi, fr] at this
        exact this.resolve_left hx
    · left; funext x
      refine (h x).resolve_left ?_
      rintro ⟨i, _, hi⟩; exact hf ⟨i, hi⟩
  by_cases hc : canon s z o α
  · refine ⟨⟨α, hc⟩, fun y' => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rcases line y' h with h | ⟨i, hi, hα⟩
      · exact Subtype.ext h.symm
      · by_cases ha : α (s i) = z
        · rw [ha, unit_eq_update h1] at hα
          exact Subtype.ext (hi.trans hα.symm)
        · exact absurd ⟨i, _, ha, hα⟩ hc
    · subst h; exact fun x => Or.inr rfl
  · obtain ⟨i, a, ha, hα⟩ := not_not.1 hc
    refine ⟨⟨unit z o i, canon_unit hzo h1 i⟩, fun y' => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rcases line y' h with h | ⟨j, hj, hj'⟩
      · exact absurd y'.2 (by rw [← h]; exact hc)
      · rw [hj'] at hα
        have := (line_inj hzo h1 h2 hα).1
        exact Subtype.ext (by rw [hj, this])
    · subst h; intro x
      by_cases hx : x = s i
      · exact Or.inl ((fr i x).2 hx)
      · right; rw [hα, Function.update_of_ne hx]

theorem val_lM [Nonempty ι] (y : YM s z o) (α : ι → A) :
    val (lM s z o y) α = val (mis s z o y.1) α - 1 := by
  simp only [val, lM, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem mis_nonneg (y : ι → A) (x : ι) (a : A) : 0 ≤ mis s z o y x a := by
  unfold mis; split_ifs <;> norm_num

/-- The negative part of `l_y` is minus the indicator of the cell of `y`. -/
theorem min_lM [Nonempty ι] (y : YM s z o) (α : ι → A) : min 0 (val (lM s z o y) α)
    = if ∀ x, Free s z o y.1 x ∨ α x = y.1 x then -1 else 0 := by
  rw [val_lM]
  split_ifs with h
  · have : val (mis s z o y.1) α = 0 := sum_eq_zero fun x _ => by simp [mis, h x]
    rw [this]; norm_num
  · push_neg at h
    obtain ⟨x, hx1, hx2⟩ := h
    have h1 : mis s z o y.1 x (α x) = 1 := by simp [mis, hx1, hx2]
    have h2 : mis s z o y.1 x (α x) ≤ val (mis s z o y.1) α :=
      single_le_sum (f := fun x => mis s z o y.1 x (α x)) (fun x _ => mis_nonneg _ _ _) (mem_univ x)
    exact min_eq_left (by linarith)

end
end BellSharp

namespace BellSharp
open scoped BigOperators ComplexOrder
open Matrix Finset OMA.S_sharp_quantum_bell_setting_bound
noncomputable section
open Classical

variable {ι A : Type*} [Fintype ι] [Fintype A]
variable {s : ι → ι} {z o : A}

theorem free_unit (hzo : z ≠ o) (i x : ι) : Free s z o (unit z o i) x ↔ x = s i := by
  constructor
  · rintro ⟨j, hj, h⟩; rw [unit_inj hzo h]; exact hj.symm
  · rintro rfl; exact ⟨i, rfl, rfl⟩

theorem not_free_const (hzo : z ≠ o) (x : ι) : ¬ Free s z o (fun _ => z) x := by
  rintro ⟨i, _, h⟩
  have := congrFun h i
  simp [unit] at this; exact hzo this

theorem canon_const (hzo : z ≠ o) (h1 : ∀ i, s i ≠ i) : canon s z o (fun _ : ι => z) := by
  rintro ⟨i, a, _, h⟩
  have := congrFun h i
  rw [Function.update_of_ne (h1 i).symm] at this
  simp [unit] at this; exact hzo this

theorem mis_rep (y : ι → A) (x : ι) : mis s z o y x (y x) = 0 := by simp [mis]

theorem val_mis_rep (y : ι → A) : val (mis s z o y) y = 0 :=
  sum_eq_zero fun x _ => mis_rep y x

theorem rigidM [Nonempty ι] (hzo : z ≠ o) (h1 : ∀ i, s i ≠ i) (y : YM s z o) (e : ι → A → ℝ)
    (h : ∀ α, val (lM s z o y) α = 0 → val e α = 0) :
    ∃ w : ℝ, ∀ α, val e α = w * val (lM s z o y) α := by
  have h' : ∀ α, val (mis s z o y.1) α = 1 → val e α = 0 := fun α hα =>
    h α (by rw [val_lM, hα]; ring)
  have step : ∀ x, ¬ Free s z o y.1 x → ∀ a, a ≠ y.1 x →
      val (mis s z o y.1) (Function.update y.1 x a) = 1 := by
    intro x hx a ha
    rw [val_update, val_mis_rep, mis_rep]; simp [mis, hx, ha]
  have coef : ∀ x a, e x a - e x (y.1 x) = -(val e y.1) * mis s z o y.1 x a := by
    intro x a
    by_cases hx : Free s z o y.1 x
    · have hk : ∃ k, ¬ Free s z o y.1 k := by
        obtain ⟨i, _, hi⟩ := hx
        exact ⟨i, by rw [hi, free_unit hzo]; exact (h1 i).symm⟩
      obtain ⟨k, hk⟩ := hk
      obtain ⟨c, hc⟩ : ∃ c, c ≠ y.1 k := by
        by_cases hz : z = y.1 k
        · exact ⟨o, fun ho => hzo (hz.trans ho.symm)⟩
        · exact ⟨z, hz⟩
      have hxk : x ≠ k := fun hxk => hk (hxk ▸ hx)
      have e1 := h' _ (step k hk c hc)
      have e2 : val e (Function.update (Function.update y.1 k c) x a) = 0 := by
        apply h'
        rw [val_update, step k hk c hc]; simp [mis, hx]
      rw [val_update, e1, Function.update_of_ne hxk] at e2
      have : mis s z o y.1 x a = 0 := by simp [mis, hx]
      rw [this]; linarith
    · by_cases ha : a = y.1 x
      · rw [ha, mis_rep]; ring
      · have e1 := h' _ (step x hx a ha)
        rw [val_update] at e1
        have : mis s z o y.1 x a = 1 := by simp [mis, hx, ha]
        rw [this]; linarith
  refine ⟨-(val e y.1), fun α => ?_⟩
  have : val e α - val e y.1 = -(val e y.1) * val (mis s z o y.1) α := by
    simp only [val, mul_sum, ← sum_sub_distrib] at coef ⊢
    exact sum_congr rfl fun x _ => coef x (α x)
  rw [val_lM]; linarith

theorem constM [Nonempty ι] (hzo : z ≠ o) (h1 : ∀ i, s i ≠ i) (h2 : ∀ i, s (s i) ≠ i)
    (h3 : Function.Surjective s) (w : YM s z o → ℝ) (d : ι → A → ℝ)
    (h : ∀ α, val d α = ∑ y, w y * min 0 (val (lM s z o y) α)) (y y' : YM s z o) : w y = w y' := by
  choose c hc using cell_exists hzo h1 h2
  have hv : ∀ α, val d α = - w (c α) := by
    intro α
    rw [h α, sum_eq_single (c α)]
    · rw [min_lM, if_pos ((hc α _).2 rfl)]; ring
    · intro b _ hb; rw [min_lM, if_neg fun hh => hb ((hc α b).1 hh), mul_zero]
    · simp
  have hself : ∀ y : YM s z o, c y.1 = y := fun y => ((hc y.1 y).1 fun x => Or.inr rfl).symm
  have hd : ∀ x a b, d x a = d x b := by
    intro x a b
    obtain ⟨i, rfl⟩ := h3 x
    have hcell : ∀ a, c (Function.update (unit z o i) (s i) a) = ⟨unit z o i, canon_unit hzo h1 i⟩ := by
      intro a
      refine ((hc _ _).1 fun x => ?_).symm
      by_cases hx : x = s i
      · exact Or.inl ((free_unit hzo i x).2 hx)
      · right; rw [Function.update_of_ne hx]
    have ea := hv (Function.update (unit z o i) (s i) a)
    have eb := hv (Function.update (unit z o i) (s i) b)
    rw [hcell, val_update] at ea eb
    linarith
  have hvc : ∀ α β, val d α = val d β := fun α β => sum_congr rfl fun x _ => hd x _ _
  have := hvc y.1 y'.1
  rw [hv, hv, hself, hself] at this
  linarith

theorem tightM [Nonempty ι] (hzo : z ≠ o) (h1 : ∀ i, s i ≠ i) (h2 : ∀ i, s (s i) ≠ i) (α : ι → A) :
    val (fun _ _ => 1 / (Fintype.card ι : ℝ)) α + ∑ y, min 0 (val (lM s z o y) α) = 0 := by
  obtain ⟨c, hc⟩ := cell_exists hzo h1 h2 α
  rw [sum_eq_single c]
  · rw [min_lM, if_pos ((hc _).2 rfl)]
    have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [val, this]
  · intro b _ hb; rw [min_lM, if_neg fun hh => hb ((hc b).1 hh)]
  · simp

theorem sum_unit (hzo : z ≠ o) (h1 : ∀ i, s i ≠ i) [Nonempty ι] (i : ι) :
    ∑ x, lM s z o ⟨unit z o i, canon_unit hzo h1 i⟩ x z = 0 := by
  have := val_lM (⟨unit z o i, canon_unit hzo h1 i⟩ : YM s z o) (fun _ => z)
  refine this.trans ?_
  have : val (mis s z o (unit z o i)) (fun _ => z) = 1 := by
    unfold val
    rw [sum_eq_single i]
    · simp [mis, free_unit hzo, (h1 i).symm, unit, hzo]
    · intro b _ hb; simp [mis, unit, hb]
    · simp
  rw [this]; ring

/-- The setting of Bob that always answers `1` in the quantum strategy. -/
def OM (u y : YM s z o) : Prop := y = u

theorem sum_O (u : YM s z o) (f : YM s z o → ℝ) :
    ∑ y, (if OM u y then f y else 0) = f u := by
  rw [sum_eq_single u]
  · simp [OM]
  · intro b _ hb; simp [OM, hb]
  · simp

/-- The facet for at least three settings. -/
def facetM [Nonempty ι] (hzo : z ≠ o) (h1 : ∀ i, s i ≠ i) (h2 : ∀ i, s (s i) ≠ i)
    (h3 : Function.Surjective s) (i0 : ι) : Facet ι A (YM s z o) where
  g _ _ := 1 / (Fintype.card ι : ℝ)
  l := lM s z o
  tight := tightM hzo h1 h2
  rigid := rigidM hzo h1
  const := constM hzo h1 h2 h3
  nonzero y := ⟨y.1, by rw [val_lM, val_mis_rep]; norm_num⟩
  z := z
  o := o
  hzo := hzo
  x1 := i0
  x2 := s i0
  hx := (h1 i0).symm
  ya := ⟨fun _ => z, canon_const hzo h1⟩
  yb := ⟨unit z o (s i0), canon_unit hzo h1 _⟩
  O := OM ⟨unit z o i0, canon_unit hzo h1 _⟩
  hab h := by
    have := congrFun (congrArg Subtype.val h) (s i0)
    simp [unit] at this; exact hzo this
  hOa h := by
    have := congrFun (congrArg Subtype.val h) i0
    simp [unit] at this; exact hzo this
  hOb h := h1 i0 (unit_inj hzo (congrArg Subtype.val h))
  G0 := by
    rw [sum_O, sum_unit hzo h1]
    have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [this]
  G1 := by
    rw [sum_O]
    simp [lM, mis, free_unit hzo, (h1 i0).symm, unit, hzo]; ring
  G2 := by
    rw [sum_O]
    simp [lM, mis, free_unit hzo]
  a0 := by
    refine (val_lM (⟨fun _ => z, canon_const hzo h1⟩ : YM s z o) fun _ => z).trans ?_
    have := val_mis_rep (s := s) (z := z) (o := o) (fun _ : ι => z)
    rw [this]; ring
  a1 := by simp [lM, mis, not_free_const hzo, hzo.symm]
  a2 := by simp [lM, mis, not_free_const hzo, hzo.symm]
  b0 := sum_unit hzo h1 _
  b1 := by simp [lM, mis, free_unit hzo, (h2 i0).symm, unit, hzo.symm, (h1 i0).symm]
  b2 := by simp [lM, mis, free_unit hzo, (h1 (s i0)).symm, unit, hzo]; ring

theorem cardM (hzo : z ≠ o) (h1 : ∀ i, s i ≠ i) (h2 : ∀ i, s (s i) ≠ i) :
    Fintype.card (YM s z o)
      = Fintype.card A ^ Fintype.card ι - Fintype.card ι * (Fintype.card A - 1) := by
  let p : (ι → A) → Prop := fun y => ∃ i a, a ≠ z ∧ y = Function.update (unit z o i) (s i) a
  have e : Fintype.card {y // p y} = Fintype.card (ι × {a : A // a ≠ z}) := by
    symm
    refine Fintype.card_of_bijective
      (f := fun q => ⟨Function.update (unit z o q.1) (s q.1) q.2.1, q.1, q.2.1, q.2.2, rfl⟩) ⟨?_, ?_⟩
    · intro q r h
      have := line_inj hzo h1 h2 (congrArg Subtype.val h)
      exact Prod.ext this.1 (Subtype.ext this.2)
    · rintro ⟨y, i, a, ha, rfl⟩
      exact ⟨(i, ⟨a, ha⟩), rfl⟩
  have e2 : Fintype.card {a : A // a ≠ z} = Fintype.card A - 1 := by
    simp [Fintype.card_subtype_compl (fun a : A => a = z)]
  have e3 : Fintype.card (YM s z o) = Fintype.card {y // ¬ p y} := Fintype.card_congr (Equiv.refl _)
  rw [e3, Fintype.card_subtype_compl p, e, Fintype.card_prod, e2, Fintype.card_fun]

theorem exists_facetM [Nonempty ι] (hzo : z ≠ o) (h1 : ∀ i, s i ≠ i) (h2 : ∀ i, s (s i) ≠ i)
    (h3 : Function.Surjective s) (K : ℕ)
    (hK : K = Fintype.card A ^ Fintype.card ι - Fintype.card ι * (Fintype.card A - 1)) :
    Nonempty (Facet ι A (Fin K)) := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have : Nonempty ι := ⟨i0⟩
  have hc : Fintype.card (Fin K) = Fintype.card (YM s z o) := by
    rw [cardM hzo h1 h2, Fintype.card_fin, hK]
  exact ⟨(facetM hzo h1 h2 h3 i0).reindex (Fintype.equivOfCardEq hc)⟩

end
end BellSharp

open BellSharp OMA.S_sharp_quantum_bell_setting_bound in
theorem OMA.solution : type_of% @OMA.S_sharp_quantum_bell_setting_bound.main := by
  classical
  intro X A B hX hA hB
  obtain ⟨m, rfl⟩ : ∃ m, A = m + 2 := ⟨A - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, B = k + 2 := ⟨B - 2, by omega⟩
  have hβ : (0 : Fin (k+2)) ≠ 1 := by simp
  rcases (show X = 2 ∨ 3 ≤ X by omega) with rfl | h3
  · have hc : Fintype.card (Fin (bellK 2 (m+2))) = Fintype.card (Y2 m) := by
      rw [Fintype.card_fin, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, bellK]
      have : (m+2)^2 = (m+1)*(m+1) + 1 + 2*(m+1) := by ring
      rw [this]; simp
    exact sharp_of_facet ((facet2 m).reindex (Fintype.equivOfCardEq hc)) 0 1 hβ
  · obtain ⟨n, rfl⟩ : ∃ n, X = n + 3 := ⟨X - 3, by omega⟩
    have h1 : ∀ i : Fin (n+3), i + 1 ≠ i := by
      intro i h; simp at h
    have h2 : ∀ i : Fin (n+3), i + 1 + 1 ≠ i := by
      intro i h
      rw [add_assoc, add_eq_left] at h
      have := congrArg Fin.val h
      simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < n + 3 by omega)] at this
    have hs : Function.Surjective fun i : Fin (n+3) => i + 1 := fun j => ⟨j - 1, by simp⟩
    have hzo : (0 : Fin (m+2)) ≠ 1 := by simp
    obtain ⟨F⟩ := exists_facetM hzo h1 h2 hs (bellK (n+3) (m+2)) (by simp [bellK])
    exact sharp_of_facet F 0 1 hβ
