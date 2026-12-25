import OMAStatements.S_sharp_quantum_bell_setting_bound
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-
Answer: yes, for all X, A, B ≥ 2.
Write c⁺ = max c 0. For each Bob setting y there is an additive score c_y on Alice's strategies f, such that
(H1) ∑ c_y⁺ is additive, (H2) the zeros of c_y determine it up to scale, (H3) (H1) is the only linear relation.
The scores are those of Zambrini Cruzeiro and Gisin, arXiv:2611.37893, Sections 7 and 8.
Take a maximally entangled state on a large classical block plus one qubit. The classical block sits on the
facet of the Bell inequality, and the qubit violates it, so the behavior is nonlocal. After removing any one
setting, (H2) and (H3) let the qubit part be absorbed by a bounded change of the uniform local model, which is
allowed as soon as the classical block is large enough.
-/
namespace QBell

open scoped BigOperators

/-- Solvability of a real linear system from the annihilator condition. -/
lemma solv {κ ι : Type} [Fintype κ] [Fintype ι] (M : κ → ι → ℝ) (b : κ → ℝ)
    (h : ∀ y : κ → ℝ, (∀ i, ∑ k, y k * M k i = 0) → ∑ k, y k * b k = 0) :
    ∃ x : ι → ℝ, ∀ k, ∑ i, M k i * x i = b k := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) := Matrix.mulVecLin (Matrix.of M)
  have hL : ∀ x k, L x k = ∑ i, M k i * x i := fun x k => rfl
  by_contra hne
  have hb : b ∉ LinearMap.range L := by
    rintro ⟨x, hx⟩
    exact hne ⟨x, fun k => by rw [← hx, hL]⟩
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_notMem hb
  have key : ∀ v : κ → ℝ, φ v = ∑ k, φ (fun j => if k = j then 1 else 0) * v k := by
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ φ v]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_comm]
  apply hφ
  rw [key]
  apply h
  intro i
  have h1 : L (Pi.single i 1) ∈ LinearMap.ker φ := hle ⟨_, rfl⟩
  have h2 : φ (L (Pi.single i 1)) = 0 := h1
  rw [key] at h2
  refine Eq.trans ?_ h2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hL]
  simp [Pi.single_apply]

variable {X A : ℕ}

/-- Additive function on deterministic strategies. -/
def T (k : Fin X → Fin A → ℝ) (f : Fin X → Fin A) : ℝ := ∑ x, k x (f x)

/-- Marginals of a weight on deterministic strategies. -/
def mg (v : (Fin X → Fin A) → ℝ) (x : Fin X) (a : Fin A) : ℝ := ∑ f, if f x = a then v f else 0

/-- Pairing. -/
def pr (k v : Fin X → Fin A → ℝ) : ℝ := ∑ x, ∑ a, k x a * v x a

lemma pr_mg (k : Fin X → Fin A → ℝ) (v : (Fin X → Fin A) → ℝ) :
    pr k (mg v) = ∑ f, v f * T k f := by
  unfold pr mg T
  simp_rw [Finset.mul_sum]
  have : ∀ x : Fin X, ∑ a, ∑ f : Fin X → Fin A, k x a * (if f x = a then v f else 0)
      = ∑ f : Fin X → Fin A, v f * k x (f x) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp [mul_comm]
  simp_rw [this]
  rw [Finset.sum_comm]

lemma sum_mg (v : (Fin X → Fin A) → ℝ) (x : Fin X) : ∑ a, mg v x a = ∑ f, v f := by
  unfold mg
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => by simp

lemma T_update (k : Fin X → Fin A → ℝ) (f : Fin X → Fin A) (x : Fin X) (a : Fin A) :
    T k (Function.update f x a) = T k f + (k x a - k x (f x)) := by
  unfold T
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ (fun i => k i (f i)) (Finset.mem_univ x)]
  have : ∑ i ∈ Finset.univ.erase x, k i (Function.update f x a i)
      = ∑ i ∈ Finset.univ.erase x, k i (f i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this, Function.update_self]
  ring

/-- A coefficient family representing the zero function pairs to zero with
every family having constant row sums. -/
lemma pr_zero (hA : 0 < A) (k v : Fin X → Fin A → ℝ) (hk : ∀ f, T k f = 0) (s : ℝ)
    (hv : ∀ x, ∑ a, v x a = s) : pr k v = 0 := by
  let f0 : Fin X → Fin A := fun _ => ⟨0, hA⟩
  have h1 : ∀ x a, k x a = k x (f0 x) := by
    intro x a
    have := T_update k f0 x a
    rw [hk, hk] at this
    linarith
  unfold pr
  have : ∀ x, ∑ a, k x a * v x a = k x (f0 x) * s := by
    intro x
    rw [← hv x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [h1 x a]
  simp_rw [this]
  rw [← Finset.sum_mul]
  have h0 := hk f0
  unfold T at h0
  rw [h0, zero_mul]

lemma pr_sub_left (k k' v : Fin X → Fin A → ℝ) (c : ℝ) :
    pr (fun x a => k x a - c * k' x a) v = pr k v - c * pr k' v := by
  unfold pr
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring

lemma T_sub (k k' : Fin X → Fin A → ℝ) (c : ℝ) (f : Fin X → Fin A) :
    T (fun x a => k x a - c * k' x a) f = T k f - c * T k' f := by
  unfold T
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]

lemma pr_sub_right (k v v' : Fin X → Fin A → ℝ) :
    pr k (fun x a => v x a - v' x a) = pr k v - pr k v' := by
  unfold pr
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring

section steps
variable {Y : Type} [Fintype Y] [DecidableEq Y]

lemma step1 (hA : 0 < A) (cp : Y → (Fin X → Fin A) → ℝ)
    (H3 : ∀ (l : Y → ℝ) (g' : Fin X → Fin A → ℝ), (∀ f, ∑ y, l y * cp y f = T g' f) →
      ∀ y y', l y = l y')
    (α : Fin X → Fin A → ℝ) (s : ℝ) (hα : ∀ x, ∑ a, α x a = s) (τ : Y → ℝ) (y₀ : Y) :
    ∃ ν : (Fin X → Fin A) → ℝ, (∀ x a, mg ν x a = α x a) ∧
      ∀ y, y ≠ y₀ → ∑ f, ν f * cp y f = τ y := by
  obtain ⟨ν, hν⟩ := solv (κ := (Fin X × Fin A) ⊕ Y) (ι := Fin X → Fin A)
    (Sum.elim (fun q f => if f q.1 = q.2 then 1 else 0) (fun y f => if y = y₀ then 0 else cp y f))
    (Sum.elim (fun q => α q.1 q.2) (fun y => if y = y₀ then 0 else τ y)) (by
      intro z hz
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type] at hz ⊢
      have e1 : ∀ f : Fin X → Fin A, ∑ x, ∑ a, z (Sum.inl (x, a)) * (if f x = a then (1:ℝ) else 0)
          = T (fun x a => z (Sum.inl (x, a))) f := by
        intro f
        unfold T
        refine Finset.sum_congr rfl fun x _ => ?_
        simp
      have h3 := H3 (fun y => if y = y₀ then 0 else z (Sum.inr y))
        (fun x a => - z (Sum.inl (x, a))) (by
          intro f
          have h := hz f
          rw [e1] at h
          have e2 : T (fun x a => - z (Sum.inl (x, a))) f = - T (fun x a => z (Sum.inl (x, a))) f := by
            unfold T; rw [Finset.sum_neg_distrib]
          rw [e2, eq_neg_iff_add_eq_zero, add_comm]
          refine Eq.trans ?_ h
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> simp)
      have h4 : ∀ y, y ≠ y₀ → z (Sum.inr y) = 0 := by
        intro y hy
        have := h3 y y₀
        simpa [hy] using this
      have h5 : ∑ y, z (Sum.inr y) * (if y = y₀ then 0 else τ y) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        split_ifs with hy
        · simp
        · rw [h4 y hy, zero_mul]
      rw [h5, add_zero]
      refine pr_zero hA (fun x a => z (Sum.inl (x, a))) α ?_ s hα
      intro f
      have h := hz f
      rw [e1] at h
      have h6 : ∑ y, z (Sum.inr y) * (if y = y₀ then 0 else cp y f) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        split_ifs with hy
        · simp
        · rw [h4 y hy, zero_mul]
      rw [h6, add_zero] at h
      exact h)
  refine ⟨ν, fun x a => ?_, fun y hy => ?_⟩
  · have := hν (Sum.inl (x, a))
    simp only [Sum.elim_inl] at this
    rw [← this]
    unfold mg
    exact Finset.sum_congr rfl fun f _ => by split_ifs <;> simp
  · have := hν (Sum.inr y)
    simp only [Sum.elim_inr, if_neg hy] at this
    rw [← this]
    exact Finset.sum_congr rfl fun f _ => by ring

lemma step2 (hA : 0 < A) (h : Fin X → Fin A → ℝ)
    (H2 : ∀ k : Fin X → Fin A → ℝ, (∀ f, T h f = 0 → T k f = 0) → ∃ κ : ℝ, ∀ f, T k f = κ * T h f)
    (r : Fin X → Fin A → ℝ) (s : ℝ) (hr : ∀ x, ∑ a, r x a = s) (h0 : pr h r = 0) :
    ∃ ξ : (Fin X → Fin A) → ℝ, (∀ f, T h f ≠ 0 → ξ f = 0) ∧ ∀ x a, mg ξ x a = r x a := by
  classical
  obtain ⟨u, hu⟩ := solv (κ := Fin X × Fin A) (ι := Fin X → Fin A)
    (fun q f => if f q.1 = q.2 then (if T h f = 0 then 1 else 0) else 0)
    (fun q => r q.1 q.2) (by
      intro z hz
      simp only [Fintype.sum_prod_type] at hz ⊢
      obtain ⟨κ, hκ⟩ := H2 (fun x a => z (x, a)) (by
        intro f hf
        have := hz f
        simp only [hf, if_true] at this
        rw [← this]
        unfold T
        refine Finset.sum_congr rfl fun x _ => ?_
        simp)
      have h1 := pr_zero hA (fun x a => z (x, a) - κ * h x a) r (by
        intro f
        rw [T_sub (fun x a => z (x, a)) h κ f, hκ f, sub_self]) s hr
      rw [pr_sub_left (fun x a => z (x, a)) h r κ, h0, mul_zero, sub_zero] at h1
      exact h1)
  refine ⟨fun f => if T h f = 0 then u f else 0, fun f hf => by simp [hf], fun x a => ?_⟩
  rw [← hu (x, a)]
  unfold mg
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h1 : f x = a <;> by_cases h2 : T h f = 0 <;> simp [h1, h2]

lemma step3 (hA : 0 < A) (h : Y → Fin X → Fin A → ℝ)
    (H2 : ∀ y, ∀ k : Fin X → Fin A → ℝ, (∀ f, T (h y) f = 0 → T k f = 0) →
      ∃ κ : ℝ, ∀ f, T k f = κ * T (h y) f)
    (H3 : ∀ (l : Y → ℝ) (g' : Fin X → Fin A → ℝ),
      (∀ f, ∑ y, l y * max (T (h y) f) 0 = T g' f) → ∀ y y', l y = l y')
    (α : Fin X → Fin A → ℝ) (s : ℝ) (hα : ∀ x, ∑ a, α x a = s)
    (β : Y → Fin X → Fin A → ℝ) (s' : Y → ℝ) (hβ : ∀ y x, ∑ a, β y x a = s' y) (y₀ : Y) :
    ∃ (ν : (Fin X → Fin A) → ℝ) (μ : Y → (Fin X → Fin A) → ℝ), (∀ x a, mg ν x a = α x a) ∧
      ∀ y, y ≠ y₀ → (∀ x a, mg (μ y) x a = β y x a) ∧ (∀ f, 0 < T (h y) f → μ y f = ν f) ∧
        (∀ f, T (h y) f < 0 → μ y f = 0) := by
  obtain ⟨ν, hν, hν2⟩ := step1 hA (fun y f => max (T (h y) f) 0) H3 α s hα
    (fun y => pr (h y) (β y)) y₀
  have : ∀ y, ∃ m : (Fin X → Fin A) → ℝ, y ≠ y₀ → (∀ x a, mg m x a = β y x a) ∧
      (∀ f, 0 < T (h y) f → m f = ν f) ∧ (∀ f, T (h y) f < 0 → m f = 0) := by
    intro y
    by_cases hy : y = y₀
    · exact ⟨0, fun h => absurd hy h⟩
    let ν' : (Fin X → Fin A) → ℝ := fun f => if 0 < T (h y) f then ν f else 0
    obtain ⟨ξ, hξ, hξ2⟩ := step2 hA (h y) (H2 y) (fun x a => β y x a - mg ν' x a)
      (s' y - ∑ f, ν' f) (by
        intro x
        rw [Finset.sum_sub_distrib, hβ, sum_mg]) (by
        rw [pr_sub_right (h y) (β y) (mg ν'), pr_mg, ← hν2 y hy, sub_eq_zero]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : 0 < T (h y) f
        · simp only [ν', if_pos hf, max_eq_left hf.le]
        · simp only [ν', if_neg hf, max_eq_right (not_lt.mp hf), mul_zero, zero_mul])
    refine ⟨fun f => ν' f + ξ f, fun _ => ⟨fun x a => ?_, fun f hf => ?_, fun f hf => ?_⟩⟩
    · have e : mg (fun f => ν' f + ξ f) x a = mg ν' x a + mg ξ x a := by
        unfold mg
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun f _ => by split_ifs <;> simp
      rw [e, hξ2]
      ring
    · simp only [ν', if_pos hf, hξ f hf.ne', add_zero]
    · simp only [ν', if_neg hf.not_gt, hξ f hf.ne, add_zero]
  choose μ hμ using this
  exact ⟨ν, μ, hν, hμ⟩

end steps

/-! ### Local models -/

open OMA.S_sharp_quantum_bell_setting_bound in
lemma local_of {B : ℕ} (S : Finset (Fin (bellK X A)))
    (p : Fin X → Fin (bellK X A) → Fin A → Fin B → ℝ)
    (lam : (Fin X → Fin A) → ℝ) (q : S → (Fin X → Fin A) → Fin B → ℝ)
    (h0 : ∀ f, 0 ≤ lam f) (h1 : ∑ f, lam f = 1) (hq : ∀ y f b, 0 ≤ q y f b)
    (hq1 : ∀ y f, ∑ b, q y f b = 1)
    (hp : ∀ x (y : S) a b, p x y.1 a b = ∑ f, if f x = a then lam f * q y f b else 0) :
    IsLocalOn X A B S p := by
  classical
  refine ⟨fun f g => lam f * ∏ y, q y f (g y), fun f g => ?_, ?_, ?_⟩
  · exact mul_nonneg (h0 f) (Finset.prod_nonneg fun y _ => hq y f _)
  · rw [← h1]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_sum]
    have := Finset.prod_univ_sum (fun _ : S => (Finset.univ : Finset (Fin B))) (fun y b => q y f b)
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp [hq1]
  · intro x y a b
    rw [hp]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : f x = a
    · simp only [hf, true_and, if_true]
      have := Finset.prod_univ_sum (fun _ : S => (Finset.univ : Finset (Fin B)))
        (fun z c => if z = y then (if c = b then q z f c else 0) else q z f c)
      rw [Fintype.piFinset_univ] at this
      have e1 : ∀ z : S, ∑ c, (if z = y then (if c = b then q z f c else 0) else q z f c)
          = if z = y then q z f b else 1 := by
        intro z
        split_ifs <;> simp [hq1]
      have e2 : ∀ g : S → Fin B,
          ∏ z, (if z = y then (if g z = b then q z f (g z) else 0) else q z f (g z))
          = if g y = b then ∏ z, q z f (g z) else 0 := by
        intro g
        by_cases hg : g y = b
        · rw [if_pos hg]
          refine Finset.prod_congr rfl fun z _ => ?_
          by_cases hz : z = y
          · subst hz; simp [hg]
          · simp [hz]
        · rw [if_neg hg]
          exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp [hg])
      simp_rw [e1, e2] at this
      have e3 : ∏ z : S, (if z = y then q z f b else 1) = q y f b := by
        simp
      rw [e3] at this
      rw [this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by split_ifs <;> simp
    · simp [hf]

/-! ### Quantum realisation by a maximally entangled state -/

open ComplexOrder in
lemma sor : StarOrderedRing ℂ :=
  StarOrderedRing.of_nonneg_iff' (fun {x y} hxy z => by
    rw [Complex.le_def] at hxy ⊢
    simp only [Complex.add_re, Complex.add_im]
    exact ⟨by linarith [hxy.1], by rw [hxy.2]⟩) (fun x => by
    rw [Complex.le_def]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨((Real.sqrt x.re : ℝ) : ℂ), ?_⟩
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h1]
      apply Complex.ext
      · simp
      · simpa using h2.symm
    · rintro ⟨s, rfl⟩
      rw [Complex.star_def]
      simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im]
      constructor
      · nlinarith [mul_self_nonneg s.re, mul_self_nonneg s.im]
      · ring)

open Matrix ComplexOrder in
lemma psd_of_proj {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (hs : ∀ i j, E i j = E j i)
    (hi : E * E = E) : (E.map (fun r : ℝ => (r : ℂ))).PosSemidef := by
  have h1 : (E.map (fun r : ℝ => (r : ℂ)))ᴴ * (E.map (fun r : ℝ => (r : ℂ)))
      = E.map (fun r : ℝ => (r : ℂ)) := by
    ext i j
    have h2 : (E * E) i j = E i j := by rw [hi]
    rw [Matrix.mul_apply] at h2 ⊢
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← h2]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by rw [hs k i]
  haveI : StarOrderedRing ℂ := sor
  rw [← h1]
  exact Matrix.posSemidef_conjTranspose_mul_self _

open OMA.S_sharp_quantum_bell_setting_bound Matrix ComplexOrder in
lemma quantum_fin {B n : ℕ} (hn : 0 < n)
    (M : Fin X → Fin A → Matrix (Fin n) (Fin n) ℝ)
    (N : Fin (bellK X A) → Fin B → Matrix (Fin n) (Fin n) ℝ)
    (hMs : ∀ x a i j, M x a i j = M x a j i) (hMi : ∀ x a, M x a * M x a = M x a)
    (hM1 : ∀ x, ∑ a, M x a = 1)
    (hNs : ∀ y b i j, N y b i j = N y b j i) (hNi : ∀ y b, N y b * N y b = N y b)
    (hN1 : ∀ y, ∑ b, N y b = 1)
    (p : Fin X → Fin (bellK X A) → Fin A → Fin B → ℝ)
    (hp : ∀ x y a b, p x y a b = (n : ℝ)⁻¹ * ∑ i, ∑ j, M x a i j * N y b i j) :
    IsQuantumBehavior X A B p := by
  classical
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let v : Fin n × Fin n → ℂ := fun q => if q.1 = q.2 then ((Real.sqrt n)⁻¹ : ℝ) else 0
  have hvv : ((Real.sqrt n)⁻¹ : ℝ) * ((Real.sqrt n)⁻¹ : ℝ) = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn'.le]
  have hvs : star v = v := by
    funext q
    simp only [Pi.star_apply, v]
    split_ifs
    · rw [Complex.star_def, Complex.conj_ofReal]
    · simp
  have hsum1 : ∀ {ι : Type} [Fintype ι] (E : ι → Matrix (Fin n) (Fin n) ℝ), ∑ a, E a = 1 →
      ∑ a, (E a).map (fun r : ℝ => (r : ℂ)) = 1 := by
    intro ι _ E hE
    ext i j
    have : (∑ a, E a) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by rw [hE]
    rw [Matrix.sum_apply] at this ⊢
    simp only [Matrix.map_apply]
    rw [← Complex.ofReal_sum, this]
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  refine ⟨n, n, hn, hn, vecMulVec v (star v), fun x a => (M x a).map (fun r : ℝ => (r : ℂ)),
    fun y b => (N y b).map (fun r : ℝ => (r : ℂ)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · haveI : StarOrderedRing ℂ := sor
    exact Matrix.posSemidef_vecMulVec_self_star v
  · rw [hvs]
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Fintype.sum_prod_type, v]
    have : ∀ i j : Fin n, (if i = j then (((Real.sqrt n)⁻¹ : ℝ) : ℂ) else 0) *
        (if i = j then (((Real.sqrt n)⁻¹ : ℝ) : ℂ) else 0) = if i = j then (((n : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
      intro i j
      split_ifs
      · rw [← Complex.ofReal_mul, hvv]
      · simp
    simp_rw [this]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ hn'.ne', Complex.ofReal_one]
  · exact fun x a => psd_of_proj _ (hMs x a) (hMi x a)
  · exact fun x => hsum1 _ (hM1 x)
  · exact fun y b => psd_of_proj _ (hNs y b) (hNi y b)
  · exact fun y => hsum1 _ (hN1 y)
  · intro x y a b
    rw [hvs, hp]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.map_apply, v]
    have e : ∀ i j k l : Fin n, (if i = j then (((Real.sqrt n)⁻¹ : ℝ) : ℂ) else 0) *
        (if k = l then (((Real.sqrt n)⁻¹ : ℝ) : ℂ) else 0) * ((M x a k i : ℂ) * (N y b l j : ℂ))
        = if i = j then (if k = l then (((n : ℝ)⁻¹ * (M x a k i * N y b l j) : ℝ) : ℂ) else 0) else 0 := by
      intro i j k l
      split_ifs
      · rw [← Complex.ofReal_mul, hvv]; push_cast; ring
      · simp
      · simp
      · simp
    simp_rw [e]
    have e2 : ∀ i j : Fin n, (∑ k, ∑ l, if i = j then
        (if k = l then (((n : ℝ)⁻¹ * (M x a k i * N y b l j) : ℝ) : ℂ) else 0) else 0)
        = if i = j then ∑ k, (((n : ℝ)⁻¹ * (M x a k i * N y b k j) : ℝ) : ℂ) else 0 := by
      intro i j
      split_ifs <;> simp
    simp_rw [e2]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hMs x a k i, hNs y b k i]

open OMA.S_sharp_quantum_bell_setting_bound Matrix in
lemma quantum_of {B : ℕ} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (M : Fin X → Fin A → Matrix I I ℝ) (N : Fin (bellK X A) → Fin B → Matrix I I ℝ)
    (hMs : ∀ x a i j, M x a i j = M x a j i) (hMi : ∀ x a, M x a * M x a = M x a)
    (hM1 : ∀ x, ∑ a, M x a = 1)
    (hNs : ∀ y b i j, N y b i j = N y b j i) (hNi : ∀ y b, N y b * N y b = N y b)
    (hN1 : ∀ y, ∑ b, N y b = 1)
    (p : Fin X → Fin (bellK X A) → Fin A → Fin B → ℝ)
    (hp : ∀ x y a b, p x y a b = (Fintype.card I : ℝ)⁻¹ * ∑ i, ∑ j, M x a i j * N y b i j) :
    IsQuantumBehavior X A B p := by
  let e := (Fintype.equivFin I).symm
  have hs : ∀ {ι : Type} [Fintype ι] (E : ι → Matrix I I ℝ), ∑ a, E a = 1 →
      ∑ a, (E a).submatrix e e = 1 := by
    intro ι _ E hE
    ext i j
    have : (∑ a, E a) (e i) (e j) = (1 : Matrix I I ℝ) (e i) (e j) := by rw [hE]
    rw [Matrix.sum_apply] at this ⊢
    simp only [Matrix.submatrix_apply]
    rw [this]
    simp [Matrix.one_apply]
  refine quantum_fin (n := Fintype.card I) Fintype.card_pos (fun x a => (M x a).submatrix e e)
    (fun y b => (N y b).submatrix e e) (fun x a i j => hMs x a _ _) (fun x a => ?_)
    (fun x => hs _ (hM1 x)) (fun y b i j => hNs y b _ _) (fun y b => ?_)
    (fun y => hs _ (hN1 y)) p (fun x y a b => ?_)
  · rw [Matrix.submatrix_mul_equiv, hMi]
  · rw [Matrix.submatrix_mul_equiv, hNi]
  · rw [hp]
    congr 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp e]
    rfl

/-! ### The abstract criterion -/

/-- Sum over all entries of the product of two matrices. -/
def ip {I : Type} [Fintype I] (P Q : Matrix I I ℝ) : ℝ := ∑ i, ∑ j, P i j * Q i j

lemma ip_sum_left {I ι : Type} [Fintype I] [Fintype ι] (P : ι → Matrix I I ℝ) (Q : Matrix I I ℝ) :
    ∑ a, ip (P a) Q = ip (∑ a, P a) Q := by
  unfold ip
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sum_apply, Finset.sum_mul]

/-- Entry pairing of block matrices with diagonal first block. -/
lemma ip_blocks {J : Type} [Fintype J] [DecidableEq J] (d e : J → ℝ)
    (P Q : Matrix (Fin 2) (Fin 2) ℝ) :
    ip (Matrix.fromBlocks (Matrix.diagonal d) 0 0 P) (Matrix.fromBlocks (Matrix.diagonal e) 0 0 Q)
      = ∑ j, d j * e j + ip P Q := by
  unfold ip
  rw [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_sum_type]
    simp

lemma big_sum (R : ℕ) (F : (Fin X → Fin A) → Bool → ℝ) :
    ∑ i : Fin R × (Fin X → Fin A) × Bool, F i.2.1 i.2.2 = R * ∑ f, ∑ t, F f t := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

lemma blocks_sq {J : Type} [Fintype J] [DecidableEq J] (d : J → ℝ) (hd : ∀ j, d j * d j = d j)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P * P = P) :
    Matrix.fromBlocks (Matrix.diagonal d) 0 0 P * Matrix.fromBlocks (Matrix.diagonal d) 0 0 P
      = Matrix.fromBlocks (Matrix.diagonal d) 0 0 P := by
  rw [Matrix.fromBlocks_multiply, Matrix.diagonal_mul_diagonal, hP]
  simp [hd]

/-- Data for which the construction works. -/
def Good (X A : ℕ) (Y : Type) [Fintype Y] : Prop :=
  ∃ (h : Y → Fin X → Fin A → ℝ) (g : Fin X → Fin A → ℝ)
    (M : Fin X → Fin A → Matrix (Fin 2) (Fin 2) ℝ) (E : Y → Matrix (Fin 2) (Fin 2) ℝ),
    (∀ f, ∑ y, max (T (h y) f) 0 = T g f) ∧
    (∀ y, ∀ k : Fin X → Fin A → ℝ, (∀ f, T (h y) f = 0 → T k f = 0) →
      ∃ κ : ℝ, ∀ f, T k f = κ * T (h y) f) ∧
    (∀ (l : Y → ℝ) (g' : Fin X → Fin A → ℝ),
      (∀ f, ∑ y, l y * max (T (h y) f) 0 = T g' f) → ∀ y y', l y = l y') ∧
    (∀ x a i j, M x a i j = M x a j i) ∧ (∀ x a, M x a * M x a = M x a) ∧
    (∀ x, ∑ a, M x a = 1) ∧ (∀ y i j, E y i j = E y j i) ∧ (∀ y, E y * E y = E y) ∧
    pr g (fun x a => ip (M x a) 1) < ∑ y, pr (h y) (fun x a => ip (M x a) (E y))

lemma Good.transport {Y Z : Type} [Fintype Y] [Fintype Z] (e : Z ≃ Y) (H : Good X A Y) :
    Good X A Z := by
  obtain ⟨h, g, M, E, H1, H2, H3, hs, hi, h1, hEs, hEi, hv⟩ := H
  refine ⟨fun z => h (e z), g, M, fun z => E (e z), ?_, fun z => H2 (e z), ?_, hs, hi, h1,
    fun z => hEs (e z), fun z => hEi (e z), ?_⟩
  · intro f
    rw [← H1 f]
    exact Equiv.sum_comp e (fun y => max (T (h y) f) 0)
  · intro l g' hl z z'
    have := H3 (fun y => l (e.symm y)) g' (by
      intro f
      rw [← hl f, ← Equiv.sum_comp e]
      simp) (e z) (e z')
    simpa using this
  · refine hv.trans_eq ?_
    exact (Equiv.sum_comp e (fun y => pr (h y) (fun x a => ip (M x a) (E y)))).symm

open OMA.S_sharp_quantum_bell_setting_bound in
lemma nonlocal_of {B : ℕ} (y₁ : Fin (bellK X A))
    (h : Fin (bellK X A) → Fin X → Fin A → ℝ) (g : Fin X → Fin A → ℝ)
    (H1 : ∀ f, ∑ y, max (T (h y) f) 0 = T g f)
    (p : Fin X → Fin (bellK X A) → Fin A → Fin B → ℝ) (b₁ : Fin B)
    (hp : pr g (fun x a => ∑ b, p x y₁ a b) < ∑ y, pr (h y) (fun x a => p x y a b₁)) :
    ¬ IsLocalOn X A B Finset.univ p := by
  classical
  rintro ⟨w, hw0, -, hw⟩
  let lam : (Fin X → Fin A) → ℝ := fun f => ∑ s, w f s
  let m : Fin (bellK X A) → (Fin X → Fin A) → ℝ :=
    fun y f => ∑ s, if s ⟨y, Finset.mem_univ y⟩ = b₁ then w f s else 0
  have hm0 : ∀ y f, 0 ≤ m y f := fun y f => Finset.sum_nonneg fun s _ => by
    split_ifs
    · exact hw0 f s
    · exact le_rfl
  have hml : ∀ y f, m y f ≤ lam f := fun y f => Finset.sum_le_sum fun s _ => by
    split_ifs
    · exact le_rfl
    · exact hw0 f s
  have e1 : ∀ y, (fun x a => p x y a b₁) = mg (m y) := by
    intro y; funext x a
    rw [hw x ⟨y, Finset.mem_univ y⟩ a b₁]
    unfold mg
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : f x = a <;> simp [hf, m]
  have e2 : (fun x a => ∑ b, p x y₁ a b) = mg lam := by
    funext x a
    simp_rw [fun b => hw x ⟨y₁, Finset.mem_univ y₁⟩ a b]
    unfold mg
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]
    by_cases hf : f x = a <;> simp [hf, lam]
  rw [e2, pr_mg] at hp
  simp_rw [e1, pr_mg] at hp
  refine absurd hp (not_lt.mpr ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun f _ => ?_
  rw [← H1 f, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have l0 : 0 ≤ lam f := (hm0 y f).trans (hml y f)
  rcases le_total (T (h y) f) 0 with hc | hc
  · rw [max_eq_right hc, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hm0 y f) hc
  · rw [max_eq_left hc]
    exact mul_le_mul_of_nonneg_right (hml y f) hc

/-- Number of the two copies on which Bob answers `b₁`. -/
noncomputable def wt (c : ℝ) : ℝ := if 0 < c then 2 else if c = 0 then 1 else 0

lemma wt_mul (c : ℝ) : wt c * c = 2 * max c 0 := by
  unfold wt
  split_ifs with h1 h2
  · rw [max_eq_left h1.le]
  · rw [h2]; simp
  · rw [max_eq_right (not_lt.mp h1)]; simp

/-- Classical response on the block. -/
noncomputable def rs (c : ℝ) (t : Bool) : ℝ := if 0 < c then 1 else if c = 0 then (if t then 1 else 0) else 0

lemma rs_sq (c : ℝ) (t : Bool) : rs c t * rs c t = rs c t := by
  unfold rs; split_ifs <;> simp

lemma rs_sum (c : ℝ) : ∑ t, rs c t = wt c := by
  unfold rs wt; split_ifs <;> simp

lemma mg_add (u v : (Fin X → Fin A) → ℝ) (r : ℝ) (x : Fin X) (a : Fin A) :
    mg (fun f => r * u f + v f) x a = r * mg u x a + mg v x a := by
  unfold mg
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ => by split_ifs <;> simp

lemma mg_smul (u : (Fin X → Fin A) → ℝ) (r : ℝ) (x : Fin X) (a : Fin A) :
    mg (fun f => r * u f) x a = r * mg u x a := by
  unfold mg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by split_ifs <;> simp

lemma pr_comb (k u v : Fin X → Fin A → ℝ) (n r : ℝ) :
    pr k (fun x a => n * (r * u x a + v x a)) = n * (r * pr k u + pr k v) := by
  unfold pr
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring

open OMA.S_sharp_quantum_bell_setting_bound in
theorem main_of_good {B : ℕ} (hA : 0 < A) (hB : 2 ≤ B) (hX : 0 < X) (y₁ : Fin (bellK X A))
    (H : Good X A (Fin (bellK X A))) :
    ∃ p : Fin X → Fin (bellK X A) → Fin A → Fin B → ℝ,
      IsQuantumBehavior X A B p ∧ ¬ IsLocalOn X A B Finset.univ p ∧
      ∀ y₀ : Fin (bellK X A), IsLocalOn X A B (Finset.univ.erase y₀) p := by
  classical
  obtain ⟨h, g, M, E, H1, H2, H3, hs, hi, h1, hEs, hEi, hv⟩ := H
  set α : Fin X → Fin A → ℝ := fun x a => ip (M x a) 1 with hα
  set β : Fin (bellK X A) → Fin X → Fin A → ℝ := fun y x a => ip (M x a) (E y) with hβ
  have hαs : ∀ x, ∑ a, α x a = 2 := by
    intro x
    simp only [hα]
    rw [ip_sum_left, h1]
    simp [ip, Matrix.one_apply]
  have hβs : ∀ y x, ∑ a, β y x a = ip 1 (E y) := by
    intro y x
    simp only [hβ]
    rw [ip_sum_left, h1]
  choose ν μ hν hμ using fun y₀ => step3 hA h H2 H3 α 2 hαs β (fun y => ip 1 (E y)) hβs y₀
  -- a bound for all corrections
  obtain ⟨R, hR⟩ := exists_nat_gt (∑ y₀, ∑ y, ∑ f, (|ν y₀ f| + |μ y₀ y f|))
  have hR' : ∀ y₀ y f, |ν y₀ f| + |μ y₀ y f| < R := by
    intro y₀ y f
    refine lt_of_le_of_lt ?_ hR
    have n1 : ∀ y₀ y f, 0 ≤ |ν y₀ f| + |μ y₀ y f| := fun _ _ _ => by positivity
    refine le_trans ?_ (Finset.single_le_sum (f := fun y₀ => ∑ y, ∑ f, (|ν y₀ f| + |μ y₀ y f|))
      (fun y₀ _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun f _ => n1 y₀ y f)
      (Finset.mem_univ y₀))
    refine le_trans ?_ (Finset.single_le_sum (f := fun y => ∑ f, (|ν y₀ f| + |μ y₀ y f|))
      (fun y _ => Finset.sum_nonneg fun f _ => n1 y₀ y f) (Finset.mem_univ y))
    exact Finset.single_le_sum (f := fun f => (|ν y₀ f| + |μ y₀ y f|))
      (fun f _ => n1 y₀ y f) (Finset.mem_univ f)
  let b₀ : Fin B := ⟨0, by omega⟩
  let b₁ : Fin B := ⟨1, by omega⟩
  have hb : b₀ ≠ b₁ := by simp [b₀, b₁]
  -- the index type of the local Hilbert space
  let I := (Fin R × (Fin X → Fin A) × Bool) ⊕ Fin 2
  let MM : Fin X → Fin A → Matrix I I ℝ := fun x a =>
    Matrix.fromBlocks (Matrix.diagonal fun i => if i.2.1 x = a then 1 else 0) 0 0 (M x a)
  let EE : Fin (bellK X A) → Matrix I I ℝ := fun y =>
    Matrix.fromBlocks (Matrix.diagonal fun i => rs (T (h y) i.2.1) i.2.2) 0 0 (E y)
  let NN : Fin (bellK X A) → Fin B → Matrix I I ℝ := fun y b =>
    if b = b₁ then EE y else if b = b₀ then 1 - EE y else 0
  have hMMs : ∀ x a i j, MM x a i j = MM x a j i := by
    intro x a i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [MM, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; rfl
      · rw [if_neg hij, if_neg (Ne.symm hij)]
    · simp [MM]
    · simp [MM]
    · simp only [MM, Matrix.fromBlocks_apply₂₂]; exact hs x a i j
  have hEEs : ∀ y i j, EE y i j = EE y j i := by
    intro y i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [EE, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; rfl
      · rw [if_neg hij, if_neg (Ne.symm hij)]
    · simp [EE]
    · simp [EE]
    · simp only [EE, Matrix.fromBlocks_apply₂₂]; exact hEs y i j
  have hMMi : ∀ x a, MM x a * MM x a = MM x a := by
    intro x a
    exact blocks_sq _ (fun j => by split_ifs <;> simp) _ (hi x a)
  have hEEi : ∀ y, EE y * EE y = EE y := by
    intro y
    exact blocks_sq _ (fun j => rs_sq _ _) _ (hEi y)
  have hMM1 : ∀ x, ∑ a, MM x a = 1 := by
    intro x
    ext i j
    rw [Matrix.sum_apply]
    rcases i with i | i <;> rcases j with j | j
    · simp only [MM, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, Matrix.one_apply, Sum.inl.injEq]
      split_ifs <;> simp
    · simp [MM, Matrix.one_apply]
    · simp [MM, Matrix.one_apply]
    · simp only [MM, Matrix.fromBlocks_apply₂₂]
      rw [← Matrix.sum_apply, h1]
      simp [Matrix.one_apply]
  have hNN1 : ∀ y, ∑ b, NN y b = 1 := by
    intro y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b₀⟩)]
    rw [Finset.sum_eq_zero]
    · simp [NN, hb]
    · intro b hb'
      simp only [Finset.mem_erase] at hb'
      simp [NN, hb'.1, hb'.2.1]
  let n : ℝ := (Fintype.card I : ℝ)
  have hnval : n = R * Fintype.card (Fin X → Fin A) * 2 + 2 := by
    simp only [n, I, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast; ring
  have hn : 0 < n := by rw [hnval]; positivity
  -- traces
  have tE : ∀ x a y, ip (MM x a) (EE y) = R * mg (fun f => wt (T (h y) f)) x a + β y x a := by
    intro x a y
    refine (ip_blocks _ _ _ _).trans ?_
    congr 1
    refine (big_sum R (fun f t => (if f x = a then 1 else 0) * rs (T (h y) f) t)).trans ?_
    congr 1
    unfold mg
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_sum, rs_sum]
    split_ifs <;> simp
  have t1 : ∀ x a, ip (MM x a) 1 = R * mg (fun _ => 2) x a + α x a := by
    intro x a
    have o : (1 : Matrix I I ℝ) = Matrix.fromBlocks (Matrix.diagonal fun _ => 1) 0 0 1 := by
      rw [Matrix.diagonal_one, Matrix.fromBlocks_one]
    rw [o]
    refine (ip_blocks _ _ _ _).trans ?_
    congr 1
    refine (big_sum R (fun f _ => (if f x = a then 1 else 0) * 1)).trans ?_
    congr 1
    unfold mg
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> simp
  let p : Fin X → Fin (bellK X A) → Fin A → Fin B → ℝ := fun x y a b => n⁻¹ * ip (MM x a) (NN y b)
  have ipsub : ∀ P Q Q' : Matrix I I ℝ, ip P (Q - Q') = ip P Q - ip P Q' := by
    intro P Q Q'
    unfold ip
    simp only [← Finset.sum_sub_distrib, Matrix.sub_apply, mul_sub]
  have p1 : ∀ x y a, p x y a b₁ = n⁻¹ * (R * mg (fun f => wt (T (h y) f)) x a + β y x a) := by
    intro x y a
    simp only [p, NN, if_true, tE]
  have p0 : ∀ x y a, p x y a b₀ = n⁻¹ * ((R * mg (fun _ => 2) x a + α x a)
      - (R * mg (fun f => wt (T (h y) f)) x a + β y x a)) := by
    intro x y a
    simp only [p, NN, if_neg hb, if_true, ipsub, tE, t1]
  have p2 : ∀ x y a b, b ≠ b₁ → b ≠ b₀ → p x y a b = 0 := by
    intro x y a b h1 h0
    simp [p, NN, h1, h0, ip]
  have psum : ∀ x y a, ∑ b, p x y a b = n⁻¹ * (R * mg (fun _ => 2) x a + α x a) := by
    intro x y a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b₀⟩)]
    rw [Finset.sum_eq_zero, p1, p0]
    · ring
    · intro b hb'
      simp only [Finset.mem_erase] at hb'
      exact p2 x y a b hb'.2.1 hb'.1
  refine ⟨p, ?_, ?_, ?_⟩
  · have : Nonempty I := ⟨Sum.inr 0⟩
    refine quantum_of MM NN hMMs hMMi hMM1 ?_ ?_ hNN1 p (fun x y a b => rfl)
    · intro y b i j
      simp only [NN]
      split_ifs
      · exact hEEs y i j
      · rw [Matrix.sub_apply, Matrix.sub_apply, hEEs y i j, Matrix.one_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; rfl
        · rw [if_neg hij, if_neg (Ne.symm hij)]
      · rfl
    · intro y b
      simp only [NN]
      split_ifs
      · exact hEEi y
      · rw [mul_sub, sub_mul, sub_mul, hEEi]; simp
      · simp
  · refine nonlocal_of y₁ h g H1 p b₁ ?_
    simp_rw [psum, p1, pr_comb]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hn)
    have e : pr g (mg fun _ => 2) = ∑ y, pr (h y) (mg fun f => wt (T (h y) f)) := by
      simp_rw [pr_mg, wt_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_sum, H1 f]
    have e' : ∀ v : (Fin X → Fin A) → ℝ, (fun x a => mg v x a) = mg v := fun v => rfl
    simp only [e'] at *
    rw [e]
    linarith [hv]
  · intro y₀
    let lam : (Fin X → Fin A) → ℝ := fun f => n⁻¹ * (2 * R + ν y₀ f)
    let m : Fin (bellK X A) → (Fin X → Fin A) → ℝ :=
      fun y f => n⁻¹ * (R * wt (T (h y) f) + μ y₀ y f)
    have hlam : ∀ f, 0 < lam f := by
      intro f
      refine mul_pos (inv_pos.mpr hn) ?_
      have h2 := hR' y₀ y₁ f
      have h3 := neg_abs_le (ν y₀ f)
      have h4 := abs_nonneg (μ y₀ y₁ f)
      have h5 := abs_nonneg (ν y₀ f)
      linarith
    have hm : ∀ y, y ≠ y₀ → ∀ f, 0 ≤ m y f ∧ m y f ≤ lam f := by
      intro y hy f
      obtain ⟨-, q1, q2⟩ := hμ y₀ y hy
      have h2 := hR' y₀ y f
      have h3 := neg_abs_le (ν y₀ f)
      have h4 := neg_abs_le (μ y₀ y f)
      have h5 := le_abs_self (μ y₀ y f)
      have h6 := abs_nonneg (ν y₀ f)
      have h7 := abs_nonneg (μ y₀ y f)
      have hni := (inv_pos.mpr hn).le
      rcases lt_trichotomy (T (h y) f) 0 with hc | hc | hc
      · have w0 : wt (T (h y) f) = 0 := by unfold wt; rw [if_neg hc.not_gt, if_neg hc.ne]
        have : m y f = 0 := by simp only [m, w0, q2 f hc]; ring
        rw [this]
        exact ⟨le_rfl, (hlam f).le⟩
      · have w0 : wt (T (h y) f) = 1 := by unfold wt; rw [hc]; simp
        refine ⟨mul_nonneg hni ?_, mul_le_mul_of_nonneg_left ?_ hni⟩ <;> rw [w0] <;> linarith
      · have w0 : wt (T (h y) f) = 2 := by unfold wt; rw [if_pos hc]
        have : m y f = lam f := by simp only [m, lam, w0, q1 f hc]; ring
        rw [this]
        exact ⟨(hlam f).le, le_rfl⟩
    refine local_of _ p lam
      (fun y f b => if b = b₁ then m y.1 f / lam f else if b = b₀ then 1 - m y.1 f / lam f else 0)
      (fun f => (hlam f).le) ?_ ?_ ?_ ?_
    · simp only [lam]
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have : ∑ f, ν y₀ f = 2 := by
        rw [← sum_mg (ν y₀) ⟨0, hX⟩, ← hαs ⟨0, hX⟩]
        exact Finset.sum_congr rfl fun a _ => hν y₀ _ a
      rw [this]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [show (Fintype.card (Fin X → Fin A) : ℝ) * (2 * R) + 2 = n by rw [hnval]; ring]
      exact inv_mul_cancel₀ hn.ne'
    · intro y f b
      obtain ⟨u1, u2⟩ := hm y.1 (Finset.ne_of_mem_erase y.2) f
      split_ifs
      · exact div_nonneg u1 (hlam f).le
      · rw [sub_nonneg]; exact div_le_one_of_le₀ u2 (hlam f).le
      · exact le_rfl
    · intro y f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b₀⟩)]
      rw [Finset.sum_eq_zero]
      · simp [hb]
      · intro b hb'
        simp only [Finset.mem_erase] at hb'
        simp [hb'.1, hb'.2.1]
    · intro x y a b
      obtain ⟨q0, -, -⟩ := hμ y₀ y.1 (Finset.ne_of_mem_erase y.2)
      have mm : mg (m y.1) x a = n⁻¹ * (R * mg (fun f => wt (T (h y.1) f)) x a + β y.1 x a) := by
        simp only [m]
        rw [mg_smul, mg_add, q0]
      have ml : mg lam x a = n⁻¹ * (R * mg (fun _ => 2) x a + α x a) := by
        simp only [lam]
        rw [mg_smul, ← hν y₀ x a, ← mg_add]
        simp only [mul_comm]
      by_cases h1 : b = b₁
      · rw [h1, p1, ← mm]
        unfold mg
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [if_pos rfl, mul_div_cancel₀ _ (hlam f).ne']
      · by_cases h0 : b = b₀
        · rw [h0, p0, mul_sub, ← mm, ← ml]
          unfold mg
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [if_neg hb, if_pos rfl, mul_sub, mul_div_cancel₀ _ (hlam f).ne']
          split_ifs <;> simp
        · rw [p2 x y.1 a b h1 h0]
          symm
          refine Finset.sum_eq_zero fun f _ => ?_
          simp [h1, h0]

/-! ### Cell functions -/

/-- `1 -` (number of mismatches with `α` inside `J`). -/
def hc {n A : ℕ} (J : Finset (Fin (n + 1))) (α : Fin (n + 1) → Fin A) (x : Fin (n + 1)) (a : Fin A) : ℝ :=
  (if x = 0 then 1 else 0) - (if x ∈ J ∧ a ≠ α x then 1 else 0)

lemma T_hc {n A : ℕ} (J : Finset (Fin (n + 1))) (α f : Fin (n + 1) → Fin A) :
    T (hc J α) f = 1 - ((Finset.univ.filter fun x => x ∈ J ∧ f x ≠ α x).card : ℝ) := by
  unfold T hc
  rw [Finset.sum_sub_distrib]
  simp

lemma max_hc {n A : ℕ} (J : Finset (Fin (n + 1))) (α f : Fin (n + 1) → Fin A) :
    max (T (hc J α) f) 0 = if ∀ x ∈ J, f x = α x then 1 else 0 := by
  rw [T_hc]
  split_ifs with h
  · have : (Finset.univ.filter fun x => x ∈ J ∧ f x ≠ α x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro x - ⟨h1, h2⟩
      exact h2 (h x h1)
    rw [this]; simp
  · have : 1 ≤ (Finset.univ.filter fun x => x ∈ J ∧ f x ≠ α x).card := by
      rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      exact h fun x hx => by
        by_contra hh
        exact hne (Finset.mem_univ x) ⟨hx, hh⟩
    have h2 : (1:ℝ) ≤ ((Finset.univ.filter fun x => x ∈ J ∧ f x ≠ α x).card : ℝ) := by
      exact_mod_cast this
    exact max_eq_right (by linarith)

lemma H2_hc {n m : ℕ} (J : Finset (Fin (n + 1))) (hJ : J.Nonempty) (α : Fin (n + 1) → Fin (m + 2))
    (k : Fin (n + 1) → Fin (m + 2) → ℝ) (hk : ∀ f, T (hc J α) f = 0 → T k f = 0) :
    ∃ κ : ℝ, ∀ f, T k f = κ * T (hc J α) f := by
  have base : T (hc J α) α = 1 := by rw [T_hc]; simp
  have a1 : ∀ x ∈ J, ∀ a, a ≠ α x → k x a - k x (α x) = - T k α := by
    intro x hx a ha
    have := hk (Function.update α x a) (by
      rw [T_update, base]; simp [hc, hx, ha])
    rw [T_update] at this
    linarith
  have a2 : ∀ x, x ∉ J → ∀ a, k x a - k x (α x) = 0 := by
    intro x hx a
    obtain ⟨z, hz⟩ := hJ
    have hzx : x ≠ z := fun h => hx (h ▸ hz)
    obtain ⟨c, hc'⟩ := exists_ne (α z)
    have u1 := hk (Function.update α z c) (by
      rw [T_update, base]; simp [hc, hz, hc'])
    have u2 := hk (Function.update (Function.update α z c) x a) (by
      rw [T_update, T_update, base]; simp [hc, hz, hc', hx])
    rw [T_update, u1, Function.update_of_ne hzx] at u2
    linarith
  refine ⟨T k α, fun f => ?_⟩
  have e : T k f = T k α + ∑ x, (k x (f x) - k x (α x)) := by
    unfold T; rw [Finset.sum_sub_distrib]; ring
  have e2 : ∀ x, k x (f x) - k x (α x) = - T k α * (if x ∈ J ∧ f x ≠ α x then 1 else 0) := by
    intro x
    by_cases hx : x ∈ J
    · by_cases ha : f x = α x
      · simp [ha]
      · rw [a1 x hx _ ha]; simp [hx, ha]
    · rw [a2 x hx]; simp [hx]
  rw [e, Finset.sum_congr rfl fun x _ => e2 x, ← Finset.mul_sum, T_hc]
  simp
  ring

/-! ### Alice's qubit measurements -/

/-- First projector. -/
noncomputable def P0 : Matrix (Fin 2) (Fin 2) ℝ := !![1/10, -3/10; -3/10, 9/10]
/-- Second projector. -/
noncomputable def Q0 : Matrix (Fin 2) (Fin 2) ℝ := !![1/10, 3/10; 3/10, 9/10]
/-- Bob's projector for `1 - P0 - Q0`. -/
noncomputable def E0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
/-- Bob's projector for `Q0 - P0`. -/
noncomputable def E1 : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, 1/2; 1/2, 1/2]
/-- Bob's projector for `P0 - Q0`. -/
noncomputable def E2 : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, -1/2; -1/2, 1/2]

/-- Projector of outcome 1 in setting `x`. -/
noncomputable def Px {n : ℕ} (x : Fin (n + 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  if x = 0 then P0 else if x = 1 then Q0 else 0

/-- Alice's measurements. -/
noncomputable def Mq {n m : ℕ} (x : Fin (n + 2)) (a : Fin (m + 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  if a = 0 then 1 - Px x else if a = 1 then Px x else 0

lemma P0i : P0 * P0 = P0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P0, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
lemma Q0i : Q0 * Q0 = Q0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q0, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
lemma E0i : E0 * E0 = E0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E0, Matrix.mul_apply, Fin.sum_univ_two]
lemma E1i : E1 * E1 = E1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E1, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
lemma E2i : E2 * E2 = E2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
lemma P0s (i j : Fin 2) : P0 i j = P0 j i := by fin_cases i <;> fin_cases j <;> simp [P0]
lemma Q0s (i j : Fin 2) : Q0 i j = Q0 j i := by fin_cases i <;> fin_cases j <;> simp [Q0]
lemma E0s (i j : Fin 2) : E0 i j = E0 j i := by fin_cases i <;> fin_cases j <;> simp [E0]
lemma E1s (i j : Fin 2) : E1 i j = E1 j i := by fin_cases i <;> fin_cases j <;> simp [E1]
lemma E2s (i j : Fin 2) : E2 i j = E2 j i := by fin_cases i <;> fin_cases j <;> simp [E2]

lemma Px_i {n : ℕ} (x : Fin (n + 2)) : Px x * Px x = Px x := by
  unfold Px; split_ifs
  · exact P0i
  · exact Q0i
  · simp

lemma Px_s {n : ℕ} (x : Fin (n + 2)) (i j : Fin 2) : Px x i j = Px x j i := by
  unfold Px; split_ifs
  · exact P0s i j
  · exact Q0s i j
  · rfl

lemma Mq_s {n m : ℕ} (x : Fin (n + 2)) (a : Fin (m + 2)) (i j : Fin 2) : Mq x a i j = Mq x a j i := by
  unfold Mq; split_ifs
  · rw [Matrix.sub_apply, Matrix.sub_apply, Px_s x i j, Matrix.one_apply, Matrix.one_apply]
    simp only [eq_comm]
  · exact Px_s x i j
  · rfl

lemma Mq_i {n m : ℕ} (x : Fin (n + 2)) (a : Fin (m + 2)) : Mq x a * Mq x a = Mq x a := by
  unfold Mq; split_ifs
  · rw [mul_sub, sub_mul, sub_mul, Px_i]; simp
  · exact Px_i x
  · simp

lemma row {n m : ℕ} (x : Fin (n + 2)) (k : Fin (m + 2) → ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ) :
    ∑ a, k a * ip (Mq x a) E = k 0 * ip (1 - Px x) E + k 1 * ip (Px x) E := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · have : (Fin.succ 0 : Fin (m + 2)) = 1 := rfl
    rw [this]
    simp [Mq]
  · intro i _
    have h0 : (i.succ.succ : Fin (m + 2)) ≠ 0 := Fin.succ_ne_zero _
    have h1 : (i.succ.succ : Fin (m + 2)) ≠ 1 := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [Mq, h0, h1, ip]

lemma Mq_1 {n m : ℕ} (x : Fin (n + 2)) : ∑ a : Fin (m + 2), Mq x a = 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · have : (Fin.succ 0 : Fin (m + 2)) = 1 := rfl
    rw [this]
    simp [Mq]
  · intro i _
    have h0 : (i.succ.succ : Fin (m + 2)) ≠ 0 := Fin.succ_ne_zero _
    have h1 : (i.succ.succ : Fin (m + 2)) ≠ 1 := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [Mq, h0, h1]

lemma ip_zero (P : Matrix (Fin 2) (Fin 2) ℝ) : ip P 0 = 0 := by simp [ip]

lemma ip_two (P E : Matrix (Fin 2) (Fin 2) ℝ) :
    ip P E = P 0 0 * E 0 0 + P 0 1 * E 0 1 + (P 1 0 * E 1 0 + P 1 1 * E 1 1) := by
  simp [ip, Fin.sum_univ_two]

lemma pr_ip_zero {X A : ℕ} (k : Fin X → Fin A → ℝ) (M : Fin X → Fin A → Matrix (Fin 2) (Fin 2) ℝ) :
    pr k (fun x a => ip (M x a) 0) = 0 := by
  simp [pr, ip_zero]

/-- Value of a cell function whose reference string vanishes beyond the first two settings. -/
lemma pr_hc {n m : ℕ} (J : Finset (Fin (n + 2))) (α : Fin (n + 2) → Fin (m + 2))
    (hα : ∀ x, x ≠ 0 → x ≠ 1 → α x = 0) (E : Matrix (Fin 2) (Fin 2) ℝ) :
    pr (hc J α) (fun x a => ip (Mq x a) E)
      = (hc J α 0 0 * ip (1 - P0) E + hc J α 0 1 * ip P0 E)
        + (hc J α 1 0 * ip (1 - Q0) E + hc J α 1 1 * ip Q0 E) := by
  unfold pr
  simp_rw [row]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · have : (Fin.succ 0 : Fin (n + 2)) = 1 := rfl
    rw [this]
    simp [Px]
  · intro i _
    have h0 : (i.succ.succ : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero _
    have h1 : (i.succ.succ : Fin (n + 2)) ≠ 1 := by
      intro h; have := congrArg Fin.val h; simp at this
    have h2 := hα _ h0 h1
    simp [Px, h0, h1, hc, h2, ip]

/-! ### At least three settings for Alice: the cube partition -/

section cube
variable {n m : ℕ}

/-- The `a`-th point of line `i`. -/
def pt (i : Fin (n + 3)) (a : Fin (m + 2)) : Fin (n + 3) → Fin (m + 2) :=
  Function.update (fun j => if j = i - 1 then 1 else 0) i a

lemma fin_one_ne : (1 : Fin (n + 3)) ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

lemma fin_two_ne : (1 : Fin (n + 3)) + 1 ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_add] at this
  simp only [Fin.val_one, Fin.val_zero] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

lemma sub_one_ne (i : Fin (n + 3)) : i - 1 ≠ i := by
  intro h
  exact fin_one_ne (sub_eq_self.mp h)

lemma pt_self (i : Fin (n + 3)) (a : Fin (m + 2)) : pt i a i = a := by simp [pt]

lemma pt_ne (i j : Fin (n + 3)) (a : Fin (m + 2)) (h : j ≠ i) :
    pt i a j = if j = i - 1 then 1 else 0 := by simp [pt, h]

lemma pt_inj {i i' : Fin (n + 3)} {a a' : Fin (m + 2)} (h : pt i a = pt i' a') : i = i' ∧ a = a' := by
  have key : ∀ {i i' : Fin (n + 3)} {a a' : Fin (m + 2)}, pt i a = pt i' a' → i ≠ i' → i - 1 = i' := by
    intro i i' a a' h hne
    by_contra h1
    have h2 := congrFun h (i - 1)
    rw [pt_ne i _ a (sub_one_ne i), pt_ne i' _ a' h1, if_pos rfl] at h2
    have h3 : i - 1 ≠ i' - 1 := fun h => hne (sub_left_injective h)
    rw [if_neg h3] at h2
    exact absurd h2 (by intro h; have := congrArg Fin.val h; simp at this)
  have hi : i = i' := by
    by_contra hne
    have h1 := key h hne
    have h2 := key h.symm (Ne.symm hne)
    rw [← h1, sub_sub] at h2
    exact fin_two_ne (sub_eq_self.mp h2)
  subst hi
  refine ⟨rfl, ?_⟩
  have := congrFun h i
  rwa [pt_self, pt_self] at this

/-- Cells: the lines, and all strings on no line. -/
abbrev CY (n m : ℕ) : Type :=
  Fin (n + 3) ⊕ {f : Fin (n + 3) → Fin (m + 2) // ∀ i, f ≠ pt i (f i)}

/-- Coordinates fixed in a cell. -/
def cJ : CY n m → Finset (Fin (n + 3))
  | Sum.inl i => Finset.univ.erase i
  | Sum.inr _ => Finset.univ

/-- Reference string of a cell. -/
def cα : CY n m → Fin (n + 3) → Fin (m + 2)
  | Sum.inl i => pt i 0
  | Sum.inr s => s.1

lemma cell_inl (i : Fin (n + 3)) (f : Fin (n + 3) → Fin (m + 2)) :
    (∀ x ∈ cJ (Sum.inl i : CY n m), f x = cα (Sum.inl i : CY n m) x) ↔ f = pt i (f i) := by
  constructor
  · intro h
    funext x
    by_cases hx : x = i
    · subst hx; rw [pt_self]
    · rw [h x (by simp [cJ, hx]), pt_ne i x _ hx]
      simp only [cα]
      rw [pt_ne i x _ hx]
  · intro h x hx
    have hx' : x ≠ i := by simpa [cJ] using hx
    rw [h]
    simp only [cα]
    rw [pt_ne i x _ hx', pt_ne i x _ hx']

lemma cell_inr (s : {f : Fin (n + 3) → Fin (m + 2) // ∀ i, f ≠ pt i (f i)})
    (f : Fin (n + 3) → Fin (m + 2)) :
    (∀ x ∈ cJ (Sum.inr s : CY n m), f x = cα (Sum.inr s : CY n m) x) ↔ f = s.1 := by
  constructor
  · intro h; funext x; exact h x (by simp [cJ])
  · intro h x _; rw [h]; rfl

lemma cell_unique (f : Fin (n + 3) → Fin (m + 2)) (y y' : CY n m)
    (h : ∀ x ∈ cJ y, f x = cα y x) (h' : ∀ x ∈ cJ y', f x = cα y' x) : y = y' := by
  rcases y with i | s <;> rcases y' with i' | s'
  · rw [cell_inl] at h h'
    rw [(pt_inj (h.symm.trans h')).1]
  · rw [cell_inl] at h; rw [cell_inr] at h'
    exact absurd (h' ▸ h) (s'.2 i)
  · rw [cell_inr] at h; rw [cell_inl] at h'
    exact absurd (h ▸ h') (s.2 i')
  · rw [cell_inr] at h h'
    rw [Subtype.ext (h.symm.trans h')]

lemma cell_exists (f : Fin (n + 3) → Fin (m + 2)) : ∃ y : CY n m, ∀ x ∈ cJ y, f x = cα y x := by
  by_cases h : ∃ i, f = pt i (f i)
  · obtain ⟨i, hi⟩ := h
    exact ⟨Sum.inl i, (cell_inl i f).mpr hi⟩
  · push_neg at h
    exact ⟨Sum.inr ⟨f, h⟩, (cell_inr _ f).mpr rfl⟩

lemma cell_sum (l : CY n m → ℝ) (f : Fin (n + 3) → Fin (m + 2)) (y : CY n m)
    (h : ∀ x ∈ cJ y, f x = cα y x) :
    ∑ z, l z * max (T (hc (cJ z) (cα z)) f) 0 = l y := by
  rw [Finset.sum_eq_single y]
  · rw [max_hc, if_pos h, mul_one]
  · intro z _ hz
    rw [max_hc, if_neg, mul_zero]
    intro h'
    exact hz (cell_unique f z y h' h)
  · simp

/-- Bob's projectors in the cube case. -/
noncomputable def cE : CY n m → Matrix (Fin 2) (Fin 2) ℝ
  | Sum.inl i => if i = 1 then P0 else if i = 1 + 1 then E1 else 0
  | Sum.inr s => if s.1 = 0 then E0 else 0

lemma good_cube (n m : ℕ) : Good (n + 3) (m + 2) (CY n m) := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  have x10 : (1 : Fin (n + 3)) ≠ 0 := fin_one_ne
  have x20 : (1 : Fin (n + 3)) + 1 ≠ 0 := fin_two_ne
  have x21 : (1 : Fin (n + 3)) + 1 ≠ 1 := fun h => x10 (add_eq_left.mp h)
  refine ⟨fun y => hc (cJ y) (cα y), fun x _ => if x = 0 then 1 else 0, Mq, cE, ?_, ?_, ?_,
    Mq_s, Mq_i, Mq_1, ?_, ?_, ?_⟩
  · intro f
    obtain ⟨y, hy⟩ := cell_exists f
    have := cell_sum (fun _ => 1) f y hy
    simp only [one_mul] at this
    rw [this]
    simp [T]
  · intro y k hk
    refine H2_hc (cJ y) ?_ (cα y) k hk
    rcases y with i | s
    · exact ⟨i - 1, by simp [cJ, sub_one_ne]⟩
    · exact ⟨0, by simp [cJ]⟩
  · intro l g' hl
    have c1 : ∀ i a, g' i a = g' i 0 := by
      intro i a
      have e1 := (hl (pt i a)).symm.trans (cell_sum l (pt i a) (Sum.inl i) ((cell_inl i _).mpr (by rw [pt_self])))
      have e2 := (hl (pt i 0)).symm.trans (cell_sum l (pt i 0) (Sum.inl i) ((cell_inl i _).mpr (by rw [pt_self])))
      have e3 : pt i a = Function.update (pt i 0) i a := by simp [pt]
      rw [e3, T_update, e2, pt_self] at e1
      linarith
    have c2 : ∀ y, l y = ∑ i, g' i 0 := by
      intro y
      have e1 := (hl (cα y)).symm.trans (cell_sum l (cα y) y (fun _ _ => rfl))
      rw [← e1]
      unfold T
      exact Finset.sum_congr rfl fun i _ => c1 i _
    intro y y'
    rw [c2, c2]
  · rintro (i | s) a b
    · simp only [cE]; split_ifs
      · exact P0s a b
      · exact E1s a b
      · rfl
    · simp only [cE]; split_ifs
      · exact E0s a b
      · rfl
  · rintro (i | s)
    · simp only [cE]; split_ifs
      · exact P0i
      · exact E1i
      · simp
    · simp only [cE]; split_ifs
      · exact E0i
      · simp
  · have hg : pr (fun (x : Fin (n + 3)) (_ : Fin (m + 2)) => if x = 0 then (1:ℝ) else 0)
        (fun x a => ip (Mq x a) 1) = 2 := by
      unfold pr
      rw [Finset.sum_eq_single (0 : Fin (n + 3))]
      · simp only [if_true, one_mul]
        rw [ip_sum_left, Mq_1, ip_two]
        simp; norm_num
      · intro x _ hx; simp [hx]
      · simp
    rw [hg, Fintype.sum_sum_type]
    -- the singleton cell of the zero string
    have hz : ∀ i, (0 : Fin (n + 3) → Fin (m + 2)) ≠ pt i ((0 : Fin (n + 3) → Fin (m + 2)) i) := by
      intro i h
      have := congrFun h (i - 1)
      rw [pt_ne i _ _ (sub_one_ne i), if_pos rfl] at this
      exact h01 this
    have s2 : ∑ s : {f : Fin (n + 3) → Fin (m + 2) // ∀ i, f ≠ pt i (f i)},
        pr (hc (cJ (Sum.inr s : CY n m)) (cα (Sum.inr s : CY n m)))
          (fun x a => ip (Mq x a) (cE (Sum.inr s : CY n m))) = 8/10 := by
      rw [Finset.sum_eq_single ⟨0, hz⟩]
      · refine (pr_hc _ _ (fun x _ _ => rfl) _).trans ?_
        simp only [cE, cJ, cα, if_true]
        simp only [hc, Finset.mem_univ, true_and, Pi.zero_apply, ne_eq, not_true_eq_false, if_false,
          if_true, h01.symm, not_false_eq_true, x10, ip_two]
        simp [P0, Q0, E0]
        norm_num
      · intro s _ hs
        have : s.1 ≠ 0 := fun h => hs (Subtype.ext h)
        simp only [cE, if_neg this]
        exact pr_ip_zero _ _
      · simp
    have s1 : ∑ i : Fin (n + 3), pr (hc (cJ (Sum.inl i : CY n m)) (cα (Sum.inl i : CY n m)))
          (fun x a => ip (Mq x a) (cE (Sum.inl i : CY n m))) = 1 + 6/10 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨x21, Finset.mem_univ (1 + 1)⟩),
        Finset.sum_eq_zero, add_zero]
      · congr 1
        · rw [pr_hc]
          · have v0 : cα (Sum.inl 1 : CY n m) 0 = 1 := by
              simp only [cα]; rw [pt_ne _ _ _ x10.symm, if_pos (sub_self _).symm]
            have j0 : (0 : Fin (n + 3)) ∈ cJ (Sum.inl 1 : CY n m) := by simp [cJ, x10.symm]
            have j1 : (1 : Fin (n + 3)) ∉ cJ (Sum.inl 1 : CY n m) := by simp [cJ]
            simp only [cE, if_true]
            simp only [hc, v0, j0, j1, true_and, false_and, ne_eq, not_true_eq_false, if_false,
              if_true, h01, not_false_eq_true, x10, ip_two]
            simp [P0, Q0]
            norm_num
          · intro x hx hx1
            simp only [cα]
            rw [pt_ne _ _ _ hx1, sub_self, if_neg hx]
        · rw [pr_hc]
          · have v0 : cα (Sum.inl (1 + 1) : CY n m) 0 = 0 := by
              simp only [cα]; rw [pt_ne _ _ _ x20.symm, add_sub_cancel_right, if_neg x10.symm]
            have v1 : cα (Sum.inl (1 + 1) : CY n m) 1 = 1 := by
              simp only [cα]; rw [pt_ne _ _ _ x21.symm, add_sub_cancel_right, if_pos rfl]
            have j0 : (0 : Fin (n + 3)) ∈ cJ (Sum.inl (1 + 1) : CY n m) := by simp [cJ, x20.symm]
            have j1 : (1 : Fin (n + 3)) ∈ cJ (Sum.inl (1 + 1) : CY n m) := by simp [cJ, x21.symm]
            simp only [cE, if_true, if_neg x21]
            simp only [hc, v0, v1, j0, j1, true_and, ne_eq, not_true_eq_false, if_false,
              if_true, h01, h01.symm, not_false_eq_true, x10, ip_two]
            simp [P0, Q0, E1]
            norm_num
          · intro x hx hx1
            simp only [cα]
            by_cases h2 : x = 1 + 1
            · rw [h2, pt_self]
            · rw [pt_ne _ _ _ h2, add_sub_cancel_right, if_neg hx1]
      · intro i hi
        simp only [Finset.mem_erase] at hi
        simp only [cE, if_neg hi.1, if_neg hi.2.1]
        exact pr_ip_zero _ _
    rw [s1, s2]
    norm_num

lemma card_cube (n m : ℕ) :
    Fintype.card (CY n m) = OMA.S_sharp_quantum_bell_setting_bound.bellK (n + 3) (m + 2) := by
  classical
  let φ : Fin (n + 3) × Fin (m + 2) → (Fin (n + 3) → Fin (m + 2)) := fun q => pt q.1 q.2
  have hφ : Function.Injective φ := by
    rintro ⟨i, a⟩ ⟨i', a'⟩ h
    obtain ⟨h1, h2⟩ := pt_inj h
    exact Prod.ext h1 h2
  have h1 : Fintype.card {f : Fin (n + 3) → Fin (m + 2) // ∀ i, f ≠ pt i (f i)}
      = (m + 2) ^ (n + 3) - (n + 3) * (m + 2) := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun f : Fin (n + 3) → Fin (m + 2) => ∀ i, f ≠ pt i (f i))
        = (Finset.univ.image φ)ᶜ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_image,
        not_exists]
      constructor
      · rintro h ⟨i, a⟩ rfl
        exact h i (by simp only [φ]; rw [pt_self])
      · intro h i hi
        exact h (i, f i) hi.symm
    rw [this, Finset.card_compl, Finset.card_image_of_injective _ hφ]
    simp
  have h2 := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at h2
  rw [Fintype.card_sum, h1, Fintype.card_fin]
  unfold OMA.S_sharp_quantum_bell_setting_bound.bellK
  have h3 : (n + 3) * (m + 2) = (n + 3) * (m + 2 - 1) + (n + 3) := by
    rw [show m + 2 - 1 = m + 1 from rfl]; ring
  omega

end cube

/-! ### Two settings for Alice -/

section pair
variable {m : ℕ}

/-- Score functions for two settings. -/
def ph : Option (Fin (m + 1) × Fin (m + 1)) → Fin 2 → Fin (m + 2) → ℝ
  | none => hc Finset.univ 0
  | some q => fun x a => if x = 0 then (if a = q.1.succ then 1 else 0) else -(if a = q.2.succ then 1 else 0)

lemma T_some (q : Fin (m + 1) × Fin (m + 1)) (f : Fin 2 → Fin (m + 2)) :
    T (ph (some q)) f = (if f 0 = q.1.succ then 1 else 0) - (if f 1 = q.2.succ then 1 else 0) := by
  simp [T, ph, Fin.sum_univ_two, sub_eq_add_neg]

lemma max_some (q : Fin (m + 1) × Fin (m + 1)) (f : Fin 2 → Fin (m + 2)) :
    max (T (ph (some q)) f) 0 = (if f 0 = q.1.succ then 1 else 0) * (1 - (if f 1 = q.2.succ then 1 else 0)) := by
  rw [T_some]; split_ifs <;> simp

lemma max_none (f : Fin 2 → Fin (m + 2)) :
    max (T (ph none) f) 0 = if f 0 = 0 ∧ f 1 = 0 then 1 else 0 := by
  simp only [ph]
  rw [max_hc]
  simp [Fin.forall_fin_two]

/-- Bob's projectors for two settings. -/
noncomputable def pE : Option (Fin (m + 1) × Fin (m + 1)) → Matrix (Fin 2) (Fin 2) ℝ
  | none => E0
  | some q => if q.1 = 0 then (if q.2 = 0 then E2 else P0) else 0

lemma good_pair (m : ℕ) : Good 2 (m + 2) (Option (Fin (m + 1) × Fin (m + 1))) := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  have T2 : ∀ (k : Fin 2 → Fin (m + 2) → ℝ) (a b : Fin (m + 2)), T k ![a, b] = k 0 a + k 1 b := by
    intro k a b; simp [T, Fin.sum_univ_two]
  refine ⟨ph, fun x a => if x = 0 then 1 + m * (if a = 0 then 0 else 1) else -(if a = 0 then 0 else 1),
    Mq (n := 0), pE, ?_, ?_, ?_, Mq_s, Mq_i, Mq_1, ?_, ?_, ?_⟩
  · intro f
    rw [Fintype.sum_option, max_none]
    simp_rw [max_some]
    rw [Fintype.sum_prod_type]
    rw [← Finset.sum_mul_sum (f := fun i : Fin (m + 1) => if f 0 = i.succ then (1:ℝ) else 0)
      (g := fun j : Fin (m + 1) => 1 - (if f 1 = j.succ then (1:ℝ) else 0)), Finset.sum_sub_distrib]
    have e : ∀ c : Fin (m + 2), ∑ i : Fin (m + 1), (if c = i.succ then (1:ℝ) else 0) = if c = 0 then 0 else 1 := by
      intro c
      refine Fin.cases ?_ (fun j => ?_) c
      · simp [(Fin.succ_ne_zero _).symm]
      · simp [Fin.succ_ne_zero]
    rw [e, e]
    simp only [T, Fin.sum_univ_two]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases h0 : f 0 = 0 <;> by_cases h1 : f 1 = 0 <;> simp [h0, h1, add_comm]
  · rintro (_ | ⟨i, j⟩) k hk
    · exact H2_hc (n := 1) Finset.univ ⟨0, Finset.mem_univ _⟩ 0 k hk
    · have hk' : ∀ a b, (if a = i.succ then (1:ℝ) else 0) - (if b = j.succ then 1 else 0) = 0 →
          k 0 a + k 1 b = 0 := by
        intro a b h
        have := hk ![a, b] (by rw [T_some]; exact h)
        rwa [T2] at this
      have i0 : (0 : Fin (m + 2)) ≠ i.succ := (Fin.succ_ne_zero _).symm
      have j0 : (0 : Fin (m + 2)) ≠ j.succ := (Fin.succ_ne_zero _).symm
      have z1 := hk' i.succ j.succ (by simp)
      have z0 := hk' 0 0 (by simp [i0, j0])
      refine ⟨k 0 i.succ - k 0 0, fun f => ?_⟩
      rw [T_some]
      have e : T k f = k 0 (f 0) + k 1 (f 1) := by simp [T, Fin.sum_univ_two]
      rw [e]
      by_cases ha : f 0 = i.succ <;> by_cases hb : f 1 = j.succ
      · rw [ha, hb]; simp [z1]
      · have := hk' 0 (f 1) (by simp [i0, hb])
        rw [ha]; simp [hb]; linarith
      · have := hk' (f 0) 0 (by simp [ha, j0])
        rw [hb]; simp [ha]; linarith
      · have := hk' (f 0) (f 1) (by simp [ha, hb])
        rw [this]; simp [ha, hb]
  · intro l g' hl
    have key : ∀ i j, l (some (i, j)) = l none := by
      intro i j
      have i0 : (i.succ : Fin (m + 2)) ≠ 0 := Fin.succ_ne_zero _
      have j0 : (j.succ : Fin (m + 2)) ≠ 0 := Fin.succ_ne_zero _
      have F : ∀ a b : Fin (m + 2), g' 0 a + g' 1 b = l none * (if a = 0 ∧ b = 0 then 1 else 0)
          + ∑ i' : Fin (m + 1), ∑ j' : Fin (m + 1), l (some (i', j')) *
            ((if a = i'.succ then 1 else 0) * (1 - (if b = j'.succ then 1 else 0))) := by
        intro a b
        have := hl ![a, b]
        rw [T2, Fintype.sum_option, max_none] at this
        simp_rw [max_some] at this
        rw [Fintype.sum_prod_type] at this
        rw [← this]
        rfl
      have G0 : ∀ b : Fin (m + 2), ∑ i' : Fin (m + 1), ∑ j' : Fin (m + 1), l (some (i', j')) *
            ((if (0 : Fin (m + 2)) = i'.succ then (1:ℝ) else 0) * (1 - (if b = j'.succ then 1 else 0))) = 0 := by
        intro b
        refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j' _ => ?_
        simp [(Fin.succ_ne_zero i').symm]
      have G1 : ∀ b : Fin (m + 2), ∑ i' : Fin (m + 1), ∑ j' : Fin (m + 1), l (some (i', j')) *
            ((if i.succ = i'.succ then (1:ℝ) else 0) * (1 - (if b = j'.succ then 1 else 0)))
            = ∑ j' : Fin (m + 1), l (some (i, j')) * (1 - (if b = j'.succ then 1 else 0)) := by
        intro b
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'; simp [Ne.symm hi']
        · simp
      have a1 := F i.succ j.succ
      have a2 := F i.succ 0
      have a3 := F 0 j.succ
      have a4 := F 0 0
      rw [G1] at a1 a2
      rw [G0] at a3 a4
      simp only [i0, j0, false_and, and_false, if_false, mul_zero, zero_add, and_self, if_true,
        mul_one, add_zero] at a1 a2 a3 a4
      have b1 : ∑ j' : Fin (m + 1), l (some (i, j')) * (1 - (if j.succ = j'.succ then 1 else 0))
          = (∑ j' : Fin (m + 1), l (some (i, j'))) - l (some (i, j)) := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        simp
      have b2 : ∑ j' : Fin (m + 1), l (some (i, j')) * (1 - (if (0 : Fin (m + 2)) = j'.succ then 1 else 0))
          = ∑ j' : Fin (m + 1), l (some (i, j')) := by
        refine Finset.sum_congr rfl fun j' _ => ?_
        simp [(Fin.succ_ne_zero j').symm]
      rw [b1] at a1
      rw [b2] at a2
      linarith
    have key' : ∀ y, l y = l none := by
      rintro (_ | ⟨i, j⟩)
      · rfl
      · exact key i j
    intro y y'
    rw [key', key' y']
  · rintro (_ | q) a b
    · exact E0s a b
    · simp only [pE]; split_ifs
      · exact E2s a b
      · exact P0s a b
      · rfl
  · rintro (_ | q)
    · exact E0i
    · simp only [pE]; split_ifs
      · exact E2i
      · exact P0i
      · simp
  · have hg : pr (fun (x : Fin 2) (a : Fin (m + 2)) =>
        if x = 0 then 1 + (m:ℝ) * (if a = 0 then 0 else 1) else -(if a = 0 then 0 else 1))
        (fun x a => ip (Mq (n := 0) x a) 1) = m + 1 := by
      unfold pr
      simp_rw [row]
      rw [Fin.sum_univ_two]
      simp only [Px, ip_two, h01.symm, if_true, if_false]
      simp [P0, Q0]
      ring
    have hq : ∀ (q : Fin (m + 1) × Fin (m + 1)) (E : Matrix (Fin 2) (Fin 2) ℝ),
        pr (ph (some q)) (fun x a => ip (Mq (n := 0) x a) E)
          = (if q.1 = 0 then ip P0 E else 0) - (if q.2 = 0 then ip Q0 E else 0) := by
      intro q E
      unfold pr
      simp_rw [row]
      rw [Fin.sum_univ_two]
      have s1 : ∀ i : Fin (m + 1), ((1 : Fin (m + 2)) = i.succ) ↔ i = 0 := by
        intro i
        rw [show (1 : Fin (m + 2)) = Fin.succ 0 from rfl, Fin.succ_inj, eq_comm]
      have s0 : ∀ i : Fin (m + 1), ((0 : Fin (m + 2)) = i.succ) ↔ False := by
        intro i; simp [(Fin.succ_ne_zero i).symm]
      obtain ⟨i, j⟩ := q
      simp only [ph, Px, s1, s0, if_true, if_false]
      have h10 : ((1 : Fin 2) = 0) = False := by simp
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, sub_eq_add_neg]
    have hn : pr (ph (none : Option (Fin (m + 1) × Fin (m + 1)))) (fun x a => ip (Mq (n := 0) x a) E0) = 8/10 := by
      simp only [ph]
      refine (pr_hc (n := 0) _ _ (fun x _ _ => rfl) _).trans ?_
      simp only [hc, Finset.mem_univ, true_and, Pi.zero_apply, ne_eq, not_true_eq_false, if_false,
        if_true, h01.symm, not_false_eq_true, ip_two]
      simp [P0, Q0, E0]
      norm_num
    rw [hg, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_succ]
    have z : ∑ i : Fin m, ∑ j : Fin (m + 1), pr (ph (some (i.succ, j)))
        (fun x a => ip (Mq (n := 0) x a) (pE (some (i.succ, j)))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      simp only [pE, if_neg (Fin.succ_ne_zero i)]
      exact pr_ip_zero _ _
    rw [z, add_zero, Fin.sum_univ_succ]
    have w0 : pr (ph (some ((0 : Fin (m + 1)), (0 : Fin (m + 1)))))
        (fun x a => ip (Mq (n := 0) x a) (pE (some ((0 : Fin (m + 1)), (0 : Fin (m + 1)))))) = 6/10 := by
      rw [hq]
      simp only [pE, if_true, ip_two]
      simp [P0, Q0, E2]
      norm_num
    have w1 : ∀ j : Fin m, pr (ph (some ((0 : Fin (m + 1)), j.succ)))
        (fun x a => ip (Mq (n := 0) x a) (pE (some ((0 : Fin (m + 1)), j.succ)))) = 1 := by
      intro j
      rw [hq]
      simp only [pE, if_true, if_neg (Fin.succ_ne_zero j), ip_two]
      simp [P0]
      norm_num
    rw [w0, Finset.sum_congr rfl fun j _ => w1 j]
    simp only [pE]
    rw [hn]
    simp
    linarith

lemma card_pair (m : ℕ) : Fintype.card (Option (Fin (m + 1) × Fin (m + 1)))
    = OMA.S_sharp_quantum_bell_setting_bound.bellK 2 (m + 2) := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  unfold OMA.S_sharp_quantum_bell_setting_bound.bellK
  have : (m + 2) ^ 2 = ((m + 1) * (m + 1) + 1) + 2 * (m + 2 - 1) := by
    rw [show m + 2 - 1 = m + 1 from rfl]; ring
  omega

end pair

lemma finish {X A B : ℕ} (hX : 0 < X) (hA : 0 < A) (hB : 2 ≤ B) {Y : Type} [Fintype Y] [Nonempty Y]
    (hc : Fintype.card Y = OMA.S_sharp_quantum_bell_setting_bound.bellK X A) (H : Good X A Y) :
    ∃ p : Fin X → Fin (OMA.S_sharp_quantum_bell_setting_bound.bellK X A) → Fin A → Fin B → ℝ,
      OMA.S_sharp_quantum_bell_setting_bound.IsQuantumBehavior X A B p ∧
      ¬ OMA.S_sharp_quantum_bell_setting_bound.IsLocalOn X A B Finset.univ p ∧
      ∀ y₀, OMA.S_sharp_quantum_bell_setting_bound.IsLocalOn X A B (Finset.univ.erase y₀) p := by
  classical
  have e : Fin (OMA.S_sharp_quantum_bell_setting_bound.bellK X A) ≃ Y :=
    (Fintype.equivFinOfCardEq hc).symm
  exact main_of_good hA hB hX (e.symm (Classical.arbitrary Y)) (H.transport e)

end QBell

theorem OMA.solution : type_of% @OMA.S_sharp_quantum_bell_setting_bound.main := by
  intro X A B hX hA hB
  obtain ⟨m, rfl⟩ : ∃ m, A = m + 2 := ⟨A - 2, by omega⟩
  rcases Nat.lt_or_ge X 3 with h | h
  · obtain rfl : X = 2 := by omega
    exact QBell.finish (by omega) (by omega) hB (QBell.card_pair m) (QBell.good_pair m)
  · obtain ⟨n, rfl⟩ : ∃ n, X = n + 3 := ⟨X - 3, by omega⟩
    exact QBell.finish (by omega) (by omega) hB (QBell.card_cube n m) (QBell.good_cube n m)
