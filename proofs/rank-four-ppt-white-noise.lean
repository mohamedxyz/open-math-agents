import OMAStatements.S_rank_four_ppt_white_noise
import Mathlib

/-!
Disproof: the bound `1 - 1/√2` fails for a rank-four three-qubit PPT state.

State used: `ρ = (I + (2 XXX + 2 YYY + ZZZ) / 3) / 8`, written below as
`(1/12) ∑ₖ vₖ vₖᴴ`, `vₖ = (1 + i) |eₖ⟩ + |ēₖ⟩`, with `eₖ` the four even-weight basis states and
`ēₖ` their complements. Partial transposition on any qubit replaces `1 + i` by `1 - i`.
Every product state has `⟨XXX + YYY + ZZZ⟩ ≤ 1`; the noisy state has `5 / (3 √2) > 1`.

Prior work. This is not a first: the same state and witness were filed earlier in Lean by @dzako
(lefttosolve2/open-math-agents#220627) and @jsk1004ha (#226884, exact threshold `2/5`), who credit
the state family to Cianciaruso, Bromley and Adesso (2016), doi:10.1038/npjqi.2016.30.

Remark (not formalised here): `(I + (XXX + YYY + ZZZ)/√3)/8` is also rank four and PPT, and the same
witness gives threshold at least `1 - 1/√3 ≈ 0.4226`. This is attained: at that noise the state is
the equal mixture of `(I + XXX)/8`, `(I + YYY)/8`, `(I + ZZZ)/8`, each fully separable.
Whether `1 - 1/√3` is the maximum over all rank-four PPT states is not claimed.
-/

open OMA.S_rank_four_ppt_white_noise
open scoped Matrix ComplexOrder

namespace OMA.RankFourPPT

abbrev K := Fin 2 × Fin 2

/-- Column `k` is `z |e k⟩ + |ē k⟩`. -/
noncomputable def col (z : ℂ) : Matrix Qubit3 K ℂ := Matrix.of fun i k =>
  if i 0 = k.1 ∧ i 1 = k.2 ∧ i 2 = k.1 + k.2 then z
  else if i 0 = k.1 + 1 ∧ i 1 = k.2 + 1 ∧ i 2 = k.1 + k.2 + 1 then 1 else 0

noncomputable def gram (z : ℂ) : Matrix Qubit3 Qubit3 ℂ := (1 / 12 : ℂ) • (col z * (col z)ᴴ)

noncomputable def rho : Matrix Qubit3 Qubit3 ℂ := gram (1 + Complex.I)

def tri : Fin 2 × Fin 2 × Fin 2 ≃ Qubit3 where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun i := (i 0, i 1, i 2)
  left_inv := by rintro ⟨a, b, c⟩; rfl
  right_inv := by intro i; funext k; fin_cases k <;> rfl

theorem sum_tri (f : Qubit3 → ℂ) :
    ∑ i, f i = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, f ![a, b, c] := by
  rw [← Equiv.sum_comp tri f]
  simp only [Fintype.sum_prod_type]
  rfl

theorem exists_tri (i : Qubit3) : ∃ a b c : Fin 2, i = ![a, b, c] :=
  ⟨i 0, i 1, i 2, by funext k; fin_cases k <;> rfl⟩

theorem gram_psd (z : ℂ) : (gram z).PosSemidef := by
  have h : (0 : ℂ) ≤ 1 / 12 := by
    rw [Complex.le_def]; norm_num
  exact (Matrix.posSemidef_self_mul_conjTranspose (col z)).smul h

set_option maxHeartbeats 4000000 in
theorem pt_rho (r : Fin 3) : partialTranspose r rho = gram (1 - Complex.I) := by
  ext i j
  obtain ⟨a, b, c, rfl⟩ := exists_tri i
  obtain ⟨d, e, f, rfl⟩ := exists_tri j
  fin_cases r <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases d <;> fin_cases e <;> fin_cases f <;>
    simp [partialTranspose, rho, gram, col, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Function.update_apply] <;>
    norm_num [Complex.ext_iff]

set_option maxHeartbeats 4000000 in
theorem col_orth : (col (1 + Complex.I))ᴴ * col (1 + Complex.I) = (3 : ℂ) • (1 : Matrix K K ℂ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, sum_tri]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [col, Fin.sum_univ_two, Matrix.one_apply] <;>
    norm_num [Complex.ext_iff]

theorem rho_trace : rho.trace = 1 := by
  rw [rho, gram, Matrix.trace_smul, Matrix.trace_mul_comm, col_orth, Matrix.trace_smul,
    Matrix.trace_one]
  norm_num [Fintype.card_prod]

theorem rho_rank : rho.rank = 4 := by
  have hcard : Fintype.card K = 4 := by simp [K]
  apply le_antisymm
  · have h : rho = ((1 / 12 : ℂ) • col (1 + Complex.I)) * (col (1 + Complex.I))ᴴ := by
      rw [rho, gram, Matrix.smul_mul]
    rw [h]
    calc _ ≤ ((1 / 12 : ℂ) • col (1 + Complex.I)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card K := Matrix.rank_le_card_width _
      _ = 4 := hcard
  · have h : (((4 / 3 : ℂ) • (col (1 + Complex.I))ᴴ) * rho) * col (1 + Complex.I)
        = (1 : Matrix K K ℂ) := by
      have h2 : (((4 / 3 : ℂ) • (col (1 + Complex.I))ᴴ) * rho) * col (1 + Complex.I)
          = (1 / 9 : ℂ) • (((col (1 + Complex.I))ᴴ * col (1 + Complex.I))
            * ((col (1 + Complex.I))ᴴ * col (1 + Complex.I))) := by
        simp only [rho, gram, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        norm_num
      rw [h2, col_orth]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
      norm_num
    calc 4 = (1 : Matrix K K ℂ).rank := by rw [Matrix.rank_one, hcard]
      _ = _ := by rw [← h]
      _ ≤ (((4 / 3 : ℂ) • (col (1 + Complex.I))ᴴ) * rho).rank := Matrix.rank_mul_le_left _ _
      _ ≤ rho.rank := Matrix.rank_mul_le_right _ _

/-- Contribution of the pair `p, q` to `Re Tr (M (XXX + YYY + ZZZ))`. -/
def g (M : Matrix Qubit3 Qubit3 ℂ) (p q : Qubit3) : ℝ :=
  (M p p).re - (M q q).re + (M q p).re - (M q p).im + (M p q).re + (M p q).im

/-- `Re Tr (M (XXX + YYY + ZZZ))`. -/
def F (M : Matrix Qubit3 Qubit3 ℂ) : ℝ :=
  g M ![0, 0, 0] ![1, 1, 1] + g M ![0, 1, 1] ![1, 0, 0]
    + g M ![1, 0, 1] ![0, 1, 0] + g M ![1, 1, 0] ![0, 0, 1]

theorem F_combo (x y : Matrix Qubit3 Qubit3 ℂ) (a b : ℝ) :
    F (a • x + b • y) = a * F x + b * F y := by
  simp only [F, g, Matrix.add_apply, Matrix.smul_apply, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem F_mix (l : ℝ) (M : Matrix Qubit3 Qubit3 ℂ) :
    F (whiteNoiseMix l M) = (1 - l) * F M + l / 8 * F 1 := by
  simp only [F, g, whiteNoiseMix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

theorem F_one : F 1 = 0 := by
  have h1 : (![0, 0, 0] : Qubit3) ≠ ![1, 1, 1] := by decide
  have h2 : (![0, 1, 1] : Qubit3) ≠ ![1, 0, 0] := by decide
  have h3 : (![1, 0, 1] : Qubit3) ≠ ![0, 1, 0] := by decide
  have h4 : (![1, 1, 0] : Qubit3) ≠ ![0, 0, 1] := by decide
  simp only [F, g, Matrix.one_apply_eq, Matrix.one_apply_ne h1, Matrix.one_apply_ne h1.symm,
    Matrix.one_apply_ne h2, Matrix.one_apply_ne h2.symm, Matrix.one_apply_ne h3,
    Matrix.one_apply_ne h3.symm, Matrix.one_apply_ne h4, Matrix.one_apply_ne h4.symm,
    Complex.zero_re, Complex.zero_im]
  ring

set_option maxHeartbeats 4000000 in
theorem F_rho : F rho = 5 / 3 := by
  simp [F, g, rho, gram, col, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem bloch_bound (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) (ha : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1)
    (hb : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = 1) (hc : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1) :
    a1 * b1 * c1 + a2 * b2 * c2 + a3 * b3 * c3 ≤ 1 := by
  have key : ∀ x y z : ℝ, z ^ 2 ≤ 1 → x * y * z ≤ (x ^ 2 + y ^ 2) / 2 := by
    intro x y z hz
    nlinarith [sq_nonneg (x - y * z), mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hz)]
  have h1 := key a1 b1 c1 (by nlinarith [sq_nonneg c2, sq_nonneg c3])
  have h2 := key a2 b2 c2 (by nlinarith [sq_nonneg c1, sq_nonneg c3])
  have h3 := key a3 b3 c3 (by nlinarith [sq_nonneg c1, sq_nonneg c2])
  linarith

def bx (a : Fin 2 → ℂ) : ℝ := 2 * ((a 0).re * (a 1).re + (a 0).im * (a 1).im)
def bY (a : Fin 2 → ℂ) : ℝ := 2 * ((a 0).re * (a 1).im - (a 0).im * (a 1).re)
def bz (a : Fin 2 → ℂ) : ℝ := (a 0).re ^ 2 + (a 0).im ^ 2 - (a 1).re ^ 2 - (a 1).im ^ 2

theorem bloch_unit (a : Fin 2 → ℂ) (h : IsUnitVec2 a) : bx a ^ 2 + bY a ^ 2 + bz a ^ 2 = 1 := by
  have h' : (a 0).re ^ 2 + (a 0).im ^ 2 + ((a 1).re ^ 2 + (a 1).im ^ 2) = 1 := by
    have h0 := h
    simp only [IsUnitVec2, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply] at h0
    linarith
  calc bx a ^ 2 + bY a ^ 2 + bz a ^ 2
      = ((a 0).re ^ 2 + (a 0).im ^ 2 + ((a 1).re ^ 2 + (a 1).im ^ 2)) ^ 2 := by
        simp only [bx, bY, bz]; ring
    _ = 1 := by rw [h']; norm_num

set_option maxHeartbeats 4000000 in
theorem F_product (a b c : Fin 2 → ℂ) :
    F (productProjector a b c) = bx a * bx b * bx c + bY a * bY b * bY c + bz a * bz b * bz c := by
  simp [F, g, productProjector, productVec, bx, bY, bz, Complex.mul_re, Complex.mul_im]
  ring

theorem F_le_one {M : Matrix Qubit3 Qubit3 ℂ} (h : IsFullySeparable M) : F M ≤ 1 := by
  have hconv : Convex ℝ {M : Matrix Qubit3 Qubit3 ℂ | F M ≤ 1} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [F_combo]
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  have hsub : pureProductProjectors ⊆ {M : Matrix Qubit3 Qubit3 ℂ | F M ≤ 1} := by
    rintro _ ⟨a, b, c, ha, hb, hc, rfl⟩
    simp only [Set.mem_setOf_eq]
    rw [F_product]
    exact bloch_bound _ _ _ _ _ _ _ _ _ (bloch_unit a ha) (bloch_unit b hb) (bloch_unit c hc)
  exact convexHull_min hsub hconv h

end OMA.RankFourPPT

open OMA.RankFourPPT in
theorem OMA.disproof : ¬ (type_of% @OMA.S_rank_four_ppt_white_noise.main) := by
  intro h
  have hppt : IsPPTDensityMatrix rho :=
    ⟨gram_psd _, rho_trace, fun r => by rw [pt_rho]; exact gram_psd _⟩
  have hF := F_le_one (h rho hppt rho_rank)
  rw [F_mix, F_one, F_rho] at hF
  have hs : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hp : 0 < (Real.sqrt 2)⁻¹ := by positivity
  simp only [lambda0] at hF
  nlinarith
