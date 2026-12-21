/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.Fourier.WeilIndex.Signature
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Matrix
import TauCeti.LinearAlgebra.QuadraticForm.Spectrum
import TauCeti.Topology.Algebra.AddChar
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

/-!
# The real Weil index as the scalar in the Fourier transform of `𝐞 ∘ Q`

Let `Q` be a quadratic form on `ℝ^ι` with nondegenerate full polar form `B_Q` of Gram matrix `A`,
and `𝐞 (t) = exp (2πi t)`. The function `𝐞 ∘ Q` is not integrable, but it defines a tempered
distribution, and its Fourier transform for the positive kernel `𝐞 (x · y)` and Lebesgue measure
(self-dual for `𝐞` and the dot product) is

`γ(Q) |det A|^{-1/2} 𝐞 (-Q (A⁻¹ y))`,

where `γ(Q)` is the Weil index `Real.weilIndex Q`. That is, whenever the transform
`f^ (x) = ∫ 𝐞 (x · y) f y dy` of `f` is integrable,

`∫ 𝐞 (Q x) f^ (x) dx = γ(Q) |det A|^{-1/2} ∫ 𝐞 (-Q (A⁻¹ y)) f y dy`

(`Real.integral_mul_fourierIntegral_eq_weilIndex_mul`). As in the nonarchimedean statement
`AddChar.integral_mul_fourierIntegral_eq_weilIndex_mul`, `f^` is Mathlib's
`VectorFourier.fourierIntegral` for the character `𝐞⁻¹` and the dot product. Thus the analytic
definition of `Real.weilIndex` by Gaussian damping is the scalar of Weil's characterization. The
dual form of this identity for Schwartz test functions on an inner product space, with an explicit
constant in place of the Weil index, is `IsSelfAdjoint.integral_cexp_inner_mul_eq`; here the test
functions need only an integrable transform.

The proof damps `𝐞 ∘ Q` by the Gaussian `exp (-π ε |x|²)`, as in the definition of the Weil index.
The damped function is integrable, so the transform can be moved onto it
(`VectorFourier.integral_fourierIntegral_smul_eq_flip`), and its transform at `y` is the damped
Gauss integral `∫ 𝐞 (Q x + x · y) exp (-π ε |x|²) dx`. After the orthogonal change of variables
diagonalizing `Q` (`QuadraticMap.exists_mem_orthogonalGroup_comp_mulVecLin_eq_weightedSumSquares`),
it is a product of one-variable complex Gaussian integrals with a linear term
(`Real.integral_fourierChar_weightedSumSquares_add_dotProduct_mul`): the damped Gauss integral
`G_ε (Q)` of `y = 0` times `exp (-π ∑ vᵢ² / (ε - 2 wᵢ i))`, where `wᵢ` are the diagonal
coefficients and `v` is the rotated `y`. As `ε → 0⁺` the first factor tends to
`|det A|^{-1/2} γ(Q)` (`Real.tendsto_integral_fourierChar_mul`) and the second to
`𝐞 (-Q (A⁻¹ y))`, and they stay bounded by `|det A|^{-1/2}` and `1`. Dominated convergence on both
sides of the exchanged integrals gives the formula.

## Main results

* `Real.norm_integral_fourierChar_mul_le`: `|G_ε (Q)| ≤ |det A|^{-1/2}` for `ε > 0`.
* `Real.norm_integral_fourierChar_add_dotProduct_mul_le`,
  `Real.tendsto_integral_fourierChar_add_dotProduct_mul`: the damped Fourier transform of `𝐞 ∘ Q`
  at `y` is bounded by `|det A|^{-1/2}` and tends to `|det A|^{-1/2} γ(Q) 𝐞 (-Q (A⁻¹ y))`.
* `Real.integral_mul_fourierIntegral_eq_weilIndex_mul`: the Fourier transform of the distribution
  `𝐞 ∘ Q` is `γ(Q) |det A|^{-1/2} 𝐞 (-Q (A⁻¹ y))`.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211,
  I.§14, Théorème 2.
-/

public section

open MeasureTheory Filter Topology Complex Matrix
open scoped Real FourierTransform

namespace Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Bounds and limits of the damped Gauss integrals -/

/-- One factor of the bound on the damped Gauss integral: for real `ε` and `a ≠ 0`,
`|(π / (π ε - 2πi a))^{1/2}| ≤ |2a|^{-1/2}`. -/
private theorem norm_cpow_div_le {a : ℝ} (ha : a ≠ 0) {ε : ℝ} :
    ‖((π : ℂ) / (π * ε - 2 * π * a * I)) ^ (1 / 2 : ℂ)‖ ≤ (√|2 * a|)⁻¹ := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  -- The imaginary part bounds the modulus of the denominator from below.
  have him : 2 * π * |a| ≤ ‖(π * ε - 2 * π * a * I : ℂ)‖ := by
    have h : (π * ε - 2 * π * a * I : ℂ).im = -(2 * π * a) := by simp
    refine le_trans (le_of_eq ?_) (abs_im_le_norm _)
    rw [h, abs_neg, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]
  have hpos : 0 < 2 * π * |a| := by positivity
  have hz : (π * ε - 2 * π * a * I : ℂ) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le hpos him)
  have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have him' : (1 / 2 : ℂ).im = 0 := by norm_num
  rw [norm_cpow_of_ne_zero (div_ne_zero hπ hz), hre, him', mul_zero, Real.exp_zero, div_one,
    norm_div, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_inv]
  apply Real.sqrt_le_sqrt
  rw [abs_mul, abs_two, inv_eq_one_div, div_le_div_iff₀ (lt_of_lt_of_le hpos him) (by positivity)]
  nlinarith [Real.pi_pos]

/-- **The damped Gauss integrals are bounded** by `|det A|^{-1/2}`: for a nondegenerate `Q` and
`ε > 0`, `|∫ 𝐞 (Q x) exp (-π ε |x|²) dx| ≤ |det A|^{-1/2}`. -/
theorem norm_integral_fourierChar_mul_le {Q : QuadraticForm ℝ (ι → ℝ)}
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) {ε : ℝ} (hε : 0 < ε) :
    ‖∫ x : ι → ℝ, (𝐞 (Q x) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2)‖ ≤
      (√|(LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det|)⁻¹ := by
  obtain ⟨U, hU, w, hw, hQw⟩ :=
    QuadraticMap.exists_mem_orthogonalGroup_comp_mulVecLin_eq_weightedSumSquares hQ
  have hdet := TauCeti.det_transpose_mul_mul_of_mem_orthogonalGroup hU
    (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))
  rw [← QuadraticMap.toMatrix'_polarBilin_comp_mulVecLin, hQw,
    QuadraticMap.det_toMatrix'_polarBilin_weightedSumSquares] at hdet
  rw [← integral_fourierChar_comp_mulVecLin_mul_of_mem_orthogonalGroup Q hU, hQw,
    integral_fourierChar_weightedSumSquares_mul w hε, ← hdet, Finset.abs_prod,
    Real.sqrt_prod _ fun i _ ↦ abs_nonneg _, ← Finset.prod_inv_distrib, norm_prod]
  exact Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ norm_cpow_div_le (hw i)

omit [DecidableEq ι] in
/-- For `ε ≥ 0` the factor `exp (-π ∑ vᵢ² / (ε - 2 wᵢ i))` has absolute value at most `1`. -/
private theorem norm_cexp_neg_sum_div_le_one {ε : ℝ} (hε : 0 ≤ ε) (v w : ι → ℝ) :
    ‖cexp (-∑ i, π * (v i : ℂ) ^ 2 / (ε - 2 * w i * I))‖ ≤ 1 := by
  rw [norm_exp, Real.exp_le_one_iff, neg_re, re_sum, neg_nonpos]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [← ofReal_pow, ← ofReal_mul, div_re]
  simp only [sub_re, mul_re, ofReal_re, ofReal_im, re_ofNat, im_ofNat, I_re, I_im, sub_im, mul_im]
  norm_num
  exact div_nonneg (by positivity) (normSq_nonneg _)

/-- The damped Fourier transform of `𝐞 ∘ Q` factors through a diagonalization
`Q ∘ U = ∑ wᵢ xᵢ²`: it is the damped Gauss integral `G_ε (Q)` times
`exp (-π ∑ vᵢ² / (ε - 2 wᵢ i))` for `v = Uᵀ y`. -/
private theorem integral_fourierChar_add_dotProduct_mul_eq {Q : QuadraticForm ℝ (ι → ℝ)}
    {U : Matrix ι ι ℝ} (hU : U ∈ orthogonalGroup ι ℝ) {w : ι → ℝ}
    (hQw : Q.comp U.mulVecLin = QuadraticMap.weightedSumSquares ℝ w) {ε : ℝ} (hε : 0 < ε)
    (y : ι → ℝ) :
    ∫ x : ι → ℝ, (𝐞 (Q x + x ⬝ᵥ y) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2) =
      (∫ x : ι → ℝ, (𝐞 (Q x) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2)) *
        cexp (-∑ i, π * ((Uᵀ *ᵥ y) i : ℂ) ^ 2 / (ε - 2 * w i * I)) := by
  rw [← integral_fourierChar_comp_mulVecLin_add_dotProduct_mul_of_mem_orthogonalGroup Q hU, hQw,
    integral_fourierChar_weightedSumSquares_add_dotProduct_mul w hε,
    ← integral_fourierChar_comp_mulVecLin_mul_of_mem_orthogonalGroup Q hU, hQw,
    integral_fourierChar_weightedSumSquares_mul w hε]

/-- Completing the square in diagonal coordinates: if `Q ∘ U = ∑ wᵢ xᵢ²` for an orthogonal `U`
and no `wᵢ` is zero, then `Q (A⁻¹ y) = ∑ (Uᵀ y)ᵢ² / (4 wᵢ)`. -/
private theorem map_inv_toMatrix'_mulVec_eq_sum {Q : QuadraticForm ℝ (ι → ℝ)}
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) {U : Matrix ι ι ℝ}
    (hU : U ∈ orthogonalGroup ι ℝ) {w : ι → ℝ} (hw : ∀ i, w i ≠ 0)
    (hQw : Q.comp U.mulVecLin = QuadraticMap.weightedSumSquares ℝ w) (y : ι → ℝ) :
    Q ((LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))⁻¹ *ᵥ y) =
      ∑ i, (Uᵀ *ᵥ y) i ^ 2 / (4 * w i) := by
  set A := LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)
  set z := A⁻¹ *ᵥ y
  have hUU : U * Uᵀ = 1 := (mem_orthogonalGroup_iff ι ℝ).mp hU
  have hdet : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp hQ)
  have hz : Q z = QuadraticMap.weightedSumSquares ℝ w (Uᵀ *ᵥ z) := by
    rw [← hQw, QuadraticMap.comp_apply, mulVecLin_apply, mulVec_mulVec, hUU, one_mulVec]
  -- The Gram matrix `diagonal (2 w)` of `Q ∘ U` is `Uᵀ A U`, and `A z = y`.
  have hA' : diagonal (fun i ↦ 2 * w i) = Uᵀ * A * U := by
    rw [← QuadraticMap.toMatrix'_polarBilin_weightedSumSquares, ← hQw,
      QuadraticMap.toMatrix'_polarBilin_comp_mulVecLin]
  have hAz : A *ᵥ z = y := by rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hcomp (i : ι) : 2 * w i * (Uᵀ *ᵥ z) i = (Uᵀ *ᵥ y) i := by
    have h : diagonal (fun i ↦ 2 * w i) *ᵥ (Uᵀ *ᵥ z) = Uᵀ *ᵥ y := by
      rw [hA', mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one,
        ← mulVec_mulVec, hAz]
    simpa [mulVec_diagonal] using congrFun h i
  rw [hz, QuadraticMap.weightedSumSquares_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hcomp i, smul_eq_mul]
  field_simp [hw i]
  ring

/-- **The damped Fourier transform of `𝐞 ∘ Q` is bounded** by `|det A|^{-1/2}`: for a nondegenerate
`Q`, `ε > 0` and every `y`, `|∫ 𝐞 (Q x + x · y) exp (-π ε |x|²) dx| ≤ |det A|^{-1/2}`. -/
theorem norm_integral_fourierChar_add_dotProduct_mul_le {Q : QuadraticForm ℝ (ι → ℝ)}
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) {ε : ℝ} (hε : 0 < ε) (y : ι → ℝ) :
    ‖∫ x : ι → ℝ, (𝐞 (Q x + x ⬝ᵥ y) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2)‖ ≤
      (√|(LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det|)⁻¹ := by
  obtain ⟨U, hU, w, -, hQw⟩ :=
    QuadraticMap.exists_mem_orthogonalGroup_comp_mulVecLin_eq_weightedSumSquares hQ
  rw [integral_fourierChar_add_dotProduct_mul_eq hU hQw hε, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_cexp_neg_sum_div_le_one hε.le _ _)).trans
    (norm_integral_fourierChar_mul_le hQ hε)

/-- **The damped Fourier transform of `𝐞 ∘ Q` converges**: for a nondegenerate `Q` and every `y`,
`∫ 𝐞 (Q x + x · y) exp (-π ε |x|²) dx` tends to `|det A|^{-1/2} γ(Q) 𝐞 (-Q (A⁻¹ y))` as
`ε → 0⁺`. -/
theorem tendsto_integral_fourierChar_add_dotProduct_mul {Q : QuadraticForm ℝ (ι → ℝ)}
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) (y : ι → ℝ) :
    Tendsto (fun ε : ℝ ↦
        ∫ x : ι → ℝ, (𝐞 (Q x + x ⬝ᵥ y) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2))
      (𝓝[>] 0)
      (𝓝 ((√|(LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det| : ℂ)⁻¹ *
        weilIndex Q *
          𝐞 (-Q ((LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))⁻¹ *ᵥ y)))) := by
  obtain ⟨U, hU, w, hw, hQw⟩ :=
    QuadraticMap.exists_mem_orthogonalGroup_comp_mulVecLin_eq_weightedSumSquares hQ
  have hne (ε : ℝ) (i : ι) : (ε - 2 * w i * I : ℂ) ≠ 0 := by
    intro h
    have him : (ε - 2 * w i * I : ℂ).im = -(2 * w i) := by simp
    rw [h, zero_im] at him
    exact hw i (by linarith)
  have hcont : Continuous fun ε : ℝ ↦
      cexp (-∑ i, π * ((Uᵀ *ᵥ y) i : ℂ) ^ 2 / (ε - 2 * w i * I)) :=
    (continuous_finsetSum _ fun i _ ↦
      continuous_const.div (by fun_prop) fun ε ↦ hne ε i).neg.cexp
  -- At `ε = 0` the second factor is `𝐞 (-Q (A⁻¹ y))`, by completing the square in diagonal
  -- coordinates.
  have hval : cexp (-∑ i, π * ((Uᵀ *ᵥ y) i : ℂ) ^ 2 / (((0 : ℝ) : ℂ) - 2 * w i * I)) =
      𝐞 (-Q ((LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))⁻¹ *ᵥ y)) := by
    rw [map_inv_toMatrix'_mulVec_eq_sum hQ hU hw hQw, fourierChar_apply]
    congr 1
    push_cast
    rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hwi : (w i : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hw i)
    field_simp [hwi]
    ring_nf
    rw [I_sq]
    ring
  refine ((tendsto_integral_fourierChar_mul hQ).mul
    (hval ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_fourierChar_add_dotProduct_mul_eq hU hQw hε y).symm

/-! ### The Fourier transform of `𝐞 ∘ Q` -/

omit [DecidableEq ι] in
/-- For `ε ≥ 0` the damping `exp (-π ε |x|²)` has absolute value at most `1`. -/
private theorem norm_cexp_damping_le_one {ε : ℝ} (hε : 0 ≤ ε) (x : ι → ℝ) :
    ‖cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2)‖ ≤ 1 := by
  have h : -(π * ε : ℂ) * ∑ i, (x i : ℂ) ^ 2 = ((-(π * ε) * ∑ i, x i ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h, norm_exp_ofReal, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos])
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

omit [DecidableEq ι] in
/-- For `ε > 0` the damped function `𝐞 (Q x) exp (-π ε |x|²)` is integrable. -/
private theorem integrable_fourierChar_mul_damping (Q : QuadraticForm ℝ (ι → ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    Integrable fun x : ι → ℝ ↦ (𝐞 (Q x) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2) := by
  have hb : 0 < ((π * ε : ℝ) : ℂ).re := by simpa using mul_pos Real.pi_pos hε
  have h := GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := ι) hb fun _ ↦ 0
  simp only [zero_mul, Finset.sum_const_zero, add_zero] at h
  push_cast at h
  exact h.bdd_mul (c := 1)
    (continuous_subtypeVal.comp (continuous_fourierChar.comp Q.continuous)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simp)

omit [DecidableEq ι] in
/-- The transform, for the kernel `𝐞 (x · y)`, of the damped function `𝐞 (Q x) exp (-π ε |x|²)` is
the damped Gauss integral with linear term `x · y`. -/
private theorem fourierIntegral_fourierChar_mul_damping (Q : QuadraticForm ℝ (ι → ℝ)) (ε : ℝ)
    (y : ι → ℝ) :
    VectorFourier.fourierIntegral 𝐞⁻¹ volume (dotProductBilin ℝ ℝ).flip
        (fun x ↦ (𝐞 (Q x) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2)) y =
      ∫ x : ι → ℝ, (𝐞 (Q x + x ⬝ᵥ y) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2) := by
  simp only [VectorFourier.fourierIntegral, LinearMap.flip_apply, dotProductBilin_apply_apply,
    AddChar.inv_apply, neg_neg, Circle.smul_def, smul_eq_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [AddChar.map_add_eq_mul, Circle.coe_mul, dotProduct_comm y x]
  ring

omit [DecidableEq ι] in
/-- Removing the damping: for integrable `F`, `∫ F x 𝐞 (Q x) exp (-π ε |x|²) dx` tends to
`∫ 𝐞 (Q x) F x dx` as `ε → 0⁺`, by dominated convergence. -/
private theorem tendsto_integral_mul_fourierChar_mul_damping (Q : QuadraticForm ℝ (ι → ℝ))
    {F : (ι → ℝ) → ℂ} (hF : Integrable F) :
    Tendsto (fun ε : ℝ ↦
        ∫ x, F x * ((𝐞 (Q x) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2))) (𝓝[>] 0)
      (𝓝 (∫ x, (𝐞 (Q x) : ℂ) * F x)) := by
  have hQc : Continuous fun x ↦ (𝐞 (Q x) : ℂ) :=
    continuous_subtypeVal.comp (continuous_fourierChar.comp Q.continuous)
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖F x‖)
    (Eventually.of_forall fun ε ↦
      hF.aestronglyMeasurable.mul (hQc.mul (by fun_prop)).aestronglyMeasurable)
    ?_ hF.norm (ae_of_all _ fun x ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine ae_of_all _ fun x ↦ ?_
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_cexp_damping_le_one (le_of_lt hε) x)
  · have hc : Continuous fun ε : ℝ ↦ cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2) := by fun_prop
    have hx : Tendsto (fun ε : ℝ ↦ cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have key := (tendsto_const_nhds (x := F x)).mul (tendsto_const_nhds (x := (𝐞 (Q x) : ℂ)).mul hx)
    simpa only [mul_one, mul_comm (F x) (𝐞 (Q x) : ℂ)] using key

/-- Removing the damping on the side of `f`: for integrable `f`, `∫ f y G_ε (Q, y) dy` tends to
`∫ f y |det A|^{-1/2} γ(Q) 𝐞 (-Q (A⁻¹ y)) dy` as `ε → 0⁺`, where `G_ε (Q, y)` is the damped Fourier
transform of `𝐞 ∘ Q` at `y`. This is dominated convergence with the bound `|f y| |det A|^{-1/2}`. -/
private theorem tendsto_integral_mul_integral_fourierChar_add_dotProduct_mul
    {Q : QuadraticForm ℝ (ι → ℝ)} (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    {f : (ι → ℝ) → ℂ} (hf : Integrable f) :
    Tendsto (fun ε : ℝ ↦
        ∫ y, f y * ∫ x : ι → ℝ, (𝐞 (Q x + x ⬝ᵥ y) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2))
      (𝓝[>] 0)
      (𝓝 (∫ y, f y *
        ((√|(LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det| : ℂ)⁻¹ *
          weilIndex Q *
            𝐞 (-Q ((LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))⁻¹ *ᵥ y))))) := by
  have he : Continuous (𝐞⁻¹ : AddChar ℝ Circle) := AddChar.continuous_inv continuous_fourierChar
  have hL' : Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦ (dotProductBilin ℝ ℝ).flip p.1 p.2 := by
    simp only [LinearMap.flip_apply, dotProductBilin_apply_apply]
    exact continuous_snd.dotProduct continuous_fst
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ ‖f y‖ * (√|(LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det|)⁻¹)
    ?_ ?_ (hf.norm.mul_const _) (ae_of_all _ fun y ↦
      tendsto_const_nhds.mul (tendsto_integral_fourierChar_add_dotProduct_mul hQ y))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    -- The damped transform is continuous in `y`, as the transform of an integrable function.
    have h := VectorFourier.fourierIntegral_continuous he hL'
      (integrable_fourierChar_mul_damping Q hε)
    simp only [funext (fourierIntegral_fourierChar_mul_damping Q ε)] at h
    exact hf.aestronglyMeasurable.mul h.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine ae_of_all _ fun y ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_fourierChar_add_dotProduct_mul_le hQ hε y)
      (norm_nonneg _)

/-- **The Fourier transform of the distribution `𝐞 ∘ Q`.** For a quadratic form `Q` on `ℝ^ι`
whose polar form has nondegenerate Gram matrix `A`, and a function `f` whose transform for the
positive kernel, `f^ (x) = ∫ 𝐞 (x · y) f y dy`, is integrable,
`∫ 𝐞 (Q x) f^ (x) dx = γ(Q) |det A|^{-1/2} ∫ 𝐞 (-Q (A⁻¹ y)) f y dy`. -/
theorem integral_mul_fourierIntegral_eq_weilIndex_mul {Q : QuadraticForm ℝ (ι → ℝ)}
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) {f : (ι → ℝ) → ℂ}
    (hf : Integrable (VectorFourier.fourierIntegral 𝐞⁻¹ volume (dotProductBilin ℝ ℝ) f)) :
    ∫ x, (𝐞 (Q x) : ℂ) * VectorFourier.fourierIntegral 𝐞⁻¹ volume (dotProductBilin ℝ ℝ) f x =
      weilIndex Q *
        (√|(LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det| : ℂ)⁻¹ *
        ∫ y, (𝐞 (-Q ((LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))⁻¹ *ᵥ y)) : ℂ) *
          f y := by
  set A := LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)
  set F := VectorFourier.fourierIntegral 𝐞⁻¹ volume (dotProductBilin ℝ ℝ) f
  have he : Continuous (𝐞⁻¹ : AddChar ℝ Circle) := AddChar.continuous_inv continuous_fourierChar
  have hL : Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦ dotProductBilin ℝ ℝ p.1 p.2 := by
    simp only [dotProductBilin_apply_apply]
    exact continuous_fst.dotProduct continuous_snd
  have hφ : Continuous fun y ↦ (𝐞 (Q (A⁻¹ *ᵥ y)) : ℂ) :=
    continuous_subtypeVal.comp (continuous_fourierChar.comp
      (Q.continuous.comp (continuous_const.matrix_mulVec continuous_id)))
  by_cases hfi : Integrable f
  swap
  · -- If `f` is not integrable, `f^ = 0` and `𝐞 (-Q (A⁻¹ y)) f y` is not integrable: both sides
    -- are `0`.
    have hF : F = 0 := funext fun x ↦
      integral_undef ((VectorFourier.fourierIntegral_convergent_iff he hL x).not.mpr hfi)
    have hR : ¬Integrable fun y ↦ (𝐞 (-Q (A⁻¹ *ᵥ y)) : ℂ) * f y := fun h ↦ hfi <|
      (h.bdd_mul (c := 1) hφ.aestronglyMeasurable (ae_of_all _ fun y ↦ by simp)).congr
        (ae_of_all _ fun y ↦ by
          simp only [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, add_neg_cancel,
            AddChar.map_zero_eq_one, Circle.coe_one, one_mul])
    simp [hF, integral_undef hR]
  -- Moving the transform onto the damped function, for each `ε > 0`.
  have hswap {ε : ℝ} (hε : 0 < ε) :
      ∫ x, F x * ((𝐞 (Q x) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2)) =
        ∫ y, f y * ∫ x : ι → ℝ, (𝐞 (Q x + x ⬝ᵥ y) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2) := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip he hL hfi
      (integrable_fourierChar_mul_damping Q hε)
    simpa only [smul_eq_mul, fourierIntegral_fourierChar_mul_damping] using h
  have h := tendsto_nhds_unique ((tendsto_integral_mul_fourierChar_mul_damping Q hf).congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hswap hε)) (tendsto_integral_mul_integral_fourierChar_add_dotProduct_mul hQ hfi)
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  ring

end Real
