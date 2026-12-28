/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.PositiveDefinite.Kernel.MaximumMeanDiscrepancy
public import TauCeti.Analysis.PositiveDefinite.Kernel.Stein.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.Gradient.PositivePart
import TauCeti.Analysis.Calculus.Gradient.Prod
import TauCeti.Analysis.Calculus.LineDeriv.Divergence
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Kernel Stein discrepancies

Let `P` be a finite measure on a finite-dimensional inner product space with a density `p`, and let
`b` be its score, a vector field with `∇p = p b`. The *kernel Stein discrepancy* of a measure `μ` is
the double integral of the Stein kernel (`TauCeti.steinKernel`),

`KSD² (μ) = ∫∫ k_b(x, y) dμ(x) dμ(y)` (`TauCeti.ksdSq`).

It involves `P` only through the score, which does not change when `p` is multiplied by a constant,
so that the normalising constant of `P` is not needed.

Let `k` be positive semidefinite and `C²`, with a bounded diagonal. Then `∫ k_b(x, y) dP(x) = 0` for
every `y` (`Matrix.PosSemidef.integral_steinKernel_eq_zero`). This is the *Stein identity*: the
function `p k_b(·, y)` is the divergence of an integrable vector field. If moreover the mixed
divergence of `k` is bounded on the diagonal, and `b` is integrable for `P` and for
the finite measure `μ`, then `KSD² (μ)` is the square of the maximum mean discrepancy of `μ` and `P`
for the Stein kernel (`Matrix.PosSemidef.ksdSq_eq_mmd_sq`).

Mathlib's integral of a function that is not integrable is `0`. The three theorems with the value
`0` (`TauCeti.integral_mul_steinKernel_eq_zero`, `Matrix.PosSemidef.integral_steinKernel_eq_zero`
and `Matrix.PosSemidef.ksdSq_withDensity_eq_zero`) do not assert that `k_b(·, y)` is integrable. It
is integrable for `P` under the further hypotheses above, by
`Matrix.PosSemidef.integrable_steinKernel`. The genuine Stein identity, integrability and the value
`0`, is `Matrix.PosSemidef.integrable_and_integral_steinKernel_eq_zero`.

## References

* Q. Liu, J. Lee and M. Jordan, *A kernelized Stein discrepancy for goodness-of-fit tests*,
  ICML 2016.
* K. Chwialkowski, H. Strathmann and A. Gretton, *A kernel test of goodness of fit*, ICML 2016.
* J. Gorham and L. Mackey, *Measuring sample quality with kernels*, ICML 2017.
-/

public section

noncomputable section

open Function MeasureTheory
open scoped Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- The squared kernel Stein discrepancy of the measure `μ` for the kernel `k` and the score `b`. -/
def ksdSq (k : E → E → ℝ) (b : E → E) (μ : Measure E) : ℝ :=
  ∫ y, ∫ x, steinKernel k b x y ∂μ ∂μ

/-- The defining formula of `ksdSq`. -/
theorem ksdSq_def (k : E → E → ℝ) (b : E → E) (μ : Measure E) :
    ksdSq k b μ = ∫ y, ∫ x, steinKernel k b x y ∂μ ∂μ := (rfl)

/-- For the constant kernel `1` the squared discrepancy is the squared norm of the mean score, for
an integrable score. -/
theorem ksdSq_one {b : E → E} {μ : Measure E} (hb : Integrable b μ) :
    ksdSq (fun _ _ ↦ 1) b μ = ‖∫ x, b x ∂μ‖ ^ 2 := by
  have h (y : E) : ∫ x, ⟪b x, b y⟫ ∂μ = ⟪∫ x, b x ∂μ, b y⟫ := by
    simp only [real_inner_comm (b y)]
    exact integral_inner hb (b y)
  simp only [ksdSq_def, steinKernel_const, mul_one, h]
  rw [integral_inner hb, real_inner_self_eq_norm_sq]

end TauCeti

namespace Matrix.PosSemidef

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : E → E → ℝ} {b : E → E} {C D : ℝ}

section SteinIdentity

variable {μ : Measure E} [μ.IsAddHaarMeasure] {p : E → ℝ}

/-- **The Stein identity.** Let `p` be a density for a Haar measure with the score `b`, that is
`∇p = p b`, and let `k` be a kernel for which `k x y` and `∇ (k x) y` are differentiable in `x`.
Then `p x * steinKernel k b x y` is the divergence in `x` of the field
`p x • (k x y • b y + ∇ (k x) y)`, so its integral is `0` if this field is integrable. The
integrability of `p x * steinKernel k b x y` is not asserted; if it fails, then `0` is only the
value that Mathlib gives to the integral. -/
theorem _root_.TauCeti.integral_mul_steinKernel_eq_zero {y : E}
    (hp : ∀ x, HasGradientAt p (p x • b x) x) (hk : Differentiable ℝ fun x ↦ k x y)
    (hk' : Differentiable ℝ fun x ↦ ∇ (k x) y)
    (hi : Integrable (fun x ↦ p x • (k x y • b y + ∇ (k x) y)) μ) :
    ∫ x, p x * TauCeti.steinKernel k b x y ∂μ = 0 := by
  have hpd (x : E) : DifferentiableAt ℝ p x := (hp x).hasFDerivAt.differentiableAt
  have hkb : Differentiable ℝ fun x ↦ k x y • b y := hk.smul_const _
  rw [← integral_trace_fderiv_eq_zero_of_integrable
    (F := fun x ↦ p x • (k x y • b y + ∇ (k x) y)) (fun x ↦ (hpd x).smul ((hkb x).add (hk' x))) hi]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only
  rw [trace_fderiv_smul (hpd x) ((hkb x).fun_add (hk' x)), fderiv_fun_add (hkb x) (hk' x),
    ContinuousLinearMap.toLinearMap_add, map_add, trace_fderiv_smul_const (hk x),
    (hp x).fderiv_apply, steinKernel_def, kernelMixedDivergence_def, inner_add_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, ← inner_gradient_left,
    real_inner_comm (b x) (∇ (k x) y)]
  ring

/-- **The Stein identity for a positive semidefinite kernel.** Let `P` have the integrable
density `p` for a Haar measure, and let `b` be a score of `p`, that is `∇p = p b`. Let `k` be
positive semidefinite and `C²`, with a bounded diagonal. Then the Stein kernel `k_b(·, y)` has the
integral `0` for `P`, for every `y`. If `p` takes negative values, `P` has the positive part of `p`
as density. The integrability of `k_b(·, y)` is not asserted; if it fails, then `0` is only the
value that Mathlib gives to the integral. The identity with integrability is
`Matrix.PosSemidef.integrable_and_integral_steinKernel_eq_zero`. -/
theorem integral_steinKernel_eq_zero (hk : Matrix.PosSemidef k) (hkc : ContDiff ℝ 2 (uncurry k))
    (hC : ∀ x, k x x ≤ C) (hp : ∀ x, HasGradientAt p (p x • b x) x) (hpi : Integrable p μ) (y : E) :
    ∫ x, TauCeti.steinKernel k b x y ∂μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) = 0 := by
  have hpm : Measurable fun x ↦ ENNReal.ofReal (p x) :=
    (continuous_iff_continuousAt.2 fun x ↦
      (hp x).hasFDerivAt.continuousAt).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hpm (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  have hG : ContDiff ℝ 1 fun x ↦ ∇ (k x) y := hkc.gradient_slice_right_left le_rfl y
  have hky : ContDiff ℝ 2 fun x ↦ k x y := hkc.comp (contDiff_id.prodMk contDiff_const)
  refine integral_mul_steinKernel_eq_zero (p := fun x ↦ max (p x) 0)
    (fun x ↦ hasGradientAt_max_zero (hp x)) (hky.differentiable two_ne_zero)
    (hG.differentiable one_ne_zero) ?_
  refine hpi.pos_part.smul_bdd (C * ‖b y‖ + √(C * kernelMixedDivergence k y y))
    ((hky.continuous.smul continuous_const).add hG.continuous).aestronglyMeasurable
    (.of_forall fun x ↦ (norm_add_le _ _).trans (add_le_add ?_ ?_))
  · rw [norm_smul]
    gcongr
    exact hk.norm_le_of_norm_apply_self_le
      (fun x ↦ (Real.norm_of_nonneg hk.diag_nonneg).trans_le (hC x)) x y
  · refine Real.le_sqrt_of_sq_le ((hk.norm_gradient_sq_le hkc x y).trans ?_)
    gcongr
    · exact hk.kernelMixedDivergence_self_nonneg hkc y
    · exact hC x

end SteinIdentity

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [NormedAddCommGroup E] [BorelSpace E] in
/-- If a kernel is the sum over `i` of the Gram kernels of maps `ξ i` into a Hilbert space that are
almost everywhere strongly measurable, then so is its canonical feature map: it is the map
`x ↦ (ξ i x)ᵢ` up to an isometry. -/
private theorem aestronglyMeasurable_kolmogorovFeature_of_sum_inner {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι]
    (hk : Matrix.PosSemidef k) {ξ : ι → E → H} (hξ : ∀ x y, ∑ i, ⟪ξ i x, ξ i y⟫ = k x y)
    {μ : Measure E} (hm : ∀ i, AEStronglyMeasurable (ξ i) μ) :
    AEStronglyMeasurable hk.kolmogorovFeature μ := by
  classical
  let φ (x : E) : PiLp 2 fun _ : ι ↦ H := WithLp.toLp 2 fun i ↦ ξ i x
  have hφ (x y : E) : ⟪φ x, φ y⟫ = k x y := by rw [PiLp.inner_apply, ← hξ]
  rw [← (hk.kolmogorovIsometry φ hφ).isometry.isEmbedding.aestronglyMeasurable_comp_iff]
  simp only [kolmogorovIsometry_apply]
  have h (x : E) : φ x = ∑ i, WithLp.toLp 2 (Pi.single i (ξ i x)) := by
    ext j
    simp [φ, Pi.single_apply]
  simp only [h]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    ((PiLp.continuous_toLp 2 _).comp (continuous_single i)).comp_aestronglyMeasurable (hm i)

/-- Let `k` be positive semidefinite and `C²`. Then the feature map of the Stein kernel is almost
everywhere strongly measurable for every measure for which the vector field `b` is. -/
theorem aestronglyMeasurable_kolmogorovFeature_steinKernel (hk : Matrix.PosSemidef k)
    (hkc : ContDiff ℝ 2 (uncurry k)) {μ : Measure E} (hb : AEStronglyMeasurable b μ) :
    AEStronglyMeasurable (hk.steinKernel hkc b).kolmogorovFeature μ := by
  set e := stdOrthonormalBasis ℝ E
  refine (hk.steinKernel hkc b).aestronglyMeasurable_kolmogorovFeature_of_sum_inner
    (fun x y ↦ (steinKernel_eq_sum_inner hk hkc e b x y).symm) fun i ↦ ?_
  exact ((hb.inner (𝕜 := ℝ) aestronglyMeasurable_const).smul
    (hk.continuous_kolmogorovFeature hkc.continuous).aestronglyMeasurable).add
      (hk.continuous_lineDeriv_kolmogorovFeature hkc (e i)).aestronglyMeasurable

/-- Let `k` be positive semidefinite and `C²`, and let `k` and its mixed divergence be bounded on
the diagonal. Then the feature map of the Stein kernel is integrable for every finite measure for
which the vector field `b` is integrable. -/
theorem integrable_kolmogorovFeature_steinKernel (hk : Matrix.PosSemidef k)
    (hkc : ContDiff ℝ 2 (uncurry k)) (hC : ∀ x, k x x ≤ C)
    (hD : ∀ x, kernelMixedDivergence k x x ≤ D) {μ : Measure E}
    [IsFiniteMeasure μ] (hb : Integrable b μ) :
    Integrable (hk.steinKernel hkc b).kolmogorovFeature μ := by
  have hC0 : 0 ≤ C := hk.diag_nonneg.trans (hC 0)
  have hD0 : 0 ≤ D := (hk.kernelMixedDivergence_self_nonneg hkc 0).trans (hD 0)
  refine ((hb.norm.mul_const √(2 * C)).add (integrable_const √(2 * D))).mono'
    (hk.aestronglyMeasurable_kolmogorovFeature_steinKernel hkc hb.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  refine ((hk.steinKernel hkc b).norm_kolmogorovFeature x).trans_le ?_
  simp only [Pi.add_apply]
  refine Real.sqrt_le_iff.2 ⟨by positivity, (hk.steinKernel_self_le hkc b x).trans ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (hC x) (sq_nonneg ‖b x‖)
  have h₂ : 0 ≤ ‖b x‖ * √(2 * C) * √(2 * D) := by positivity
  nlinarith [hD x, Real.sq_sqrt (mul_nonneg zero_le_two hC0),
    Real.sq_sqrt (mul_nonneg zero_le_two hD0)]

/-- Let `k` be positive semidefinite and `C²`, and let `k` and its mixed divergence be bounded on
the diagonal. Then, for every `y`, the Stein kernel `k_b(·, y)` is integrable for every finite
measure for which the vector field `b` is integrable. -/
theorem integrable_steinKernel (hk : Matrix.PosSemidef k) (hkc : ContDiff ℝ 2 (uncurry k))
    (hC : ∀ x, k x x ≤ C) (hD : ∀ x, kernelMixedDivergence k x x ≤ D)
    {μ : Measure E} [IsFiniteMeasure μ] (hb : Integrable b μ) (y : E) :
    Integrable (fun x ↦ TauCeti.steinKernel k b x y) μ := by
  simpa only [inner_kolmogorovFeature] using
    (hk.integrable_kolmogorovFeature_steinKernel hkc hC hD hb).inner_const (𝕜 := ℝ)
      ((hk.steinKernel hkc b).kolmogorovFeature y)

/-- **The Stein identity with integrability.** Let `P` have the integrable density `p` for a Haar
measure, and let `b` be a score of `p` that is integrable for `P`. Let `k` be positive
semidefinite and `C²`, and let `k` and its mixed divergence be bounded on the diagonal. Then, for
every `y`, the Stein kernel `k_b(·, y)` is integrable for `P` and has the integral `0`. -/
theorem integrable_and_integral_steinKernel_eq_zero (hk : Matrix.PosSemidef k)
    (hkc : ContDiff ℝ 2 (uncurry k)) (hC : ∀ x, k x x ≤ C)
    (hD : ∀ x, kernelMixedDivergence k x x ≤ D) {ν : Measure E}
    [ν.IsAddHaarMeasure] {p : E → ℝ} (hp : ∀ x, HasGradientAt p (p x • b x) x)
    (hpi : Integrable p ν) (hbp : Integrable b (ν.withDensity fun x ↦ ENNReal.ofReal (p x)))
    (y : E) :
    Integrable (fun x ↦ TauCeti.steinKernel k b x y) (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ∧
      ∫ x, TauCeti.steinKernel k b x y ∂ν.withDensity (fun x ↦ ENNReal.ofReal (p x)) = 0 :=
  have : IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) :=
    isFiniteMeasure_withDensity_ofReal hpi.2
  ⟨hk.integrable_steinKernel hkc hC hD hbp y, hk.integral_steinKernel_eq_zero hkc hC hp hpi y⟩

omit [BorelSpace E] in
/-- Let `k` be positive semidefinite and `C²`. If the feature map of the Stein kernel is integrable
for `μ`, then the squared kernel Stein discrepancy of `μ` is the squared norm of the mean embedding
of `μ` for the Stein kernel. -/
theorem ksdSq_eq_norm_sq (hk : Matrix.PosSemidef k) (hkc : ContDiff ℝ 2 (uncurry k))
    {μ : Measure E} (hμ : Integrable (hk.steinKernel hkc b).kolmogorovFeature μ) :
    ksdSq k b μ = ‖(hk.steinKernel hkc b).kernelMeanEmbedding μ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_kernelMeanEmbedding _ hμ hμ, ksdSq_def]

omit [BorelSpace E] in
/-- Let `k` be positive semidefinite and `C²`. If the feature map of the Stein kernel is integrable
for `μ`, then the squared kernel Stein discrepancy of `μ` is nonnegative. -/
theorem ksdSq_nonneg (hk : Matrix.PosSemidef k) (hkc : ContDiff ℝ 2 (uncurry k))
    {μ : Measure E} (hμ : Integrable (hk.steinKernel hkc b).kolmogorovFeature μ) :
    0 ≤ ksdSq k b μ := by
  rw [hk.ksdSq_eq_norm_sq hkc hμ]
  exact sq_nonneg _

/-- The kernel Stein discrepancy of the target `P` itself is `0`, for a positive semidefinite `C²`
kernel with a bounded diagonal and an integrable density `p` with the score `b`. The integrability
of the Stein kernel for `P` is not asserted here; it follows from the hypotheses of
`Matrix.PosSemidef.integrable_steinKernel`. -/
theorem ksdSq_withDensity_eq_zero (hk : Matrix.PosSemidef k) (hkc : ContDiff ℝ 2 (uncurry k))
    (hC : ∀ x, k x x ≤ C) {ν : Measure E} [ν.IsAddHaarMeasure] {p : E → ℝ}
    (hp : ∀ x, HasGradientAt p (p x • b x) x) (hpi : Integrable p ν) :
    ksdSq k b (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) = 0 := by
  simp only [ksdSq_def, hk.integral_steinKernel_eq_zero hkc hC hp hpi, integral_zero]

/-- **The kernel Stein discrepancy is a maximum mean discrepancy.** Let `P` have the integrable
density `p` for a Haar measure `ν`, and let `b` be a score of `p`. Let `k` be positive
semidefinite and `C²`, and let `k` and its mixed divergence be bounded on the diagonal. For a finite
measure `μ`, and if `b` is integrable for `μ` and `P`, the squared kernel Stein discrepancy of `μ`
is the squared maximum mean discrepancy of `μ` and `P` for the Stein kernel. -/
theorem ksdSq_eq_mmd_sq (hk : Matrix.PosSemidef k) (hkc : ContDiff ℝ 2 (uncurry k))
    (hC : ∀ x, k x x ≤ C) (hD : ∀ x, kernelMixedDivergence k x x ≤ D)
    {ν : Measure E} [ν.IsAddHaarMeasure] {p : E → ℝ}
    (hp : ∀ x, HasGradientAt p (p x • b x) x) (hpi : Integrable p ν)
    (hbp : Integrable b (ν.withDensity fun x ↦ ENNReal.ofReal (p x))) {μ : Measure E}
    [IsFiniteMeasure μ] (hbμ : Integrable b μ) :
    ksdSq k b μ =
      (hk.steinKernel hkc b).mmd μ (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ^ 2 := by
  have : IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) :=
    isFiniteMeasure_withDensity_ofReal hpi.2
  have hμ := hk.integrable_kolmogorovFeature_steinKernel hkc hC hD hbμ
  have hP := hk.integrable_kolmogorovFeature_steinKernel hkc hC hD hbp
  have h0 : (hk.steinKernel hkc b).kernelMeanEmbedding
      (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← hk.ksdSq_eq_norm_sq hkc hP,
      hk.ksdSq_withDensity_eq_zero hkc hC hp hpi]
  rw [mmd_def, h0, sub_zero, hk.ksdSq_eq_norm_sq hkc hμ]

end Matrix.PosSemidef
