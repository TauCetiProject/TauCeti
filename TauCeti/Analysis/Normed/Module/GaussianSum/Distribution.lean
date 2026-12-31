/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Covariance
public import TauCeti.Probability.RandomSums.CoefficientLaw.Gaussian
import TauCeti.Analysis.Normed.Module.GaussianSum.WeakTwo
import TauCeti.Probability.IdentDistrib.Dual
import TauCeti.Probability.RandomSums.Norm.Orthogonal
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Scalar projections and the laws of Gaussian sums

For independent standard coefficients over a real or complex field, a finite sum has
real Gaussian projections. Their variances determine its law even if the target is
incomplete or nonseparable. Comparing the quadratic forms on the dual is equivalent
to comparing probabilities of all symmetric convex Borel sets in the opposite order.
Centered closed balls give the comparison of the strict norm tails, which passes to seminormed
targets through the separation quotient.

We use the real covariance comparison `TauCeti.gaussianSum_measure_ge_of_weakTwo_le`
and the scalar law `MeasureTheory.Measure.IsStandardGaussianLaw.map_dual_sum_smul`.
The real representation uses two copies of the family, the second rotated by the
imaginary unit. Over the reals the second copy vanishes. The identity
`StrongDual.sum_sq_apply_sum_elim_smul` computes the projected variance, and
`MeasureTheory.AEStronglyMeasurable.identDistrib_of_dual` identifies the vector laws.
The converse implications hold for every centered law with finite nonzero second moment:
`MeasureTheory.sum_norm_sq_dual_le_of_forall_measure_preimage_le` recovers the comparison of
the quadratic forms, and `MeasureTheory.sum_norm_sq_dual_eq_of_identDistrib` their equality.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 14–16.
* T. W. Anderson, *The integral of a symmetric unimodal function over a symmetric convex set
  and some probability inequalities*, Proc. Amer. Math. Soc. **6** (1955), 170–176.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal Real

namespace MeasureTheory.Measure.IsStandardGaussianLaw

variable {𝕜 ι κ E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [Fintype ι] [Fintype κ] {g : Measure 𝕜}

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]

section Real

variable [NormedSpace ℝ E]

/-- A standard Gaussian sum has the law of the real Gaussian sum of the scaled vectors
and their imaginary rotations. The scale is one over the reals and `1 / √2` over the
complex numbers. -/
theorem identDistrib_sum_smul_gaussianSumCLM [MeasurableSpace E] [BorelSpace E]
    (hg : IsStandardGaussianLaw g) (x : ι → E) :
    let w := (√(1 + ‖(RCLike.I : 𝕜)‖))⁻¹
    IdentDistrib (fun z : ι → 𝕜 ↦ ∑ i, z i • x i)
      (gaussianSumCLM (Sum.elim (fun i ↦ w • x i)
        (fun i ↦ w • ((RCLike.I : 𝕜) • x i))))
      (Measure.pi fun _ ↦ g) (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) := by
  have := hg.isProbabilityMeasure
  intro w
  let y := Sum.elim (fun i ↦ w • x i) (fun i ↦ w • ((RCLike.I : 𝕜) • x i))
  refine (aestronglyMeasurable_id.sum_smul_pi x).identDistrib_of_dual
    (gaussianSumCLM y).continuous.aestronglyMeasurable fun f ↦ ?_
  refine ⟨f.measurable.comp_aemeasurable (aestronglyMeasurable_id.sum_smul_pi x).aemeasurable,
    (f.continuous.comp (gaussianSumCLM y).continuous).measurable.aemeasurable, ?_⟩
  rw [Function.comp_def, hg.map_dual_sum_smul, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have he : (f ∘ gaussianSumCLM y) ∘ WithLp.toLp 2 =
      fun z : ι ⊕ ι → ℝ ↦ (fun i ↦ f (y i)) ⬝ᵥ z := by
    ext z
    simp [dotProduct, _root_.map_sum, mul_comm]
  rw [he, Probability.map_dotProduct_pi_gaussianReal _ (fun _ ↦ 0) (fun _ ↦ 1)]
  simp only [dotProduct, mul_zero, Finset.sum_const_zero, one_mul]
  congr 1
  ext
  push_cast
  simp only [Real.norm_eq_abs, y, StrongDual.sum_sq_apply_sum_elim_smul (𝕜 := 𝕜),
    w, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖(RCLike.I : 𝕜)‖), div_eq_inv_mul]

/-- **Gaussian covariance comparison.** Increasing the scalar covariance cannot
increase the mass of a symmetric convex Borel set. Real convexity and symmetry under
negation suffice even over the complex field. -/
theorem measure_preimage_sum_smul_le_of_forall_dual (hg : IsStandardGaussianLaw g)
    (x : ι → E) (y : κ → E)
    (h : ∀ f : StrongDual 𝕜 E, ∑ i, ‖f (x i)‖ ^ 2 ≤ ∑ j, ‖f (y j)‖ ^ 2)
    {C : Set E} (hC : MeasurableSet[borel E] C) (hc : Convex ℝ C)
    (hs : ∀ v ∈ C, -v ∈ C) :
    (Measure.pi fun _ : κ ↦ g) ((fun z ↦ ∑ j, z j • y j) ⁻¹' C) ≤
      (Measure.pi fun _ : ι ↦ g) ((fun z ↦ ∑ i, z i • x i) ⁻¹' C) := by
  borelize E
  rw [(hg.identDistrib_sum_smul_gaussianSumCLM y).measure_mem_eq hC,
    (hg.identDistrib_sum_smul_gaussianSumCLM x).measure_mem_eq hC]
  refine gaussianSum_measure_ge_of_weakTwo_le _ _ ?_
    (hC.preimage (gaussianSumCLM _).continuous.measurable) hc hs
  intro f
  rw [f.sum_sq_apply_sum_elim_smul, f.sum_sq_apply_sum_elim_smul]
  exact mul_le_mul_of_nonneg_left (h f.extendRCLike) (sq_nonneg _)

/-- Covariance domination is equivalent to reverse mass domination on symmetric
convex Borel sets. -/
theorem forall_measure_preimage_sum_smul_le_iff (hg : IsStandardGaussianLaw g)
    (x : ι → E) (y : κ → E) :
    (∀ C : Set E, MeasurableSet[borel E] C → Convex ℝ C → (∀ v ∈ C, -v ∈ C) →
      (Measure.pi fun _ : κ ↦ g) ((fun z ↦ ∑ j, z j • y j) ⁻¹' C) ≤
        (Measure.pi fun _ : ι ↦ g) ((fun z ↦ ∑ i, z i • x i) ⁻¹' C)) ↔
      ∀ f : StrongDual 𝕜 E, ∑ i, ‖f (x i)‖ ^ 2 ≤ ∑ j, ‖f (y j)‖ ^ 2 := by
  have := hg.isProbabilityMeasure
  exact ⟨sum_norm_sq_dual_le_of_forall_measure_preimage_le hg.integral_id
    (by simp [hg.integral_norm_sq]) x y,
    fun h _ ↦ hg.measure_preimage_sum_smul_le_of_forall_dual x y h⟩

end Real

/-- Covariance domination orders every strict norm tail of two finite standard Gaussian sums,
including the tail at zero. The target is any seminormed space. -/
theorem measure_lt_norm_sum_smul_le_of_forall_dual {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] (hg : IsStandardGaussianLaw g) (x : ι → F) (y : κ → F)
    (h : ∀ f : StrongDual 𝕜 F, ∑ i, ‖f (x i)‖ ^ 2 ≤ ∑ j, ‖f (y j)‖ ^ 2) (t : ℝ) :
    (Measure.pi fun _ : ι ↦ g) {z | t < ‖∑ i, z i • x i‖} ≤
      (Measure.pi fun _ : κ ↦ g) {z | t < ‖∑ j, z j • y j‖} := by
  have := hg.isProbabilityMeasure
  -- Pass to the separation quotient, a normed space, without changing any norm.
  let q := SeparationQuotient.mkCLM 𝕜 F
  let : NormedSpace ℝ (SeparationQuotient F) := NormedSpace.restrictScalars ℝ 𝕜 _
  borelize (SeparationQuotient F)
  have hn (v : F) : ‖v‖ = ‖q v‖ := (SeparationQuotient.norm_mk v).symm
  refine (aestronglyMeasurable_id.sum_smul_pi x).norm.aemeasurable
    |>.measure_lt_le_of_measure_le_le ?_
  simpa only [Set.preimage, Metric.mem_closedBall, dist_zero_right, hn, _root_.map_sum,
    map_smul] using
    hg.measure_preimage_sum_smul_le_of_forall_dual (fun i ↦ q (x i)) (fun j ↦ q (y j))
      (fun f ↦ h (f ∘L q)) Metric.isClosed_closedBall.measurableSet
      (convex_closedBall (0 : SeparationQuotient F) t)
      (fun v hv ↦ by simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using hv)

/-- Two finite standard Gaussian sums have the same distribution exactly when their
scalar covariance forms agree. The numbers of summands may differ. -/
theorem identDistrib_sum_smul_iff [MeasurableSpace E] [BorelSpace E]
    (hg : IsStandardGaussianLaw g) (x : ι → E) (y : κ → E) :
    IdentDistrib (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) (fun z : κ → 𝕜 ↦ ∑ j, z j • y j)
      (Measure.pi fun _ ↦ g) (Measure.pi fun _ ↦ g) ↔
      ∀ f : StrongDual 𝕜 E, ∑ i, ‖f (x i)‖ ^ 2 = ∑ j, ‖f (y j)‖ ^ 2 := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have := hg.isProbabilityMeasure
  refine ⟨sum_norm_sq_dual_eq_of_identDistrib hg.integral_id (by simp [hg.integral_norm_sq]),
    fun h ↦ ?_⟩
  refine (aestronglyMeasurable_id.sum_smul_pi x).identDistrib_of_dual
    (aestronglyMeasurable_id.sum_smul_pi y) fun f ↦ ?_
  refine ⟨f.measurable.comp_aemeasurable (aestronglyMeasurable_id.sum_smul_pi x).aemeasurable,
    f.measurable.comp_aemeasurable (aestronglyMeasurable_id.sum_smul_pi y).aemeasurable, ?_⟩
  rw [Function.comp_def, Function.comp_def, hg.map_dual_sum_smul, hg.map_dual_sum_smul]
  congr 2
  ext
  simpa using h f.extendRCLike

end MeasureTheory.Measure.IsStandardGaussianLaw
