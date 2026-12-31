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
import TauCeti.MeasureTheory.Function.LpSeminorm.TailComparison

/-!
# Scalar projections and the laws of Gaussian sums

For independent standard coefficients over a real or complex field, a finite sum has
real Gaussian projections. Their variances determine its law even if the target is
incomplete or nonseparable. Comparing the quadratic forms on the dual is equivalent
to comparing probabilities of all symmetric convex Borel sets in the opposite order.
Centered closed balls give the comparison of the strict norm tails.

We use the real covariance comparison `TauCeti.gaussianSum_measure_ge_of_weakTwo_le`
and the scalar law `MeasureTheory.Measure.IsStandardGaussianLaw.map_sum_mul_pi`.
The real representation uses two copies of the family, the second rotated by the
imaginary unit. Over the reals the second copy vanishes. The identity
`StrongDual.sum_sq_apply_sum_elim_smul` computes the projected variance, and
`MeasureTheory.AEStronglyMeasurable.identDistrib_of_dual` identifies the vector laws.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 14–16.
* T. W. Anderson, *The integral of a symmetric unimodal function over a symmetric convex set
  and some probability inequalities*, Proc. Amer. Math. Soc. **6** (1955), 170–176.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal NNReal Real

namespace MeasureTheory.Measure.IsStandardGaussianLaw

variable {𝕜 ι κ E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  [Fintype ι] [Fintype κ] {g : Measure 𝕜}

/-- Each real projection of a standard Gaussian sum is centered Gaussian. Its variance is
the sum of `‖f.extendRCLike (x i)‖ ^ 2` over the vectors `x i`, divided by `1 + ‖I‖`, which
is two over the complex field and one over the reals. The target may be any topological vector
space. -/
theorem map_dual_sum_smul [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E]
    [ContinuousConstSMul 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (hg : IsStandardGaussianLaw g) (x : ι → E) (f : StrongDual ℝ E) :
    (Measure.pi fun _ : ι ↦ g).map (fun z ↦ f (∑ i, z i • x i)) =
      gaussianReal 0 ((∑ i, ‖(f.extendRCLike : StrongDual 𝕜 E) (x i)‖₊ ^ 2) /
        (1 + ‖(RCLike.I : 𝕜)‖₊)) := by
  let a (i : ι) := (f.extendRCLike : StrongDual 𝕜 E) (x i)
  have he : (fun z : ι → 𝕜 ↦ f (∑ i, z i • x i)) =
      RCLike.re ∘ fun z ↦ ∑ i, a i * z i := by
    funext z
    rw [← f.re_extendRCLike_apply (𝕜 := 𝕜)]
    simp only [Function.comp_apply, _root_.map_sum, map_smul, smul_eq_mul, a, mul_comm]
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), hg.map_sum_mul_pi,
    Measure.map_map (by fun_prop) (by fun_prop), Function.comp_def,
    isStandardGaussianLaw_iff.mp hg]
  congr 2
  ext
  simp [EuclideanSpace.norm_sq_eq, a]

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]

section Real

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- The real Gaussian sum representing a standard sum over either field. -/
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
  refine ⟨fun h f ↦ ?_, fun h _ ↦ hg.measure_preimage_sum_smul_le_of_forall_dual x y h⟩
  have := hg.isProbabilityMeasure
  borelize E
  have hl : g.lawNorm 2 (f ∘ x) ≤ g.lawNorm 2 (f ∘ y) := by
    rw [lawNorm_def, lawNorm_def]
    refine le_trans (eLpNorm_le_rpow_inv_mul_of_measure_lt_le
      ((aestronglyMeasurable_id (μ := g)).sum_smul_pi (f ∘ x))
      ((aestronglyMeasurable_id (μ := g)).sum_smul_pi (f ∘ y))
      (C := 1) ?_ 2) (by simp)
    intro t _
    rw [one_mul]
    refine measure_lt_norm_le_of_measure_norm_le_le
      ((aestronglyMeasurable_id (μ := g)).sum_smul_pi (f ∘ x)).norm.aemeasurable ?_
    simpa [Set.preimage, Metric.mem_closedBall, _root_.map_sum] using
      h (f ⁻¹' Metric.closedBall 0 t)
        (Metric.isClosed_closedBall.preimage f.continuous).measurableSet
        ((convex_closedBall (0 : 𝕜) t).linear_preimage (f.restrictScalars ℝ).toLinearMap)
        (fun v hv ↦ by simpa [Metric.mem_closedBall] using hv)
  rw [lawNorm_two_eq_ofReal_sqrt hg.integral_id hg.integral_norm_sq,
    lawNorm_two_eq_ofReal_sqrt hg.integral_id hg.integral_norm_sq,
    ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _),
    Real.sqrt_le_sqrt_iff (by positivity)] at hl
  exact hl

end Real

/-- Covariance domination orders every strict norm tail of two finite standard Gaussian sums,
including the tail at zero. -/
theorem measure_lt_norm_sum_smul_le_of_forall_dual (hg : IsStandardGaussianLaw g)
    (x : ι → E) (y : κ → E)
    (h : ∀ f : StrongDual 𝕜 E, ∑ i, ‖f (x i)‖ ^ 2 ≤ ∑ j, ‖f (y j)‖ ^ 2) (t : ℝ) :
    (Measure.pi fun _ : ι ↦ g) {z | t < ‖∑ i, z i • x i‖} ≤
      (Measure.pi fun _ : κ ↦ g) {z | t < ‖∑ j, z j • y j‖} := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  have := hg.isProbabilityMeasure
  borelize E
  refine measure_lt_norm_le_of_measure_norm_le_le
    (aestronglyMeasurable_id.sum_smul_pi x).norm.aemeasurable ?_
  simpa only [Set.preimage, Metric.mem_closedBall, dist_zero_right] using
    hg.measure_preimage_sum_smul_le_of_forall_dual x y h
      Metric.isClosed_closedBall.measurableSet (convex_closedBall (0 : E) t)
      (fun v hv ↦ by simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using hv)

/-- Two finite standard Gaussian sums have the same distribution exactly when their
scalar covariance forms agree. The numbers of summands may differ. -/
theorem identDistrib_sum_smul_iff [MeasurableSpace E] [BorelSpace E]
    (hg : IsStandardGaussianLaw g) (x : ι → E) (y : κ → E) :
    IdentDistrib (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) (fun z : κ → 𝕜 ↦ ∑ j, z j • y j)
      (Measure.pi fun _ ↦ g) (Measure.pi fun _ ↦ g) ↔
      ∀ f : StrongDual 𝕜 E, ∑ i, ‖f (x i)‖ ^ 2 = ∑ j, ‖f (y j)‖ ^ 2 := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  have := hg.isProbabilityMeasure
  constructor
  · intro h f
    have hm (C : Set E) (hC : MeasurableSet[borel E] C) := h.measure_mem_eq
      (s := C) (by rwa [BorelSpace.measurable_eq (X := E)])
    exact le_antisymm ((hg.forall_measure_preimage_sum_smul_le_iff x y).mp
      (fun C hC _ _ ↦ (hm C hC).ge) f) ((hg.forall_measure_preimage_sum_smul_le_iff y x).mp
        (fun C hC _ _ ↦ (hm C hC).le) f)
  · intro h
    refine (aestronglyMeasurable_id.sum_smul_pi x).identDistrib_of_dual
      (aestronglyMeasurable_id.sum_smul_pi y) fun f ↦ ?_
    refine ⟨f.measurable.comp_aemeasurable (aestronglyMeasurable_id.sum_smul_pi x).aemeasurable,
      f.measurable.comp_aemeasurable (aestronglyMeasurable_id.sum_smul_pi y).aemeasurable, ?_⟩
    rw [Function.comp_def, Function.comp_def, hg.map_dual_sum_smul, hg.map_dual_sum_smul]
    congr 2
    ext
    simpa using h f.extendRCLike

end MeasureTheory.Measure.IsStandardGaussianLaw
