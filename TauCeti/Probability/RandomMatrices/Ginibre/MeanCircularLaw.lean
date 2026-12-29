/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Distributions.CircularLaw
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
public import TauCeti.Probability.RandomMatrices.Ginibre.Kernel
import TauCeti.Analysis.Matrix.SpectralMeasure.Continuous
import TauCeti.MeasureTheory.Measure.TotalVariation.RNDeriv
import TauCeti.Probability.RandomMeasure.Intensity
import TauCeti.Probability.RandomMatrices.Ginibre.PointProcess

/-!
# The mean circular law for complex Ginibre matrices

The mean empirical eigenvalue measure `E L_A` of an `n × n` complex Ginibre matrix `A` has the
density `n⁻¹ K(z, z)` with respect to Lebesgue measure on `ℂ`, with `K` the complex Ginibre kernel
of size `n`: the diagonal of the kernel is the intensity of the eigenvalue point process. Rescaled
to `A / √n` the density is `K(√n z, √n z) = π⁻¹ e^{-n|z|²} ∑_{k<n} (n|z|²) ^ k / k!`, which tends
to `π⁻¹` for `|z| < 1` and to `0` for `|z| > 1`. By Scheffé's lemma the mean eigenvalue measures of
`A / √n` converge to the circular law in total variation.

For almost sure weak convergence of the eigenvalue measures themselves see
`TauCeti.Probability.ae_tendsto_eigenvalueMeasure_ginibreComplex`, which does not use the
eigenvalue density.

## Main results

* `TauCeti.Probability.bind_eigenvalueMeasure_smul_ginibreComplex` and
  `TauCeti.Probability.bind_eigenvalueMeasure_ginibreComplex`: the density of the mean eigenvalue
  measure of `c A` and of `A`.
* `TauCeti.Probability.tendsto_tvDist_bind_eigenvalueMeasure_ginibreComplex_circularLaw`: the mean
  circular law in total variation.

## References

* J. Ginibre, *Statistical ensembles of complex, quaternion, and real matrices*, J. Math. Phys. 6
  (1965), 440–449.
* C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, §3.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology

namespace TauCeti.Probability

variable {n : ℕ}

/-- **The mean eigenvalue measure of a rescaled complex Ginibre matrix**: for real `c ≠ 0` and an
`n × n` complex Ginibre matrix `A`, `n ≥ 1`, the mean of the empirical eigenvalue measure of `c A`
has density `n⁻¹ c⁻² K(c⁻¹ z, c⁻¹ z)` with respect to Lebesgue measure on `ℂ`, for the complex
Ginibre kernel `K` of size `n`. -/
theorem bind_eigenvalueMeasure_smul_ginibreComplex [NeZero n] {c : ℝ} (hc : c ≠ 0) :
    (ginibreComplex n n).bind (fun A ↦ (((c : ℂ) • A).eigenvalueMeasure : Measure ℂ)) =
      volume.withDensity fun z ↦
        ENNReal.ofReal ((n : ℝ)⁻¹ * (c ^ 2)⁻¹ * (ginibreKernel n (c⁻¹ * z) (c⁻¹ * z)).re) := by
  have h := (isDeterminantal_eigenvaluePointMeasure_smul_ginibreComplex n
    hc).intensity_eq_withDensity
  have hn : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hNm : Measurable fun A : Matrix (Fin n) (Fin n) ℂ ↦
      (((c : ℂ) • A).eigenvaluePointMeasure : Measure ℂ) :=
    PointMeasure.measurable_toMeasure.comp
      (isDeterminantal_eigenvaluePointMeasure_smul_ginibreComplex n hc).measurable
  -- The eigenvalue measure is `n⁻¹` times the eigenvalue point measure.
  have hL (A : Matrix (Fin n) (Fin n) ℂ) : (((c : ℂ) • A).eigenvalueMeasure : Measure ℂ) =
      (n : ℝ≥0∞)⁻¹ • (((c : ℂ) • A).eigenvaluePointMeasure : Measure ℂ) := by
    rw [toMeasure_eigenvaluePointMeasure_eq_smul, smul_smul, Fintype.card_fin,
      ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top n), one_smul]
  have hLm : Measurable fun A : Matrix (Fin n) (Fin n) ℂ ↦
      (((c : ℂ) • A).eigenvalueMeasure : Measure ℂ) :=
    measurable_subtypeVal.comp (measurable_eigenvalueMeasure.comp (measurable_const_smul (c : ℂ)))
  ext B hB
  rw [Measure.bind_apply hB hLm.aemeasurable]
  simp_rw [hL, smul_apply, smul_eq_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hn),
    ← Measure.intensity_apply hNm.aemeasurable hB, h, withDensity_apply _ hB,
    withDensity_apply _ hB, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hn)]
  refine lintegral_congr fun z ↦ ?_
  rw [RCLike.re_to_complex, Complex.re_ofReal_mul, mul_assoc,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ)⁻¹),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (NeZero.pos n)), ENNReal.ofReal_natCast]

/-- **The mean eigenvalue measure of a complex Ginibre matrix**: for an `n × n` complex Ginibre
matrix `A`, `n ≥ 1`, the mean of the empirical eigenvalue measure has density `n⁻¹ K(z, z)` with
respect to Lebesgue measure on `ℂ`, for the complex Ginibre kernel `K` of size `n`. -/
theorem bind_eigenvalueMeasure_ginibreComplex [NeZero n] :
    (ginibreComplex n n).bind (fun A ↦ (A.eigenvalueMeasure : Measure ℂ)) =
      volume.withDensity fun z ↦ ENNReal.ofReal ((n : ℝ)⁻¹ * (ginibreKernel n z z).re) := by
  simpa using bind_eigenvalueMeasure_smul_ginibreComplex (n := n) one_ne_zero

/-- The mean eigenvalue measure of `A / √(n + 1)`, for an `(n + 1) × (n + 1)` complex Ginibre matrix
`A`, has density `K(√(n + 1) z, √(n + 1) z)`, for the kernel `K` of size `n + 1`. -/
private theorem bind_eigenvalueMeasure_inv_sqrt_smul_ginibreComplex (n : ℕ) :
    (ginibreComplex (n + 1) (n + 1)).bind (fun A ↦
        ((Complex.ofReal ((√(n + 1))⁻¹) • A).eigenvalueMeasure : Measure ℂ)) =
      volume.withDensity fun z ↦ ENNReal.ofReal
        (ginibreKernel (n + 1) (√(n + 1 : ℕ) * z) (√(n + 1 : ℕ) * z)).re := by
  have hc : (√(n + 1 : ℝ))⁻¹ ≠ 0 := by positivity
  have h1 : ((n + 1 : ℕ) : ℝ)⁻¹ * ((√(n + 1 : ℝ))⁻¹ ^ 2)⁻¹ = 1 := by
    rw [inv_pow, inv_inv, Real.sq_sqrt (by positivity), Nat.cast_add_one,
      inv_mul_cancel₀ (by positivity)]
  rw [bind_eigenvalueMeasure_smul_ginibreComplex hc]
  simp_rw [h1, one_mul, inv_inv, Nat.cast_add_one]

/-- **The mean circular law for complex Ginibre matrices** (Ginibre 1965). The mean empirical
eigenvalue measures of `A / √(n + 1)`, for an `(n + 1) × (n + 1)` complex Ginibre matrix `A`,
converge in total variation to the circular law as `n → ∞`. -/
theorem tendsto_tvDist_bind_eigenvalueMeasure_ginibreComplex_circularLaw :
    Tendsto (fun n : ℕ ↦ tvDist ((ginibreComplex (n + 1) (n + 1)).bind fun A ↦
        ((Complex.ofReal ((√(n + 1))⁻¹) • A).eigenvalueMeasure : Measure ℂ)) circularLaw)
      atTop (𝓝 0) := by
  have (n : ℕ) : IsProbabilityMeasure ((ginibreComplex (n + 1) (n + 1)).bind fun A ↦
      ((Complex.ofReal ((√(n + 1))⁻¹) • A).eigenvalueMeasure : Measure ℂ)) :=
    isProbabilityMeasure_bind (measurable_subtypeVal.comp (measurable_eigenvalueMeasure.comp
      (measurable_const_smul _))).aemeasurable (.of_forall fun _ ↦ inferInstance)
  have hP := bind_eigenvalueMeasure_inv_sqrt_smul_ginibreComplex
  refine tendsto_tvDist_of_ae_tendsto_rnDeriv (μ := volume)
    (fun n ↦ hP n ▸ withDensity_absolutelyContinuous _ _)
    (circularLaw_eq_withDensity ▸ withDensity_absolutelyContinuous _ _) ?_
  -- The densities converge off the unit circle, which is a null set.
  have hrP : ∀ᵐ z : ℂ, ∀ n : ℕ, ((ginibreComplex (n + 1) (n + 1)).bind fun A ↦
      ((Complex.ofReal ((√(n + 1))⁻¹) • A).eigenvalueMeasure : Measure ℂ)).rnDeriv volume z =
        ENNReal.ofReal (ginibreKernel (n + 1) (√(n + 1 : ℕ) * z) (√(n + 1 : ℕ) * z)).re :=
    ae_all_iff.2 fun n ↦ by
      rw [hP n]
      refine Measure.rnDeriv_withDensity _ ?_
      simp only [ginibreKernel_self, Complex.ofReal_re]
      fun_prop
  have hrQ : circularLaw.rnDeriv volume =ᵐ[volume]
      (Metric.ball (0 : ℂ) 1).indicator fun _ ↦ ENNReal.ofReal Real.pi⁻¹ := by
    rw [circularLaw_eq_withDensity]
    exact Measure.rnDeriv_withDensity _ (measurable_const.indicator measurableSet_ball)
  have hcircle : ∀ᵐ z : ℂ, ‖z‖ ≠ 1 := by
    simpa using measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume (0 : ℂ) 1)
  filter_upwards [hrP, hrQ, hcircle] with z hzP hzQ hz
  have hind : (Metric.ball (0 : ℂ) 1).indicator (fun _ ↦ ENNReal.ofReal Real.pi⁻¹) z =
      ENNReal.ofReal ((Metric.ball (0 : ℂ) 1).indicator (fun _ ↦ Real.pi⁻¹) z) := by
    by_cases h : z ∈ Metric.ball (0 : ℂ) 1 <;> simp [h]
  simp_rw [hzP]
  rw [hzQ, hind]
  exact ENNReal.tendsto_ofReal
    ((tendsto_re_ginibreKernel_sqrt_mul_self hz).comp (tendsto_add_atTop_nat 1))

end TauCeti.Probability
