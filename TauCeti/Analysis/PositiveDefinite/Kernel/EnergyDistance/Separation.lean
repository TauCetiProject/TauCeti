/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.EnergyDistance.Basic

import TauCeti.Analysis.PositiveDefinite.Kernel.Gaussian
import TauCeti.Analysis.PositiveDefinite.Kernel.GaussianEnergy
import TauCeti.Analysis.PositiveDefinite.Kernel.NormRpow.Integral

/-!
# The energy distance separates measures

On a second-countable real inner product space `E`, which may be infinite-dimensional and need not
be complete, the energy distance `2 E‖X - Y‖ - E‖X - X'‖ - E‖Y - Y'‖` of two finite measures of
equal total mass with finite first moments vanishes only when the two measures are equal.
Equivalently, the distance-induced kernel `(‖x‖ + ‖y‖ - ‖x - y‖) / 2` has an injective mean
embedding on these measures.

The proof writes the distance as a mixture of Gaussians,

  `C * s = ∫_{u > 0} u⁻² (1 - exp (-(s u)²)) du` for `s ≥ 0`, where `C = Γ(1/2) > 0`,

so that the energy distance is a mixture, with positive weights `C⁻¹ u⁻²`, of the squared maximum
mean discrepancies of the Gaussian kernels `exp (-u² ‖x - y‖²)`. This is the case `α = 1` of
`TauCeti.integrableOn_and_integral_rpow_mul_gaussianEnergy`. If the energy distance vanishes, so
does the discrepancy of a Gaussian kernel, and a finite measure is determined by its integrals
against the translates of one Gaussian
(`MeasureTheory.Measure.ext_of_integral_exp_neg_mul_norm_sub_sq_eq`). This replaces the Fourier
representation of the distance used in the finite-dimensional case.

## Main results

* `TauCeti.energyDist_eq_zero_iff`: for finite measures of equal total mass, in particular
  probability measures, with finite first moments, the energy distance vanishes exactly when the
  measures are equal.
* `TauCeti.kernelMeanEmbedding_distanceKernel_inj`: such measures are equal when their mean
  embeddings for the distance-induced kernel agree.

## References

* G. J. Székely, M. L. Rizzo, *Energy statistics: a class of statistics based on distances*,
  J. Statist. Plann. Inference 143 (2013), 1249–1272.
* D. Sejdinovic, B. Sriperumbudur, A. Gretton, K. Fukumizu, *Equivalence of distance-based and
  RKHS-based statistics in hypothesis testing*, Ann. Statist. 41 (2013), 2263–2291.
* A finite-dimensional version with another proof, by Gaussian averages of one-dimensional
  projections, is in B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>), file
  `CKSD/Geometry/Kernels/EnergyDistance.lean`.
-/

public section

noncomputable section

open MeasureTheory Real Set

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {μ ν : Measure E}

/-- The squared maximum mean discrepancy of the Gaussian kernel `exp (-c ‖x - y‖²)`, as a
combination of integrals over the product measures `μ ⊗ μ`, `ν ⊗ ν` and `μ ⊗ ν`. -/
private theorem mmd_exp_neg_mul_sq_norm_sq [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ}
    (hc : 0 ≤ c) :
    (posSemidef_exp_neg_mul_sq_norm (V := E) hc).mmd μ ν ^ 2 =
      (∫ z, exp (-(c * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod μ) +
        (∫ z, exp (-(c * ‖z.1 - z.2‖ ^ 2)) ∂ν.prod ν) -
          2 * ∫ z, exp (-(c * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν := by
  rw [Matrix.PosSemidef.mmd_def, Matrix.PosSemidef.norm_kernelMeanEmbedding_sub_sq _
      (integrable_kolmogorovFeature_exp_neg_mul_sq_norm hc μ)
      (integrable_kolmogorovFeature_exp_neg_mul_sq_norm hc ν),
    integral_prod_symm _ (integrable_exp_neg_mul_sq_norm_sub _ hc),
    integral_prod_symm _ (integrable_exp_neg_mul_sq_norm_sub _ hc),
    integral_prod_symm _ (integrable_exp_neg_mul_sq_norm_sub _ hc)]
  ring

/-- **The energy distance separates measures.** On a second-countable real inner product space,
the energy distance of two finite measures of equal total mass with finite first moments, in
particular of two such probability measures, vanishes exactly when the measures are equal. -/
theorem energyDist_eq_zero_iff [IsFiniteMeasure μ] (h : μ univ = ν univ)
    (hμ : Integrable (fun x ↦ ‖x‖) μ) (hν : Integrable (fun x ↦ ‖x‖) ν) :
    energyDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ energyDist_self μ⟩
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  have hμ1 : Integrable (fun x ↦ ‖x‖ ^ (1 : ℝ)) μ := by simpa only [rpow_one] using hμ
  have hν1 : Integrable (fun x ↦ ‖x‖ ^ (1 : ℝ)) ν := by simpa only [rpow_one] using hν
  have h1 : (∫ z, ‖z.1 - z.2‖ ^ (1 : ℝ) ∂μ.prod μ) + ∫ z, ‖z.1 - z.2‖ ^ (1 : ℝ) ∂ν.prod ν =
      2 * ∫ z, ‖z.1 - z.2‖ ^ (1 : ℝ) ∂μ.prod ν := by
    rw [integral_prod _ (integrable_norm_sub_rpow_prod zero_le_one hμ1 hμ1),
      integral_prod _ (integrable_norm_sub_rpow_prod zero_le_one hν1 hν1),
      integral_prod _ (integrable_norm_sub_rpow_prod zero_le_one hμ1 hν1)]
    simp only [rpow_one]
    rw [energyDist_def] at h0
    linarith
  -- The energy distance is a mixture of squared discrepancies of Gaussian kernels, so one of
  -- these vanishes.
  obtain ⟨u, hu, hmmd⟩ := exists_pos_gaussianEnergy_eq_zero h one_pos one_lt_two hμ1 hν1
    (fun u _ ↦ mmd_exp_neg_mul_sq_norm_sq (sq_nonneg u)) h1
  rw [sq_eq_zero_iff, Matrix.PosSemidef.mmd_eq_zero_iff] at hmmd
  exact (kernelMeanEmbedding_exp_neg_mul_sq_norm_inj (pow_pos hu 2)).1 hmmd

/-- The mean embedding for the distance-induced kernel of a second-countable real inner product
space is injective on finite measures of equal total mass with finite first moments. -/
theorem kernelMeanEmbedding_distanceKernel_inj [IsFiniteMeasure μ] (h : μ univ = ν univ)
    (hμ : Integrable (fun x ↦ ‖x‖) μ) (hν : Integrable (fun x ↦ ‖x‖) ν) :
    (posSemidef_distanceKernel (E := E)).kernelMeanEmbedding μ =
      (posSemidef_distanceKernel (E := E)).kernelMeanEmbedding ν ↔ μ = ν := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  rw [← energyDist_eq_zero_iff_kernelMeanEmbedding_eq h hμ aestronglyMeasurable_id hν
    aestronglyMeasurable_id, energyDist_eq_zero_iff h hμ hν]

end TauCeti
