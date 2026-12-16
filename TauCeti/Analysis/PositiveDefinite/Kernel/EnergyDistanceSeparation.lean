/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.EnergyDistance

import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower
import TauCeti.Probability.Moments.LaplaceDeterminacy.InnerProduct

/-!
# The energy distance separates measures

On a second-countable real inner product space `E`, which may be infinite-dimensional and need not
be complete, the energy distance `2 E‖X - Y‖ - E‖X - X'‖ - E‖Y - Y'‖` of two finite measures of
equal total mass with finite first moments vanishes only when the two measures are equal.
Equivalently, the distance-induced kernel `(‖x‖ + ‖y‖ - ‖x - y‖) / 2` has an injective mean
embedding on these measures.

The proof writes the distance as a mixture of Gaussians,

  `C s = ∫_{u > 0} u⁻² (1 - exp (-(s u)²)) du`,  `s ≥ 0`,  `C > 0`,

so that the energy distance is a mixture, with positive weights `C⁻¹ u⁻²`, of the squared maximum
mean discrepancies of the Gaussian kernels `exp (-u² ‖x - y‖²)`. If it vanishes, so does the
discrepancy of a Gaussian kernel, and a finite measure is determined by its integrals against the
translates of one Gaussian (`MeasureTheory.Measure.ext_of_integral_exp_neg_mul_norm_sub_sq_eq`).
This replaces the Fourier representation of the distance used in the finite-dimensional case.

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

/-- The weight `u⁻² (1 - exp (-(s u)²))` in the Gaussian mixture representation of `s`. -/
private def gaussianMixtureWeight (s u : ℝ) : ℝ :=
  u ^ (-(1 + 1) : ℝ) * (1 - exp (-(s * u) ^ (2 : ℝ)))

/-- The constant `∫_{u > 0} u⁻² (1 - exp (-u²)) du` of the Gaussian mixture representation. -/
private def gaussianMixtureConst : ℝ := Gamma (1 - 1 / 2) / 1

private theorem gaussianMixtureConst_pos : 0 < gaussianMixtureConst :=
  div_pos (Gamma_pos_of_pos (by norm_num)) one_pos

private theorem gaussianMixtureWeight_nonneg (s : ℝ) {u : ℝ} (hu : 0 < u) :
    0 ≤ gaussianMixtureWeight s u := by
  refine mul_nonneg (rpow_nonneg hu.le _) (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 ?_)))
  rw [rpow_two]
  positivity

/-- For `s ≥ 0`, the weight `u⁻² (1 - exp (-(s u)²))` is integrable on `(0, ∞)` with integral
`C s`. -/
private theorem integrableOn_and_integral_gaussianMixtureWeight {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (gaussianMixtureWeight s) (Ioi 0) ∧
      ∫ u in Ioi 0, gaussianMixtureWeight s u = s * gaussianMixtureConst := by
  rcases hs.eq_or_lt with rfl | hs
  · have h : gaussianMixtureWeight 0 = 0 := by
      ext u
      simp [gaussianMixtureWeight]
    simp [h, Pi.zero_def]
  have h := integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow hs one_pos one_lt_two
  rw [rpow_one] at h
  exact ⟨Integrable.of_integral_ne_zero (h ▸ (mul_pos hs gaussianMixtureConst_pos).ne'), h⟩

/-- **Gaussian mixture representation of a mean.** For a nonnegative integrable function `g`, the
averages `∫ u⁻² (1 - exp (-(g u)²)) dρ` are integrable over `u > 0`, with integral `C ∫ g dρ`. -/
private theorem integrableOn_and_integral_integral_gaussianMixtureWeight {Z : Type*}
    [MeasurableSpace Z] {ρ : Measure Z} [SFinite ρ] {g : Z → ℝ} (hg : Integrable g ρ)
    (hg0 : ∀ z, 0 ≤ g z) :
    IntegrableOn (fun u ↦ ∫ z, gaussianMixtureWeight (g z) u ∂ρ) (Ioi 0) ∧
      ∫ u in Ioi 0, ∫ z, gaussianMixtureWeight (g z) u ∂ρ =
        (∫ z, g z ∂ρ) * gaussianMixtureConst := by
  have hmeas : AEStronglyMeasurable (fun p : Z × ℝ ↦ gaussianMixtureWeight (g p.1) p.2)
      (ρ.prod (volume.restrict (Ioi 0))) := by
    have : AEMeasurable (fun p : Z × ℝ ↦ g p.1) (ρ.prod (volume.restrict (Ioi 0))) :=
      hg.aestronglyMeasurable.aemeasurable.comp_fst
    unfold gaussianMixtureWeight
    exact AEMeasurable.aestronglyMeasurable (by fun_prop)
  have hint : Integrable (fun p : Z × ℝ ↦ gaussianMixtureWeight (g p.1) p.2)
      (ρ.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff hmeas).2
      ⟨ae_of_all _ fun z ↦ (integrableOn_and_integral_gaussianMixtureWeight (hg0 z)).1, ?_⟩
    refine (hg.mul_const gaussianMixtureConst).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [← (integrableOn_and_integral_gaussianMixtureWeight (hg0 z)).2]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
      (norm_of_nonneg (gaussianMixtureWeight_nonneg _ hu)).symm
  refine ⟨hint.integral_prod_right, ?_⟩
  rw [integral_integral_swap (f := fun u z ↦ gaussianMixtureWeight (g z) u) hint.swap,
    ← integral_mul_const]
  simp only [(integrableOn_and_integral_gaussianMixtureWeight (hg0 _)).2]

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {μ ν : Measure E}

omit [InnerProductSpace ℝ E] in
/-- The average of the weight `u⁻² (1 - exp (-(‖x - y‖ u)²))` over a product of finite measures
is `u⁻²` times the product of the masses minus the double integral of the Gaussian kernel. -/
private theorem integral_gaussianMixtureWeight_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u : ℝ) :
    ∫ z, gaussianMixtureWeight ‖z.1 - z.2‖ u ∂μ.prod ν =
      u ^ (-(1 + 1) : ℝ) * (μ.real univ * ν.real univ -
        ∫ y, ∫ x, exp (-(u ^ 2 * ‖x - y‖ ^ 2)) ∂μ ∂ν) := by
  have hexp : Integrable (fun z : E × E ↦ exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2))) (μ.prod ν) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z ↦ ?_)
    rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]
    positivity
  simp only [gaussianMixtureWeight, rpow_two, mul_pow, mul_comm (_ ^ 2) (u ^ 2)]
  rw [integral_const_mul, integral_sub (integrable_const _) hexp, integral_prod_symm _ hexp]
  simp [← univ_prod_univ, measureReal_prod_prod]

/-- The canonical feature map of the Gaussian kernel `exp (-u² ‖x - y‖²)` is integrable for every
finite measure. -/
private theorem integrable_kolmogorovFeature_gaussian (u : ℝ) (μ : Measure E) [IsFiniteMeasure μ] :
    Integrable (posSemidef_exp_neg_mul_sq_norm (V := E) (sq_nonneg u)).kolmogorovFeature μ :=
  Matrix.PosSemidef.integrable_kolmogorovFeature_of_le _ (by fun_prop) (C := 1) (by simp) μ

/-- For finite measures of equal total mass, the averages of the weights over the products
`μ ⊗ ν`, `μ ⊗ μ`, `ν ⊗ ν` combine to `u⁻²` times the squared maximum mean discrepancy of the
Gaussian kernel `exp (-u² ‖x - y‖²)`. -/
private theorem integral_gaussianMixtureWeight_eq_mul_mmd_sq [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : μ univ = ν univ) (u : ℝ) :
    2 * ∫ z, gaussianMixtureWeight ‖z.1 - z.2‖ u ∂μ.prod ν -
        ∫ z, gaussianMixtureWeight ‖z.1 - z.2‖ u ∂μ.prod μ -
        ∫ z, gaussianMixtureWeight ‖z.1 - z.2‖ u ∂ν.prod ν =
      u ^ (-(1 + 1) : ℝ) * (posSemidef_exp_neg_mul_sq_norm (V := E) (sq_nonneg u)).mmd μ ν ^ 2 := by
  have hreal : μ.real univ = ν.real univ := congrArg ENNReal.toReal h
  rw [Matrix.PosSemidef.mmd_def, Matrix.PosSemidef.norm_kernelMeanEmbedding_sub_sq _
      (integrable_kolmogorovFeature_gaussian u μ) (integrable_kolmogorovFeature_gaussian u ν),
    integral_gaussianMixtureWeight_prod, integral_gaussianMixtureWeight_prod,
    integral_gaussianMixtureWeight_prod, hreal]
  ring

/-- **The energy distance is a Gaussian mixture.** For finite measures of equal total mass with
finite first moments, `C` times the energy distance is the integral over `u > 0` of `u⁻²` times
the squared maximum mean discrepancy of the Gaussian kernel `exp (-u² ‖x - y‖²)`. -/
private theorem integrableOn_and_energyDist_mul_eq_integral_mmd_sq [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : μ univ = ν univ) (hμ : Integrable (fun x ↦ ‖x‖) μ)
    (hν : Integrable (fun x ↦ ‖x‖) ν) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-(1 + 1) : ℝ) *
        (posSemidef_exp_neg_mul_sq_norm (V := E) (sq_nonneg u)).mmd μ ν ^ 2) (Ioi 0) ∧
      energyDist μ ν * gaussianMixtureConst = ∫ u in Ioi 0, u ^ (-(1 + 1) : ℝ) *
        (posSemidef_exp_neg_mul_sq_norm (V := E) (sq_nonneg u)).mmd μ ν ^ 2 := by
  have hdist {ρ σ : Measure E} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
      (hρ : Integrable (fun x ↦ ‖x‖) ρ) (hσ : Integrable (fun x ↦ ‖x‖) σ) :
      Integrable (fun z : E × E ↦ ‖z.1 - z.2‖) (ρ.prod σ) :=
    ((hρ.comp_fst σ).add (hσ.comp_snd ρ)).mono' (by fun_prop)
      (ae_of_all _ fun z ↦ (norm_norm _).trans_le (norm_sub_le _ _))
  have hμν := integrableOn_and_integral_integral_gaussianMixtureWeight (hdist hμ hν)
    fun z ↦ norm_nonneg _
  have hμμ := integrableOn_and_integral_integral_gaussianMixtureWeight (hdist hμ hμ)
    fun z ↦ norm_nonneg _
  have hνν := integrableOn_and_integral_integral_gaussianMixtureWeight (hdist hν hν)
    fun z ↦ norm_nonneg _
  simp only [← integral_gaussianMixtureWeight_eq_mul_mmd_sq h]
  have hsub : IntegrableOn (fun u ↦ 2 * ∫ z, gaussianMixtureWeight ‖z.1 - z.2‖ u ∂μ.prod ν -
      ∫ z, gaussianMixtureWeight ‖z.1 - z.2‖ u ∂μ.prod μ) (Ioi 0) :=
    (hμν.1.const_mul 2).sub hμμ.1
  refine ⟨hsub.sub hνν.1, ?_⟩
  rw [integral_sub hsub hνν.1, integral_sub (hμν.1.const_mul 2) hμμ.1,
    integral_const_mul, hμν.2, hμμ.2, hνν.2, energyDist_def, ← integral_prod _ (hdist hμ hν),
    ← integral_prod _ (hdist hμ hμ), ← integral_prod _ (hdist hν hν)]
  ring

/-- **The energy distance separates measures.** On a second-countable real inner product space,
the energy distance of two finite measures of equal total mass with finite first moments, in
particular of two such probability measures, vanishes exactly when the measures are equal. -/
theorem energyDist_eq_zero_iff [IsFiniteMeasure μ] (h : μ univ = ν univ)
    (hμ : Integrable (fun x ↦ ‖x‖) μ) (hν : Integrable (fun x ↦ ‖x‖) ν) :
    energyDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ energyDist_self μ⟩
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  obtain ⟨hint, heq⟩ := integrableOn_and_energyDist_mul_eq_integral_mmd_sq h hμ hν
  -- The mixture of nonnegative squared discrepancies vanishes, hence so does almost every one.
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
      mul_nonneg (rpow_nonneg (le_of_lt hu) _) (sq_nonneg _)) hint).1
    (by rw [← heq, h0, zero_mul])
  have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot :=
    ae_neBot.2 (Measure.restrict_eq_zero.not.2 (by simp))
  obtain ⟨u, hu0, hu⟩ := ((ae_restrict_mem measurableSet_Ioi).and hae).exists
  have hmmd := (pow_eq_zero_iff two_ne_zero).1
    ((mul_eq_zero.1 hu).resolve_left (rpow_pos_of_pos hu0 _).ne')
  rw [Matrix.PosSemidef.mmd_eq_zero_iff] at hmmd
  refine Measure.ext_of_integral_exp_neg_mul_norm_sub_sq_eq (pow_pos hu0 2) (.of_forall fun x ↦ ?_)
  rw [← Matrix.PosSemidef.inner_kolmogorovFeature_kernelMeanEmbedding _
      (integrable_kolmogorovFeature_gaussian u μ), hmmd,
    Matrix.PosSemidef.inner_kolmogorovFeature_kernelMeanEmbedding _
      (integrable_kolmogorovFeature_gaussian u ν)]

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
