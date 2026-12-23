/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.RandomSums.Norm
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.EssSup.Basic

/-!
# Random sums of integrals

For finitely many integrable functions `fᵢ` on a measure space with values in a normed space,
the random norm of the tuple of their integrals is at most the integral of the random norms of
their values:

`‖∑ᵢ zᵢ • ∫ fᵢ dμ‖_{Lᵖ} ≤ ∫ ‖∑ᵢ zᵢ • fᵢ(t)‖_{Lᵖ} dμ(t)`

(`MeasureTheory.Measure.lawNorm_integral_le_lintegral_lawNorm`), for every moment
`1 ≤ p ≤ ∞` and every σ-finite coefficient law. For finite moments this is Minkowski's
integral inequality (`TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top`) applied to the
random sum `(z, t) ↦ ∑ᵢ zᵢ • fᵢ(t)`, whose integral in `t` is the random sum of the integrals.
At infinity, continuity in the coefficients gives a bound on the support of their law.
The inequality bounds random sums of integral means of operator families.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [RCLike 𝕜] {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [Fintype ι] {ν : Measure 𝕜} [SigmaFinite ν] {p : ℝ≥0∞}

/-- **Minkowski's integral inequality for random sums.** For finitely many integrable functions
`fᵢ` on an s-finite measure space and a moment `1 ≤ p ≤ ∞`, the random norm of the tuple of
integrals `∫ fᵢ dμ` is at most the integral of the random norms of the tuples of values `fᵢ(t)`.
The coefficient law `ν` is an arbitrary σ-finite measure. -/
theorem lawNorm_integral_le_lintegral_lawNorm [SFinite μ] (hp : 1 ≤ p)
    {f : ι → Ω → E} (hf : ∀ i, Integrable (f i) μ) :
    ν.lawNorm p (fun i ↦ ∫ t, f i t ∂μ) ≤ ∫⁻ t, ν.lawNorm p (fun i ↦ f i t) ∂μ := by
  -- The random sum of the integrals is the integral of the random sum.
  have hsum (z : ι → 𝕜) : ∑ i, z i • ∫ t, f i t ∂μ = ∫ t, ∑ i, z i • f i t ∂μ := by
    rw [integral_finsetSum _ fun i _ ↦ (hf i).fun_smul (z i)]
    simp only [integral_smul]
  by_cases hp' : p = ∞
  · subst p
    have hbound (t : Ω) : (Measure.pi fun _ : ι ↦ ν).support ⊆
        {z | ‖∑ i, z i • f i t‖ₑ ≤ ν.lawNorm ∞ (fun i ↦ f i t)} := by
      intro z hz
      rw [lawNorm_def, eLpNorm_exponent_top
        (by fun_prop : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • f i t).aestronglyMeasurable,
        eLpNormEssSup_eq_essSup_eNorm]
      exact TauCeti.le_essSup_of_lowerSemicontinuousAt
        ((by fun_prop : Continuous fun z : ι → 𝕜 ↦ ‖∑ i, z i • f i t‖ₑ).lowerSemicontinuous z) hz
    rw [lawNorm_def, eLpNorm_exponent_top
      (by fun_prop : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • ∫ t, f i t ∂μ).aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    filter_upwards [(Measure.pi fun _ : ι ↦ ν).support_mem_ae] with z hz
    rw [hsum]
    exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t ↦ hbound t hz)
  have hF : AEStronglyMeasurable (Function.uncurry fun (z : ι → 𝕜) t ↦ ∑ i, z i • f i t)
      ((Measure.pi fun _ : ι ↦ ν).prod μ) :=
    TauCeti.aestronglyMeasurable_sum_smul_prod (fun i (z : ι → 𝕜) ↦ z i) f
      (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable) fun i ↦ (hf i).aestronglyMeasurable
  simp only [lawNorm_def, hsum]
  exact TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hF hp hp'

end MeasureTheory.Measure
