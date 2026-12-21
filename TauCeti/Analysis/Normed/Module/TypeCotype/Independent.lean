/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Length
public import TauCeti.Probability.RandomSums.UnitRandomization
public import TauCeti.MeasureTheory.Function.Lp.PiLp

import TauCeti.MeasureTheory.Function.AEStronglyMeasurable

/-!
# Optimal type and cotype bounds for independent symmetric summands

The optimal unit-law constants control sums of independent field-symmetric random vectors
at the matching moment, with no change of multiplier. The summands need not have the same
law or finite moments. The estimates include the essential-supremum endpoint and empty
families, and require no completeness of the vector space.

The fixed-length estimates use only the number of summands. Taking the uniform constants
gives bounds independent of that number. On the cotype side the optimal constant is assumed
finite, so it is an admissible multiplier in the deterministic test.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Propositions 7.1.16–7.1.17, pp. 66–68.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

open TauCeti.TypeCotype

variable {𝕜 Ω E ι : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {μ : Measure Ω} {Z : ι → Ω → E} {u : Measure 𝕜} [IsProbabilityMeasure u]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The optimal type constant at the number of summands bounds their sum at the matching
moment. Field symmetry and independence suffice; individual moments may be infinite. -/
theorem eLpNorm_sum_le_typeAt_mul (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, TauCeti.SymmetricLaw 𝕜 (Z i) μ) (hu : ∀ᵐ a ∂u, ‖a‖ = 1) :
    eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ ≤
      typeAt E u p p (Fintype.card ι) *
        eLpNorm (fun i ↦ eLpNorm (Z i) p μ) p Measure.count := by
  have := hi.isProbabilityMeasure
  have hF := TauCeti.aestronglyMeasurable_sum_smul_prod
    (fun i (a : ι → 𝕜) ↦ a i) Z
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable) hZ
    (μ := Measure.pi fun _ : ι ↦ u)
  rw [← hi.eLpNorm_lawNorm_eq_eLpNorm_sum hZ hs hu]
  have hinner : AEStronglyMeasurable (fun ω ↦ u.lawNorm p (fun i ↦ Z i ω)) μ := by
    simpa only [lawNorm_def] using hF.eLpNorm_prod_left (p := p)
  have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
    (g := fun ω ↦ WithLp.toLp p (fun i ↦ Z i ω)) hinner
    (.of_forall fun ω ↦ by
      simpa only [eNorm_eq_self, ofReal_norm] using
        (typeAt_card_le_iff (E := E) (ν := u) (p := p) (s := p)).mp le_rfl (fun i ↦ Z i ω))
  simpa only [eLpNorm_count_eLpNorm_eval_piLp
    (fun ω ↦ WithLp.toLp p (fun i ↦ Z i ω)),
    eLpNorm_eNorm _ (AEStronglyMeasurable.of_eval_piLp
      (f := fun ω ↦ WithLp.toLp p (fun i ↦ Z i ω)) hZ)] using hle

/-- The uniform type constant bounds sums of independent field-symmetric vectors at the
matching moment, including infinity. -/
theorem eLpNorm_sum_le_tau_mul (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, TauCeti.SymmetricLaw 𝕜 (Z i) μ) (hu : ∀ᵐ a ∂u, ‖a‖ = 1) :
    eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ ≤
      tau E u p p * eLpNorm (fun i ↦ eLpNorm (Z i) p μ) p Measure.count :=
  (hi.eLpNorm_sum_le_typeAt_mul hZ hs hu).trans
    (mul_le_mul' (typeAt_le_tau (Fintype.card ι)) le_rfl)

/-- A finite optimal cotype constant at the number of summands bounds their individual
moments by the moment of their sum, including at the essential supremum. -/
theorem eLpNorm_count_eLpNorm_le_cotypeAt_mul (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, TauCeti.SymmetricLaw 𝕜 (Z i) μ) (hu : ∀ᵐ a ∂u, ‖a‖ = 1)
    (hC : cotypeAt E u p p (Fintype.card ι) ≠ ∞) :
    eLpNorm (fun i ↦ eLpNorm (Z i) p μ) p Measure.count ≤
      cotypeAt E u p p (Fintype.card ι) * eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ := by
  have := hi.isProbabilityMeasure
  rw [eLpNorm_count_eLpNorm_eval_piLp (fun ω ↦ WithLp.toLp p (fun i ↦ Z i ω)),
    ← hi.eLpNorm_lawNorm_eq_eLpNorm_sum hZ hs hu]
  have hm : MemLp id p u :=
    (memLp_top_of_bound aestronglyMeasurable_id 1 (hu.mono fun _ ha ↦ ha.le)).mono_exponent le_top
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
    (f := fun ω ↦ WithLp.toLp p (fun i ↦ Z i ω)) (.of_eval_piLp hZ)
    (.of_forall fun ω ↦ by
      simpa only [eNorm_eq_self, ofReal_norm] using
        (hm.cotypeAt_card_le_iff hC).mp le_rfl (fun i ↦ Z i ω))

/-- A finite uniform cotype constant bounds the individual moments of independent
field-symmetric summands by the moment of their sum, including infinity. -/
theorem eLpNorm_count_eLpNorm_le_cot_mul (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, TauCeti.SymmetricLaw 𝕜 (Z i) μ) (hu : ∀ᵐ a ∂u, ‖a‖ = 1)
    (hC : cot E u p p ≠ ∞) :
    eLpNorm (fun i ↦ eLpNorm (Z i) p μ) p Measure.count ≤
      cot E u p p * eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ :=
  (hi.eLpNorm_count_eLpNorm_le_cotypeAt_mul hZ hs hu
    (ne_top_of_le_ne_top hC (cotypeAt_le_cot (Fintype.card ι)))).trans
      (mul_le_mul' (cotypeAt_le_cot (Fintype.card ι)) le_rfl)

end ProbabilityTheory.iIndepFun
