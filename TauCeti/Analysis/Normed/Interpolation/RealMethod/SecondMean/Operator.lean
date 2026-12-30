/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Bochner
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Map
import TauCeti.Analysis.Normed.Operator.Dense.Range
import TauCeti.Data.ENNReal.InterpolatedExponent

/-!
# Interpolation of Bochner operators by the second mean method

Let `S(X)` denote the Lions–Peetre second mean space of a couple `X`, with representation
exponents `p₀, p₁`. An operator between Bochner spaces of exponent `p` on `S(X)` and `S(Y)`
has norm bounded by the geometric mean of its endpoint norms if all three operators agree on
common functions. Here `1 / p = (1 - θ) / p₀ + θ / p₁`, with `p` finite. The input and output
measures can differ, as in coefficient extraction from a random sum into a sequence space.

As in `TauCeti.CompatibleCouple.opNorm_bochner_complexMethodSpace_le`, the identification
on the intersection suffices. For the second mean method the isometry
`TauCeti.CompatibleCouple.lpEquivBochnerMeanSpace` uses the same exponents on the input
and output sides.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 Ω Ω' X₀ X₁ V Y₀ Y₁ W : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [NormedSpace ℝ Y₀] [IsScalarTower ℝ 𝕜 Y₀]
  [CompleteSpace Y₀]
  [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [NormedSpace ℝ Y₁] [IsScalarTower ℝ 𝕜 Y₁]
  [CompleteSpace Y₁]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [ContinuousAdd W] [T1Space W]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) (D : CompatibleCouple 𝕜 Y₀ Y₁ W)
  {μ : Measure Ω} {ν : Measure Ω'} {p₀ p₁ p : ℝ≥0∞}
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] {θ : ℝ} [hθ : Fact (θ ∈ Ioo 0 1)]
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

/-- A function represents an element of the intersection of the Bochner couple in the second
mean space exactly when the two agree almost everywhere in the fibre sum. -/
theorem lpToBochnerMeanSpace_eq_ofInter_iff_ae_eq
    (f : Lp (C.MeanSpace θ p₀ p₁) p μ) (u : (C.bochnerCouple p₀ p₁ μ).inter) :
    C.lpToBochnerMeanSpace hp hp_top f = MeanSpace.ofInter θ p₀ p₁ u ↔
      ∀ᵐ ω ∂μ, MeanSpace.toSum (f ω) =
        C.fstToSum ((C.bochnerCouple p₀ p₁ μ).interFst u ω) := by
  rw [← MeanSpace.toSumₗ_injective.eq_iff,
    ← (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed_injective.eq_iff,
    sumSpaceEmbed_toSumₗ_lpToBochnerMeanSpace, MeanSpace.toSumₗ_ofInter,
    sumSpaceEmbed_fstToSum, bochnerCouple_embed₀_apply, L1AddLinfty.ofLp_eq_ofLp_iff]
  refine Filter.eventually_congr ?_
  filter_upwards [MeanSpace.toSum.coeFn_compLp f,
    C.fstToSum.coeFn_compLp ((C.bochnerCouple p₀ p₁ μ).interFst u)] with ω hf hu
  rw [hf, hu]

include hp hp_top in
/-- **Second mean interpolation of consistent Bochner operators.** Assume the endpoint maps
agree on common functions, and the map between the interpolated spaces agrees with the first
endpoint there. Then its operator norm is at most the geometric mean of the endpoint norms.
Preserving σ-finite support at the upper endpoint is automatic if `p₁ < ∞` or `ν` is σ-finite. -/
theorem opNorm_bochner_meanSpace_le
    (T₀ : Lp X₀ p₀ μ →L[𝕜] Lp Y₀ p₀ ν) (T₁ : Lp X₁ p₁ μ →L[𝕜] Lp Y₁ p₁ ν)
    (T : Lp (C.MeanSpace θ p₀ p₁) p μ →L[𝕜] Lp (D.MeanSpace θ p₀ p₁) p ν)
    (hT₁ : ∀ g ∈ bochnerUpperEndpoint 𝕜 X₁ p₁ μ, T₁ g ∈ bochnerUpperEndpoint 𝕜 Y₁ p₁ ν)
    (h₀₁ : ∀ (f : Lp X₀ p₀ μ) (g : Lp X₁ p₁ μ), (∀ᵐ ω ∂μ, C.embed₀ (f ω) = C.embed₁ (g ω)) →
      ∀ᵐ ω ∂ν, D.embed₀ (T₀ f ω) = D.embed₁ (T₁ g ω))
    (h₀ : ∀ (f : Lp (C.MeanSpace θ p₀ p₁) p μ) (g : Lp X₀ p₀ μ),
      (∀ᵐ ω ∂μ, MeanSpace.toSum (f ω) = C.fstToSum (g ω)) →
        ∀ᵐ ω ∂ν, MeanSpace.toSum (T f ω) = D.fstToSum (T₀ g ω)) :
    ‖T‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ := by
  let S₁ := T₁.restrict hT₁
  have hS (u : (C.bochnerCouple p₀ p₁ μ).inter) :
      (D.bochnerCouple p₀ p₁ ν).fstToSum (T₀ ((C.bochnerCouple p₀ p₁ μ).interFst u)) =
        (D.bochnerCouple p₀ p₁ ν).sndToSum (S₁ ((C.bochnerCouple p₀ p₁ μ).interSnd u)) := by
    rw [fstToSum_eq_sndToSum_iff, bochnerCouple_embed₀_eq_embed₁_iff]
    exact h₀₁ _ _ (by simpa using C.mem_bochnerCouple_inter_iff.1 u.property)
  -- It suffices to estimate functions coming from the intersection.
  let e := C.lpEquivBochnerMeanSpace (μ := μ) hp hp_top
  have hd := MeanSpace.denseRange_ofInter (C := C.bochnerCouple p₀ p₁ μ) (θ := θ)
    (not_and_or.1 (mt (eq_top_iff_of_inv_eq hθ.out hp).2 hp_top))
  refine T.opNorm_le_of_denseRange
    (e.symm.surjective.denseRange.comp hd e.symm.continuous) (by positivity) fun u ↦ ?_
  let w := (C.bochnerCouple p₀ p₁ μ).interMap T₀ S₁ hS u
  have hw : (D.bochnerCouple p₀ p₁ ν).interFst w =
      T₀ ((C.bochnerCouple p₀ p₁ μ).interFst u) := by simp [w]
  have hf := (C.lpToBochnerMeanSpace_eq_ofInter_iff_ae_eq hp hp_top
    (e.symm (MeanSpace.ofInter θ p₀ p₁ u)) u).1 (by
      rw [← coe_lpEquivBochnerMeanSpace]
      exact e.apply_symm_apply _)
  have heq := (D.lpToBochnerMeanSpace_eq_ofInter_iff_ae_eq hp hp_top _ w).2
    (by rw [hw]; exact h₀ _ _ hf)
  rw [Function.comp_apply, ← D.norm_lpToBochnerMeanSpace hp hp_top, heq,
    ← MeanSpace.map_ofInter T₀ S₁ hS hw, LinearIsometryEquiv.norm_map]
  exact MeanSpace.norm_map_le T₀ S₁ hS T₀.le_opNorm (fun g ↦ T₁.le_opNorm g) _

end TauCeti.CompatibleCouple
