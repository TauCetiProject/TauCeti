/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Bochner.Basic
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Map
import TauCeti.Data.ENNReal.InterpolatedExponent

/-!
# Real interpolation of operators between Bochner spaces

Let `(X₀, X₁)` and `(Y₀, Y₁)` be compatible couples of Banach spaces, let `0 < θ < 1`, and let
`1 / p = (1 - θ) / p₀ + θ / p₁` with `1 ≤ p₀, p₁ ≤ ∞` and `p < ∞`. Write `S(X₀, X₁)` for the second
mean space of Lions and Peetre with representation exponents `p₀, p₁`
(`TauCeti.CompatibleCouple.MeanSpace`). Suppose that operators
`T₀ : L^{p₀}(μ; X₀) → L^{p₀}(ν; Y₀)` and `T₁ : L^{p₁}(μ; X₁) → L^{p₁}(ν; Y₁)` agree on common
functions, and that an operator `T : Lᵖ(μ; S(X₀, X₁)) → Lᵖ(ν; S(Y₀, Y₁))` agrees with `T₀` on common
functions. For `p₁ < ∞` or σ-finite `ν` it follows that
`‖T‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ`
(`TauCeti.CompatibleCouple.opNorm_bochner_meanSpace_le`).

The endpoint operators form a map of the Bochner couples. Its interpolated map is `T` under the
isometry `Lᵖ(S(X₀, X₁)) = S(L^{p₀}(X₀), L^{p₁}(X₁))`
(`TauCeti.CompatibleCouple.lpEquivBochnerMeanSpace`), since the two agree on the dense image of the
intersection of the Bochner couple. If `p₁ = ∞`, then `T₁` also has to preserve the classes of
σ-finite support, which form the upper endpoint of the Bochner couple
(`TauCeti.bochnerUpperEndpoint`). The isometry holds for the second mean whose representation
exponents are those of the Bochner spaces. Hence the operators keep the exponents `p₀` and `p₁`,
unlike in the complex method (`TauCeti.CompatibleCouple.opNorm_bochner_complexMethodSpace_le`).

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Appendix C.3.
-/

public section

open MeasureTheory ContinuousLinearMap Set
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

/-- **Interpolating operators between Bochner spaces by the second mean.** Let
`T₀ : L^{p₀}(μ; X₀) → L^{p₀}(ν; Y₀)` and `T₁ : L^{p₁}(μ; X₁) → L^{p₁}(ν; Y₁)` agree on functions
that agree almost everywhere in the ambient space, and let `T : Lᵖ(μ; S(X₀, X₁)) → Lᵖ(ν; S(Y₀, Y₁))`
agree with `T₀` on functions that agree almost everywhere in the sum space. Then
`‖T‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ`. The hypothesis `hT₁` on σ-finite supports is automatic for
`p₁ < ∞` and for σ-finite `ν`. -/
theorem opNorm_bochner_meanSpace_le
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (T₀ : Lp X₀ p₀ μ →L[𝕜] Lp Y₀ p₀ ν) (T₁ : Lp X₁ p₁ μ →L[𝕜] Lp Y₁ p₁ ν)
    (T : Lp (C.MeanSpace θ p₀ p₁) p μ →L[𝕜] Lp (D.MeanSpace θ p₀ p₁) p ν)
    (hT₁ : ∀ g ∈ bochnerUpperEndpoint 𝕜 X₁ p₁ μ, T₁ g ∈ bochnerUpperEndpoint 𝕜 Y₁ p₁ ν)
    (h₀₁ : ∀ (f : Lp X₀ p₀ μ) (g : Lp X₁ p₁ μ), (∀ᵐ ω ∂μ, C.embed₀ (f ω) = C.embed₁ (g ω)) →
      ∀ᵐ ω ∂ν, D.embed₀ (T₀ f ω) = D.embed₁ (T₁ g ω))
    (h₀ : ∀ (f : Lp (C.MeanSpace θ p₀ p₁) p μ) (g : Lp X₀ p₀ μ),
      (∀ᵐ ω ∂μ, MeanSpace.toSum (f ω) = C.fstToSum (g ω)) →
        ∀ᵐ ω ∂ν, MeanSpace.toSum (T f ω) = D.fstToSum (T₀ g ω)) :
    ‖T‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ := by
  -- The endpoint operators form a map of the Bochner couples.
  let S₁ : bochnerUpperEndpoint 𝕜 X₁ p₁ μ →L[𝕜] bochnerUpperEndpoint 𝕜 Y₁ p₁ ν := T₁.restrict hT₁
  have hS := C.bochnerCouple_fstToSum_eq_sndToSum_restrict D T₀ T₁ hT₁ h₀₁
  let e := C.lpEquivBochnerMeanSpace (θ := θ) (μ := μ) hp hp_top
  -- Its interpolated map is `T`, since they agree on the dense image of the intersection.
  have key : (D.lpToBochnerMeanSpace hp hp_top).comp
      (T.comp e.symm.toLinearIsometry.toContinuousLinearMap) = MeanSpace.map θ p₀ p₁ T₀ S₁ hS := by
    refine DFunLike.coe_injective ((MeanSpace.denseRange_ofInter
      (not_and_or.1 (mt (eq_top_iff_of_inv_eq hθ.out hp).2 hp_top))).equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun u ↦ ?_))
    let w := (C.bochnerCouple p₀ p₁ μ).interMap T₀ S₁ hS u
    have hw : (D.bochnerCouple p₀ p₁ ν).interFst w =
        T₀ ((C.bochnerCouple p₀ p₁ μ).interFst u) := by simp [w]
    rw [Function.comp_apply, Function.comp_apply, MeanSpace.map_ofInter _ _ hS hw]
    refine MeanSpace.toSumₗ_injective ((D.bochnerCouple p₀ p₁ ν).sumSpaceEmbed_injective ?_)
    rw [comp_apply, sumSpaceEmbed_toSumₗ_lpToBochnerMeanSpace, MeanSpace.toSumₗ_ofInter, hw,
      D.ofLp_compLp_eq_sumSpaceEmbed_fstToSum_iff_ae]
    refine h₀ _ _ ((C.ofLp_compLp_eq_sumSpaceEmbed_fstToSum_iff_ae (p₁ := p₁) _ _ _).1 ?_)
    exact (ofLp_toSum_compLp_lpEquivBochnerMeanSpace_symm hp hp_top _).trans
      (by rw [MeanSpace.toSumₗ_ofInter])
  refine opNorm_le_bound _ (by positivity) fun f ↦ ?_
  obtain ⟨z, rfl⟩ := e.symm.surjective f
  have hz := DFunLike.congr_fun key z
  simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry] at hz
  rw [← D.norm_lpToBochnerMeanSpace hp hp_top, hz, LinearIsometryEquiv.norm_map]
  exact MeanSpace.norm_map_le T₀ S₁ hS T₀.le_opNorm (fun g ↦ T₁.le_opNorm g) z

end TauCeti.CompatibleCouple
