/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Bochner
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Comparison
public import TauCeti.MeasureTheory.Function.Lp.ContinuousLinearEquiv

/-!
# Real interpolation of Bochner spaces

Let `(X₀, X₁)` be a compatible couple of Banach spaces, `0 < θ < 1`, `1 ≤ p₀, p₁ ≤ ∞` and
`1 / p = (1 - θ) / p₀ + θ / p₁` with `p < ∞`. The real interpolation space of the Bochner couple
`(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))` (`TauCeti.CompatibleCouple.bochnerCouple`) is the Bochner space
of the real interpolation space of the fibres:

`Lᵖ(μ; (X₀, X₁)_{θ,p}) ≃ (L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))_{θ,p}`

(`TauCeti.CompatibleCouple.lpEquivBochnerKMethodSpace`), a continuous linear isomorphism for every
measure `μ`, which sends a function to itself with values taken in `X₀ + X₁`
(`TauCeti.CompatibleCouple.sumSpaceEmbed_toSumₗ_lpEquivBochnerKMethodSpace`).

Both sides carry the `K`-method norms. The isomorphism is the composite of the isometry
`TauCeti.CompatibleCouple.lpEquivBochnerMeanSpace` of Lions and Peetre for the second mean spaces
with the identifications `TauCeti.CompatibleCouple.MeanSpace.equivKMethodSpaceOfInvEq` of the
second mean spaces with the `K`-method spaces, in the fibres and in the Bochner couple. Measured
by the second means with representation exponents `p₀, p₁` it preserves norms: the second mean
of the image of `f` is the `Lᵖ` norm of the fibre second means of `f`
(`TauCeti.CompatibleCouple.secondMean_toSumₗ_lpEquivBochnerKMethodSpace`).

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.2 and Appendix C.3.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V α : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [CompleteSpace X₀] [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T2Space V]
  {mα : MeasurableSpace α} {μ : Measure α} {C : CompatibleCouple 𝕜 X₀ X₁ V}
  {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] {θ : ℝ} [Fact (θ ∈ Ioo 0 1)]
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

variable (C μ) in
/-- **Real interpolation of Bochner spaces.** For `0 < θ < 1` and the interpolated exponent
`1 / p = (1 - θ) / p₀ + θ / p₁` with `p < ∞`, the continuous linear isomorphism

`Lᵖ(μ; (X₀, X₁)_{θ,p}) ≃ (L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))_{θ,p}`

between the Bochner space of the real interpolation space of the fibres and the real
interpolation space of the Bochner couple. A function goes to itself, with values taken in
`X₀ + X₁` (`sumSpaceEmbed_toSumₗ_lpEquivBochnerKMethodSpace`). -/
def lpEquivBochnerKMethodSpace :
    Lp (C.KMethodSpace θ p) p μ ≃L[𝕜] (C.bochnerCouple p₀ p₁ μ).KMethodSpace θ p :=
  ((MeanSpace.equivKMethodSpaceOfInvEq C θ hp).symm.compLpL p μ).trans
    ((C.lpEquivBochnerMeanSpace hp hp_top).toContinuousLinearEquiv.trans
      (MeanSpace.equivKMethodSpaceOfInvEq (C.bochnerCouple p₀ p₁ μ) θ hp))

/-- The second mean space of the fibres, viewed in the sum space, is the identity on the
`K`-method space. -/
private theorem toSum_comp_equivKMethodSpaceOfInvEq_symm :
    (MeanSpace.toSum : C.MeanSpace θ p₀ p₁ →L[𝕜] C.SumSpace).comp
        ((MeanSpace.equivKMethodSpaceOfInvEq C θ hp).symm : C.KMethodSpace θ p →L[𝕜] _) =
      KMethodSpace.toSum :=
  ContinuousLinearMap.ext fun z ↦ by simp [KMethodSpace.toSum_apply]

/-- The isomorphism `Lᵖ((X₀, X₁)_{θ,p}) ≃ (L^{p₀}(X₀), L^{p₁}(X₁))_{θ,p}` lies over the embedding
into `L¹ + L^∞`: the element it produces is the function `f`, with values taken in `X₀ + X₁`. -/
@[simp]
theorem sumSpaceEmbed_toSumₗ_lpEquivBochnerKMethodSpace (f : Lp (C.KMethodSpace θ p) p μ) :
    (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed
        (KMethodSpace.toSumₗ (C.lpEquivBochnerKMethodSpace μ hp hp_top f)) =
      L1AddLinfty.ofLp (KMethodSpace.toSum.compLp f) := by
  simp only [lpEquivBochnerKMethodSpace, ContinuousLinearEquiv.trans_apply,
    MeanSpace.toSumₗ_equivKMethodSpaceOfInvEq, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    coe_lpEquivBochnerMeanSpace, sumSpaceEmbed_toSumₗ_lpToBochnerMeanSpace,
    ContinuousLinearEquiv.compLpL_apply, ContinuousLinearMap.compLpL_apply,
    ContinuousLinearMap.compLp_compLp, toSum_comp_equivKMethodSpaceOfInvEq_symm]

/-- The isomorphism `Lᵖ((X₀, X₁)_{θ,p}) ≃ (L^{p₀}(X₀), L^{p₁}(X₁))_{θ,p}` sends `f` to an element
`u` of the intersection of the Bochner couple exactly when `f` is the function `s ↦ v s`, with
values in `X₀ ∩ X₁ ⊆ (X₀, X₁)_{θ,p}`, for a pointwise representative `v` of the first component
of `u`. -/
theorem lpEquivBochnerKMethodSpace_eq_ofInter_iff (f : Lp (C.KMethodSpace θ p) p μ)
    (u : (C.bochnerCouple p₀ p₁ μ).inter) {v : α → C.inter}
    (hv : ((C.bochnerCouple p₀ p₁ μ).interFst u : α → X₀) =ᵐ[μ] fun s ↦ C.interFst (v s)) :
    C.lpEquivBochnerKMethodSpace μ hp hp_top f = KMethodSpace.ofInter θ p Fact.out u ↔
      (f : α → C.KMethodSpace θ p) =ᵐ[μ] fun s ↦ KMethodSpace.ofInter θ p Fact.out (v s) := by
  rw [← KMethodSpace.toSumₗ_injective.eq_iff,
    ← (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed_injective.eq_iff,
    sumSpaceEmbed_toSumₗ_lpEquivBochnerKMethodSpace, KMethodSpace.toSumₗ_ofInter]
  exact C.ofLp_compLp_eq_sumSpaceEmbed_fstToSum_iff _
    (fun _ _ h ↦ KMethodSpace.toSumₗ_injective (by simpa only [KMethodSpace.toSum_apply] using h))
    _ (fun x ↦ (KMethodSpace.toSum_apply _).trans (KMethodSpace.toSumₗ_ofInter _ x)) f u hv

/-- **The second mean of the Bochner couple is the `Lᵖ` norm of the fibre second means.** For
`f ∈ Lᵖ(μ; (X₀, X₁)_{θ,p})`, the second mean in the Bochner couple of its image, with the
representation exponents `p₀, p₁`, is `‖s ↦ M(f(s))‖_{Lᵖ(μ)}`. -/
theorem secondMean_toSumₗ_lpEquivBochnerKMethodSpace (f : Lp (C.KMethodSpace θ p) p μ) :
    (C.bochnerCouple p₀ p₁ μ).secondMean θ p₀ p₁
        (KMethodSpace.toSumₗ (C.lpEquivBochnerKMethodSpace μ hp hp_top f)) =
      eLpNorm (fun s ↦ C.secondMean θ p₀ p₁ (KMethodSpace.toSumₗ (f s))) p μ := by
  set e := MeanSpace.equivKMethodSpaceOfInvEq C θ hp
  simp only [lpEquivBochnerKMethodSpace, ContinuousLinearEquiv.trans_apply,
    MeanSpace.toSumₗ_equivKMethodSpaceOfInvEq, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    coe_lpEquivBochnerMeanSpace, secondMean_toSumₗ_lpToBochnerMeanSpace]
  refine eLpNorm_congr_ae ?_
  filter_upwards [e.symm.coeFn_compLpL (p := p) (μ := μ) f] with s hs
  rw [hs, MeanSpace.toSumₗ_equivKMethodSpaceOfInvEq_symm]

end TauCeti.CompatibleCouple
