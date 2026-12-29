/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Bochner
public import TauCeti.Data.ENNReal.InterpolatedExponent
public import TauCeti.Probability.RandomSums.Duality
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Map
import TauCeti.Probability.RandomSums.FirstChaos.Product.Truncation
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Range
import TauCeti.Topology.Algebra.Module.Equiv.Submodule

/-!
# Real interpolation of closed spans of coefficient sums

Let `(X₀, X₁)` be a compatible couple of real or complex Banach spaces, let `0 < θ < 1`, and let
`1 / p = (1 - θ) / p₀ + θ / p₁` with `1 ≤ p₀, p₁ ≤ ∞` and `p < ∞`. Write `S(X₀, X₁)` for the second
mean space of Lions and Peetre with representation exponents `p₀, p₁`
(`TauCeti.CompatibleCouple.MeanSpace`), that is, the elements of `X₀ + X₁` of finite second mean,
normed by the second mean. For a family `a` of scalar coordinates on a measure space, consider the
closed span of the coefficient sums `∑ i, a i ⊗ x i` in `L^{p₀}(μ; X₀)`, in `L^{p₁}(μ; X₁)` and in
`Lᵖ(μ; S(X₀, X₁))`. The first two form the couple `TauCeti.CompatibleCouple.firstChaosCouple`, and
this file compares its second mean space with the third span.

The interpolated inclusion of the closed spans into the Bochner spaces, followed by the isometry
`S(L^{p₀}(X₀), L^{p₁}(X₁)) = Lᵖ(S(X₀, X₁))`, is an injective contraction
`TauCeti.CompatibleCouple.firstChaosMeanSpaceToLp` that keeps the underlying function. It is defined
for two arbitrary families of coordinates, provided that the span in `L^{p₁}(μ; X₁)` lies in the
upper endpoint of the Bochner couple; see `TauCeti.firstChaos_le_bochnerUpperEndpoint`. Now suppose
that one family of tests is biorthogonal to `a` at both exponents `p₀` and `p₁`.

* If arbitrarily large finite truncations are uniformly bounded on both closed spans, then this
  contraction takes values in the closed span in `Lᵖ(μ; S(X₀, X₁))`
  (`TauCeti.CompatibleCouple.firstChaosMeanSpaceToLp_mem_firstChaos`). If the members of `a` are
  products of independent integrable centered random variables, this holds for every couple of
  Banach spaces, without further geometric assumptions
  (`TauCeti.CompatibleCouple.firstChaosMeanSpaceToLp_mem_firstChaos_of_ae_eq_finsetProd`). A
  separate statement covers products of one coordinate from each of finitely many families of
  independent random signs or uniform phases
  (`TauCeti.CompatibleCouple.firstChaosMeanSpaceToLp_mem_firstChaos_of_isUnitLaw`).
* If arbitrarily large finite truncations are bounded by `K₀` and `K₁` on the whole Bochner spaces
  `L^{p₀}(μ; X₀)` and `L^{p₁}(μ; X₁)`, then the contraction is an isomorphism onto the closed span,
  and its inverse has norm at most `K₀ ^ (1 - θ) * K₁ ^ θ`
  (`TauCeti.CompatibleCouple.firstChaosMeanSpaceEquiv`).

The second mean is taken with the exponents `p₀, p₁` on both sides, so that no constants are lost in
the interpolation of the Bochner spaces. The corresponding results for the complex method are in
`TauCeti.Probability.RandomSums.FirstChaos.ComplexInterpolation`.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.15–7.4.17 and 7.5.16–7.5.17, pp. 118–121 and 141–142.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap Filter Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

section CanonicalMap

variable {𝕜 Ω ι₀ ι₁ ι X₀ X₁ V : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [MeasurableSpace Ω]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T2Space V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) {μ : Measure Ω} {p₀ p₁ p : ℝ≥0∞}
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] {θ : ℝ} [Fact (θ ∈ Ioo 0 1)]

section Inclusion

variable (a₀ : ι₀ → Lp 𝕜 p₀ μ) (a₁ : ι₁ → Lp 𝕜 p₁ μ)
  (hS : firstChaos a₁ X₁ ≤ bochnerUpperEndpoint 𝕜 X₁ p₁ μ)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

/-- The canonical map from the second mean space of the couple of closed spans of coefficient sums
into `Lᵖ(μ; S(X₀, X₁))`, where `S(X₀, X₁)` is the second mean space of the fibres: the interpolated
inclusion of the spans into the Bochner spaces, followed by the inverse of
`lpEquivBochnerMeanSpace`. The span in `L^{p₁}(μ; X₁)` must lie in the upper endpoint of the Bochner
couple. This always holds for `p₁ < ∞` or a σ-finite measure (`firstChaos_le_bochnerUpperEndpoint`).
The map does not increase norms (`norm_firstChaosMeanSpaceToLp_le`), is injective
(`firstChaosMeanSpaceToLp_injective`) and keeps the underlying function
(`ofLp_toSum_compLp_firstChaosMeanSpaceToLp`). -/
def firstChaosMeanSpaceToLp :
    (C.firstChaosCouple a₀ a₁).MeanSpace θ p₀ p₁ →L[𝕜] Lp (C.MeanSpace θ p₀ p₁) p μ :=
  (C.lpEquivBochnerMeanSpace (μ := μ) hp
      hp_top).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (MeanSpace.map θ p₀ p₁ (firstChaos a₀ X₀).subtypeL (Submodule.inclusionL hS)
      (C.fstToSum_subtypeL_eq_sndToSum_inclusionL a₀ hS))

variable {a₀ a₁}

/-- The canonical map does not increase norms. -/
theorem norm_firstChaosMeanSpaceToLp_le (u : (C.firstChaosCouple a₀ a₁).MeanSpace θ p₀ p₁) :
    ‖C.firstChaosMeanSpaceToLp a₀ a₁ hS hp hp_top u‖ ≤ ‖u‖ := by
  rw [firstChaosMeanSpaceToLp, comp_apply]
  refine ((C.lpEquivBochnerMeanSpace hp hp_top).symm.norm_map _).trans_le ?_
  exact MeanSpace.norm_map_le_of_norm_le _ _ _ (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) u

/-- The canonical map keeps the underlying function: the image of `u`, with values taken in
`X₀ + X₁`, is the element of `L¹ + L^∞` that `u` represents. -/
@[simp]
theorem ofLp_toSum_compLp_firstChaosMeanSpaceToLp
    (u : (C.firstChaosCouple a₀ a₁).MeanSpace θ p₀ p₁) :
    L1AddLinfty.ofLp (MeanSpace.toSum.compLp (C.firstChaosMeanSpaceToLp a₀ a₁ hS hp hp_top u)) =
      (C.firstChaosCouple a₀ a₁).sumSpaceEmbed (MeanSpace.toSumₗ u) := by
  rw [firstChaosMeanSpaceToLp, comp_apply]
  refine (ofLp_toSum_compLp_lpEquivBochnerMeanSpace_symm hp hp_top _).trans ?_
  exact MeanSpace.sumSpaceEmbed_toSumₗ_map _ _ _ LinearMap.id (fun _ ↦ by simp)
    (fun _ ↦ by simp) u

/-- The canonical map is injective. -/
theorem firstChaosMeanSpaceToLp_injective :
    Function.Injective (C.firstChaosMeanSpaceToLp (θ := θ) a₀ a₁ hS hp hp_top) := fun u v huv ↦ by
  refine MeanSpace.toSumₗ_injective ((C.firstChaosCouple a₀ a₁).sumSpaceEmbed_injective ?_)
  rw [← C.ofLp_toSum_compLp_firstChaosMeanSpaceToLp hS hp hp_top, huv,
    C.ofLp_toSum_compLp_firstChaosMeanSpaceToLp hS hp hp_top]

end Inclusion

section Matching

variable {a₀ : ι → Lp 𝕜 p₀ μ} {a₁ : ι → Lp 𝕜 p₁ μ} {a : ι → Lp 𝕜 p μ}
  (hS : firstChaos a₁ X₁ ≤ bochnerUpperEndpoint 𝕜 X₁ p₁ μ)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

/-- When the three coordinates agree almost everywhere at `i`, the canonical map sends `a i ⊗ w`,
for `w ∈ X₀ ∩ X₁`, to `a i ⊗ w` with `w` regarded as an element of the second mean space. -/
theorem firstChaosMeanSpaceToLp_ofInter_chaosTermInter (i : ι)
    (h₀₁ : a₀ i =ᵐ[μ] a₁ i) (ha : a i =ᵐ[μ] a₀ i) (w : C.inter) :
    C.firstChaosMeanSpaceToLp a₀ a₁ hS hp hp_top
        (MeanSpace.ofInter θ p₀ p₁ (C.chaosTermInter i h₀₁ w)) =
      (toSpanSingleton 𝕜 (MeanSpace.ofInter θ p₀ p₁ w)).compLp (a i) := by
  refine MeanSpace.toSum.compLp_injective MeanSpace.toSum_injective
    (L1AddLinfty.ofLp_injective (𝕜 := 𝕜) ?_)
  -- In `X₀ + X₁`, both sides are the tensor of the coordinate with the image of `w`.
  simp only [ofLp_toSum_compLp_firstChaosMeanSpaceToLp, MeanSpace.toSumₗ_ofInter,
    sumSpaceEmbed_fstToSum, firstChaosCouple_embed₀_apply, interFst_apply, coe_chaosTermInter_fst,
    coe_chaosTerm, compLp_compLp, comp_toSpanSingleton, MeanSpace.toSum_apply]
  rw [L1AddLinfty.ofLp_eq_ofLp_iff]
  filter_upwards [ha, coeFn_compLp (toSpanSingleton 𝕜 (C.fstToSum w.val.1)) (a₀ i),
    coeFn_compLp (toSpanSingleton 𝕜 (C.fstToSum w.val.1)) (a i)] with ω h h₁ h₂
  rw [h₁, h₂, h]

end Matching

end CanonicalMap

variable {𝕜 Ω ι X₀ X₁ V : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T2Space V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) {μ : Measure Ω} {p₀ p₁ p : ℝ≥0∞}
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] {θ : ℝ} [hθ : Fact (θ ∈ Ioo 0 1)]

section Truncation

variable {α β : ι → Ω → 𝕜} (h₀ : BiorthogonalAt α β p₀ μ) (h₁ : BiorthogonalAt α β p₁ μ)
  {a : ι → Lp 𝕜 p μ} (ha : ∀ i, a i =ᵐ[μ] h₀.coord i)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

include ha in
/-- **Interpolating closed spans of coefficient sums.** Suppose arbitrarily large truncations are
bounded by `M₀` on the closed span in `L^{p₀}(μ; X₀)` and by `M₁` on the closed span in
`L^{p₁}(μ; X₁)`. Then the canonical map takes its values in the closed span of the coefficient sums
`∑ i, a i ⊗ x i` with `x i` in the second mean space of `(X₀, X₁)`. -/
theorem firstChaosMeanSpaceToLp_mem_firstChaos {M₀ M₁ : ℝ}
    (hM : ∃ᶠ t in atTop,
      (∀ f : firstChaos h₀.coord X₀, ‖h₀.truncation X₀ t (f : Lp X₀ p₀ μ)‖ ≤ M₀ * ‖f‖) ∧
      ∀ g : firstChaos h₁.coord X₁, ‖h₁.truncation X₁ t (g : Lp X₁ p₁ μ)‖ ≤ M₁ * ‖g‖)
    (u : (C.firstChaosCouple h₀.coord h₁.coord).MeanSpace θ p₀ p₁) :
    C.firstChaosMeanSpaceToLp h₀.coord h₁.coord
        (firstChaos_le_bochnerUpperEndpoint_of_ae_eq (h₀.coord_ae_eq_coord h₁)
          (mt (eq_top_iff_of_inv_eq hθ.out hp).2 hp_top)) hp hp_top u ∈
      firstChaos a (C.MeanSpace θ p₀ p₁) :=
  C.mem_firstChaos_of_apply_chaosTermInter h₀ h₁
    (MeanSpace.denseRange_ofInter
      (not_and_or.1 (mt (eq_top_iff_of_inv_eq hθ.out hp).2 hp_top))) hM
    (fun i ↦ C.firstChaosMeanSpaceToLp_ofInter_chaosTermInter _ hp hp_top i
      (h₀.coord_ae_eq_coord h₁ i) (ha i)) u

variable {K₀ K₁ : ℝ}
  (hK : ∃ᶠ t in atTop, ‖h₀.truncation X₀ t‖ ≤ K₀ ∧ ‖h₁.truncation X₁ t‖ ≤ K₁)

include hK in
/-- **The inverse estimate.** If arbitrarily large truncations are bounded by `K₀` on
`L^{p₀}(μ; X₀)` and by `K₁` on `L^{p₁}(μ; X₁)`, then the canonical map `T` satisfies
`‖u‖ ≤ K₀ ^ (1 - θ) * K₁ ^ θ * ‖T u‖`. -/
theorem norm_le_rpow_mul_rpow_mul_norm_firstChaosMeanSpaceToLp
    (u : (C.firstChaosCouple h₀.coord h₁.coord).MeanSpace θ p₀ p₁) :
    ‖u‖ ≤ K₀ ^ (1 - θ) * K₁ ^ θ *
      ‖C.firstChaosMeanSpaceToLp h₀.coord h₁.coord
        (firstChaos_le_bochnerUpperEndpoint_of_ae_eq (h₀.coord_ae_eq_coord h₁)
          (mt (eq_top_iff_of_inv_eq hθ.out hp).2 hp_top)) hp hp_top u‖ := by
  have hfin := mt (eq_top_iff_of_inv_eq hθ.out hp).2 hp_top
  have hS := firstChaos_le_bochnerUpperEndpoint_of_ae_eq (X := X₁) (h₀.coord_ae_eq_coord h₁) hfin
  set T := C.firstChaosMeanSpaceToLp (θ := θ) h₀.coord h₁.coord hS hp hp_top
  have hcl : IsClosed {u | ‖u‖ ≤ K₀ ^ (1 - θ) * K₁ ^ θ * ‖T u‖} :=
    isClosed_le continuous_norm (continuous_const.mul T.continuous.norm)
  refine hcl.closure_subset_iff.2 ?_ ((MeanSpace.denseRange_ofInter (not_and_or.1 hfin)).dense_image
    (MeanSpace.ofInter θ p₀ p₁).continuous
    (C.dense_setOf_exists_bochnerCouple_projection h₀ h₁ hK) u)
  rintro _ ⟨x, ⟨P₀, P₁, hP, hP₀, hP₁, hx⟩, rfl⟩
  let y := (C.firstChaosCouple h₀.coord h₁.coord).interMap _ _
    (C.fstToSum_subtypeL_eq_sndToSum_inclusionL h₀.coord hS) x
  have hxy : MeanSpace.map θ p₀ p₁ P₀ P₁ hP (MeanSpace.ofInter θ p₀ p₁ y) =
      MeanSpace.ofInter θ p₀ p₁ x :=
    MeanSpace.map_ofInter _ _ hP (by simpa [y] using hx.symm)
  have hTx : ‖T (MeanSpace.ofInter θ p₀ p₁ x)‖ = ‖MeanSpace.ofInter θ p₀ p₁ y‖ := by
    rw [← MeanSpace.map_ofInter _ _
      (C.fstToSum_subtypeL_eq_sndToSum_inclusionL h₀.coord hS) (x := x) (y := y)
      (by simp [y])]
    exact (C.lpEquivBochnerMeanSpace hp hp_top).symm.norm_map _
  rw [Set.mem_ofPred_eq, hTx, ← hxy]
  exact MeanSpace.norm_map_le _ _ hP hP₀ hP₁ _

include ha hK in
/-- If arbitrarily large truncations are bounded by `K₀` on `L^{p₀}(μ; X₀)` and by `K₁` on
`L^{p₁}(μ; X₁)`, then the canonical map is onto the closed span of the coefficient sums
`∑ i, a i ⊗ x i` with `x i` in the second mean space of `(X₀, X₁)`. -/
theorem range_firstChaosMeanSpaceToLp :
    (C.firstChaosMeanSpaceToLp (θ := θ) h₀.coord h₁.coord
        (firstChaos_le_bochnerUpperEndpoint_of_ae_eq (h₀.coord_ae_eq_coord h₁)
          (mt (eq_top_iff_of_inv_eq hθ.out hp).2 hp_top)) hp hp_top).range =
      firstChaos a (C.MeanSpace θ p₀ p₁) :=
  have hfin := not_and_or.1 (mt (eq_top_iff_of_inv_eq hθ.out hp).2 hp_top)
  C.range_eq_firstChaos_of_apply_chaosTermInter h₀ h₁ (MeanSpace.denseRange_ofInter hfin)
    (hK.mono fun _ ht ↦ ⟨fun f ↦ le_of_opNorm_le _ ht.1 (f : Lp X₀ p₀ μ),
      fun g ↦ le_of_opNorm_le _ ht.2 (g : Lp X₁ p₁ μ)⟩)
    (fun i ↦ C.firstChaosMeanSpaceToLp_ofInter_chaosTermInter _ hp hp_top i
      (h₀.coord_ae_eq_coord h₁ i) (ha i)) (MeanSpace.denseRange_ofInter hfin)
    (C.norm_le_rpow_mul_rpow_mul_norm_firstChaosMeanSpaceToLp h₀ h₁ hp hp_top hK)

/-- **Real interpolation commutes with forming closed spans of coefficient sums**, if arbitrarily
large truncations are bounded by `K₀` and `K₁` on the Bochner spaces `L^{p₀}(μ; X₀)` and
`L^{p₁}(μ; X₁)`. The spaces carry the second mean norms with exponents `p₀, p₁`. The isomorphism is
the canonical map `firstChaosMeanSpaceToLp`. It has norm at most one
(`norm_firstChaosMeanSpaceEquiv_le`), and its inverse has norm at most `K₀ ^ (1 - θ) * K₁ ^ θ`
(`norm_firstChaosMeanSpaceEquiv_symm_le`). -/
def firstChaosMeanSpaceEquiv :
    (C.firstChaosCouple h₀.coord h₁.coord).MeanSpace θ p₀ p₁ ≃L[𝕜]
      firstChaos a (C.MeanSpace θ p₀ p₁) :=
  have hR := C.range_firstChaosMeanSpaceToLp h₀ h₁ ha hp hp_top hK
  (equivRange (C.firstChaosMeanSpaceToLp_injective _ hp hp_top)
    (isClosed_range_of_range_eq hR)).trans (.ofEq _ _ hR)

@[simp]
theorem coe_firstChaosMeanSpaceEquiv
    (u : (C.firstChaosCouple h₀.coord h₁.coord).MeanSpace θ p₀ p₁) :
    (C.firstChaosMeanSpaceEquiv h₀ h₁ ha hp hp_top hK u : Lp (C.MeanSpace θ p₀ p₁) p μ) =
      C.firstChaosMeanSpaceToLp h₀.coord h₁.coord
        (firstChaos_le_bochnerUpperEndpoint_of_ae_eq (h₀.coord_ae_eq_coord h₁)
          (mt (eq_top_iff_of_inv_eq hθ.out hp).2 hp_top)) hp hp_top u := by
  simp only [firstChaosMeanSpaceEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_ofEq_apply, coe_equivRange, coe_codRestrict_apply]

/-- Applying the canonical map to the inverse equivalence recovers the underlying `Lᵖ` class. -/
@[simp]
theorem firstChaosMeanSpaceToLp_firstChaosMeanSpaceEquiv_symm
    (f : firstChaos a (C.MeanSpace θ p₀ p₁)) :
    C.firstChaosMeanSpaceToLp h₀.coord h₁.coord
        (firstChaos_le_bochnerUpperEndpoint_of_ae_eq (h₀.coord_ae_eq_coord h₁)
          (mt (eq_top_iff_of_inv_eq hθ.out hp).2 hp_top)) hp hp_top
        ((C.firstChaosMeanSpaceEquiv h₀ h₁ ha hp hp_top hK).symm f) =
      (f : Lp (C.MeanSpace θ p₀ p₁) p μ) := by
  rw [← C.coe_firstChaosMeanSpaceEquiv h₀ h₁ ha hp hp_top hK,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The equivalence does not increase norms. -/
theorem norm_firstChaosMeanSpaceEquiv_le
    (u : (C.firstChaosCouple h₀.coord h₁.coord).MeanSpace θ p₀ p₁) :
    ‖C.firstChaosMeanSpaceEquiv h₀ h₁ ha hp hp_top hK u‖ ≤ ‖u‖ := by
  rw [← Submodule.norm_coe, coe_firstChaosMeanSpaceEquiv]
  exact C.norm_firstChaosMeanSpaceToLp_le _ hp hp_top u

/-- The inverse of the equivalence has norm at most `K₀ ^ (1 - θ) * K₁ ^ θ`. -/
theorem norm_firstChaosMeanSpaceEquiv_symm_le (f : firstChaos a (C.MeanSpace θ p₀ p₁)) :
    ‖(C.firstChaosMeanSpaceEquiv h₀ h₁ ha hp hp_top hK).symm f‖ ≤
      K₀ ^ (1 - θ) * K₁ ^ θ * ‖f‖ := by
  refine (C.norm_le_rpow_mul_rpow_mul_norm_firstChaosMeanSpaceToLp h₀ h₁ hp hp_top hK _).trans_eq ?_
  rw [firstChaosMeanSpaceToLp_firstChaosMeanSpaceEquiv_symm, Submodule.norm_coe]

end Truncation

section Product

variable {κ : Type*}

/-- Let the coordinates `α i` have common biorthogonal tests `β i` at both exponents, and let them
be products of independent integrable centered random variables over finite sets `A i` of indices.
Then the canonical map takes its values in the closed span of the coefficient sums `∑ i, a i ⊗ x i`
with `x i` in the second mean space of `(X₀, X₁)`. The endpoints `X₀` and `X₁` are arbitrary Banach
spaces; no geometric assumption on them is needed. -/
theorem firstChaosMeanSpaceToLp_mem_firstChaos_of_ae_eq_finsetProd {z : κ → Ω → 𝕜}
    {A : ι → Finset κ} {α β : ι → Ω → 𝕜} (h₀ : BiorthogonalAt α β p₀ μ)
    (h₁ : BiorthogonalAt α β p₁ μ) (hi : ProbabilityTheory.iIndepFun z μ)
    (hz : ∀ i, ∀ q ∈ A i, Integrable (z q) μ) (h0 : ∀ i, ∀ q ∈ A i, ∫ ω, z q ω ∂μ = 0)
    (hα : ∀ i, α i =ᵐ[μ] fun ω ↦ ∏ q ∈ A i, z q ω) {a : ι → Lp 𝕜 p μ}
    (ha : ∀ i, a i =ᵐ[μ] h₀.coord i)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (u : (C.firstChaosCouple h₀.coord h₁.coord).MeanSpace θ p₀ p₁) :
    C.firstChaosMeanSpaceToLp h₀.coord h₁.coord
        (firstChaos_le_bochnerUpperEndpoint_of_ae_eq (h₀.coord_ae_eq_coord h₁)
          (mt (eq_top_iff_of_inv_eq hθ.out hp).2 hp_top)) hp hp_top u ∈
      firstChaos a (C.MeanSpace θ p₀ p₁) :=
  C.firstChaosMeanSpaceToLp_mem_firstChaos (M₀ := 1) (M₁ := 1) h₀ h₁ ha hp hp_top
    (by simpa only [one_mul] using
      h₀.frequently_norm_truncation_le_of_ae_eq_finsetProd h₁ hi hz h0 hα) u

/-- **Interpolating random sums over products of unit coordinates.** Let `z (j, i)` be independent
with a common unit law, for `j` in a finite type. Then the canonical map takes the second mean space
of the closed spans of the sums `∑ i, (∏ j, z (j, i j)) ⊗ x i` in `L^{p₀}(μ; X₀)` and
`L^{p₁}(μ; X₁)` into the closed span of the same sums in `Lᵖ(μ; S(X₀, X₁))`, where `S(X₀, X₁)` is
the second mean space of the fibres. -/
theorem firstChaosMeanSpaceToLp_mem_firstChaos_of_isUnitLaw [Fintype κ] {z : κ × ι → Ω → 𝕜}
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜} (hν : ν.IsUnitLaw)
    (hi : ProbabilityTheory.iIndepFun z μ) (hz : ∀ q, ProbabilityTheory.HasLaw (z q) ν μ)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (u : (C.firstChaosCouple (hν.biorthogonalAt_prod_apply hi hz p₀).coord
      (hν.biorthogonalAt_prod_apply hi hz p₁).coord).MeanSpace θ p₀ p₁) :
    C.firstChaosMeanSpaceToLp _ _
        (firstChaos_le_bochnerUpperEndpoint_of_ae_eq
          ((hν.biorthogonalAt_prod_apply hi hz p₀).coord_ae_eq_coord
            (hν.biorthogonalAt_prod_apply hi hz p₁))
          (mt (eq_top_iff_of_inv_eq hθ.out hp).2 hp_top)) hp hp_top u ∈
      firstChaos (hν.biorthogonalAt_prod_apply hi hz p).coord (C.MeanSpace θ p₀ p₁) :=
  C.firstChaosMeanSpaceToLp_mem_firstChaos (M₀ := 1) (M₁ := 1) _ _
    (fun i ↦ (hν.biorthogonalAt_prod_apply hi hz p).coord_ae_eq_coord _ i) hp hp_top
    (by simpa only [one_mul] using hν.frequently_norm_truncation_le hi hz) u

end Product

end TauCeti.CompatibleCouple
