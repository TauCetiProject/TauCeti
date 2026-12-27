/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Bochner.Basic
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Density
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
public import TauCeti.Probability.RandomSums.FirstChaos.Product

/-!
# Complex interpolation of closed spans of coefficient sums

Let `(X₀, X₁)` be a compatible couple of complex Banach spaces, let `0 < θ < 1`, and let
`1 / p = (1 - θ) / p₀ + θ / p₁` with `p < ∞`. For a family `a` of scalar coordinates on a σ-finite
measure space, consider the closed span of the coefficient sums `∑ i, a i ⊗ x i` in
`L^{p₀}(μ; X₀)`, in `L^{p₁}(μ; X₁)` and in `Lᵖ(μ; [X₀, X₁]_θ)`. The first two form the couple
`TauCeti.CompatibleCouple.firstChaosCouple`, and this file compares its complex interpolation space
with the third span.

The interpolated inclusion of the closed spans into the Bochner spaces, followed by the
identification `[L^{p₀}(X₀), L^{p₁}(X₁)]_θ = Lᵖ([X₀, X₁]_θ)`, is an injective contraction
`TauCeti.CompatibleCouple.firstChaosComplexMethodToLp` that keeps the underlying function. Suppose
that `a` has biorthogonal tests at both exponents.

* If arbitrarily large finite truncations are bounded on the two closed spans, then the values of
  this contraction lie in the closed span in `Lᵖ(μ; [X₀, X₁]_θ)`
  (`TauCeti.CompatibleCouple.firstChaosComplexMethodToLp_mem_firstChaos`). For products of
  independent centered coordinates this holds for every couple
  (`TauCeti.CompatibleCouple.firstChaosComplexMethodToLp_mem_firstChaos_of_ae_eq_finsetProd`),
  in particular for products of one coordinate from each of finitely many families of random signs
  or uniform phases
  (`TauCeti.CompatibleCouple.firstChaosComplexMethodToLp_mem_firstChaos_of_isUnitLaw`).
* If arbitrarily large finite truncations are bounded by `K₀` and `K₁` on the whole Bochner spaces
  `L^{p₀}(μ; X₀)` and `L^{p₁}(μ; X₁)`, then the contraction is an isomorphism onto the closed span,
  and its inverse has norm at most `K₀ ^ (1 - θ) * K₁ ^ θ`
  (`TauCeti.CompatibleCouple.firstChaosComplexMethodEquiv`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.15–7.4.17 and 7.5.16–7.5.17, pp. 118–121 and 141–142.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap Filter Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {Ω ι X₀ X₁ V : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T2Space V]
  (C : CompatibleCouple ℂ X₀ X₁ V) {μ : Measure Ω} [SigmaFinite μ] {p₀ p₁ p : ℝ≥0∞}
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] {θ : ℝ}

section Inclusion

variable (a₀ : ι → Lp ℂ p₀ μ) (a₁ : ι → Lp ℂ p₁ μ)

/-- The inclusion of the closed span in `L^{p₁}(μ; X₁)` into the upper endpoint of the Bochner
couple, which is all of `L^{p₁}(μ; X₁)` for a σ-finite measure. -/
private def upperInclusion : firstChaos a₁ X₁ →L[ℂ] bochnerUpperEndpoint ℂ X₁ p₁ μ :=
  (firstChaos a₁ X₁).subtypeL.codRestrict _ fun f ↦ by simp

omit [CompleteSpace X₁] in
private theorem coe_upperInclusion (f : firstChaos a₁ X₁) :
    (upperInclusion a₁ f : Lp X₁ p₁ μ) = f :=
  coe_codRestrict_apply _ _ _ f

omit [CompleteSpace X₁] in
private theorem norm_upperInclusion (f : firstChaos a₁ X₁) : ‖upperInclusion a₁ f‖ = ‖f‖ := by
  rw [← Submodule.norm_coe (upperInclusion a₁ f), coe_upperInclusion, Submodule.norm_coe]

omit [CompleteSpace X₀] [CompleteSpace X₁] in
private theorem fstToSum_subtypeL_eq_sndToSum_upperInclusion
    (x : (C.firstChaosCouple a₀ a₁).inter) :
    (C.bochnerCouple p₀ p₁ μ).fstToSum
        ((firstChaos a₀ X₀).subtypeL ((C.firstChaosCouple a₀ a₁).interFst x)) =
      (C.bochnerCouple p₀ p₁ μ).sndToSum
        (upperInclusion a₁ ((C.firstChaosCouple a₀ a₁).interSnd x)) :=
  fstToSum_interFst_eq_sndToSum_interSnd_of_embed_eq _ _ LinearMap.id (fun _ ↦ by simp)
    (fun _ ↦ by simp [coe_upperInclusion]) x

variable (hθ : θ ∈ Ioo (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

/-- The canonical map from the complex interpolation space of the couple of closed spans of
coefficient sums into `Lᵖ(μ; [X₀, X₁]_θ)`: the interpolated inclusion of the spans into the Bochner
spaces, followed by `bochnerComplexMethodEquiv`. It does not increase norms
(`norm_firstChaosComplexMethodToLp_le`), is injective (`firstChaosComplexMethodToLp_injective`) and
keeps the underlying function (`ofLp_toSum_compLp_firstChaosComplexMethodToLp`). -/
def firstChaosComplexMethodToLp :
    (C.firstChaosCouple a₀ a₁).ComplexMethodSpace θ →L[ℂ] Lp (C.ComplexMethodSpace θ) p μ :=
  (C.bochnerComplexMethodEquiv (μ := μ) hθ hp
      hp_top).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ComplexMethodSpace.map θ (firstChaos a₀ X₀).subtypeL (upperInclusion a₁)
      (C.fstToSum_subtypeL_eq_sndToSum_upperInclusion a₀ a₁))

variable {a₀ a₁}

/-- The canonical map does not increase norms. -/
theorem norm_firstChaosComplexMethodToLp_le
    (u : (C.firstChaosCouple a₀ a₁).ComplexMethodSpace θ) :
    ‖C.firstChaosComplexMethodToLp a₀ a₁ hθ hp hp_top u‖ ≤ ‖u‖ := by
  rw [firstChaosComplexMethodToLp, comp_apply]
  refine ((C.bochnerComplexMethodEquiv hθ hp hp_top).norm_map _).trans_le ?_
  refine ComplexMethodSpace.norm_map_le_of_norm_le _ _ _ (fun f ↦ ?_) (fun g ↦ ?_) u
  · rw [Submodule.subtypeL_apply, Submodule.norm_coe]
  · rw [norm_upperInclusion]

/-- The canonical map keeps the underlying function: the image of `u`, with values taken in
`X₀ + X₁`, is the element of `L¹ + L^∞` that `u` represents. -/
@[simp]
theorem ofLp_toSum_compLp_firstChaosComplexMethodToLp
    (u : (C.firstChaosCouple a₀ a₁).ComplexMethodSpace θ) :
    L1AddLinfty.ofLp (ComplexMethodSpace.toSum.compLp
        (C.firstChaosComplexMethodToLp a₀ a₁ hθ hp hp_top u)) =
      (C.firstChaosCouple a₀ a₁).sumSpaceEmbed (ComplexMethodSpace.toSum u) := by
  rw [firstChaosComplexMethodToLp, comp_apply]
  refine (C.ofLp_toSum_compLp_bochnerComplexMethodEquiv hθ hp hp_top _).trans ?_
  exact ComplexMethodSpace.sumSpaceEmbed_toSum_map _ _ _ LinearMap.id (fun _ ↦ by simp)
    (fun _ ↦ by simp [coe_upperInclusion]) u

/-- The canonical map is injective. -/
theorem firstChaosComplexMethodToLp_injective :
    Function.Injective (C.firstChaosComplexMethodToLp a₀ a₁ hθ hp hp_top) := fun u v huv ↦ by
  refine ComplexMethodSpace.toSum_injective
    ((C.firstChaosCouple a₀ a₁).sumSpaceEmbed_injective ?_)
  rw [← C.ofLp_toSum_compLp_firstChaosComplexMethodToLp hθ hp hp_top, huv,
    C.ofLp_toSum_compLp_firstChaosComplexMethodToLp hθ hp hp_top]

variable {a : ι → Lp ℂ p μ} (h₀₁ : ∀ i, a₀ i =ᵐ[μ] a₁ i) (ha : ∀ i, a i =ᵐ[μ] a₀ i)

include ha in
/-- The canonical map sends `a i ⊗ w`, for `w ∈ X₀ ∩ X₁`, to `a i ⊗ w` with `w` regarded as an
element of `[X₀, X₁]_θ`. -/
theorem firstChaosComplexMethodToLp_ofInter_chaosTermInter (i : ι) (w : C.inter) :
    C.firstChaosComplexMethodToLp a₀ a₁ hθ hp hp_top
        (ComplexMethodSpace.ofInter θ (C.chaosTermInter h₀₁ i w)) =
      (toSpanSingleton ℂ (ComplexMethodSpace.ofInter θ w)).compLp (a i) := by
  have hθ' := Ioo_subset_Icc_self hθ
  refine ComplexMethodSpace.toSum.compLp_injective ComplexMethodSpace.toSum_injective
    (L1AddLinfty.ofLp_injective (𝕜 := ℂ) ?_)
  rw [ofLp_toSum_compLp_firstChaosComplexMethodToLp, ComplexMethodSpace.toSum_ofInter hθ',
    sumSpaceEmbed_fstToSum, firstChaosCouple_embed₀_apply, L1AddLinfty.ofLp_eq_ofLp_iff]
  filter_upwards [ha i, C.fstToSum.coeFn_compLp ((toSpanSingleton ℂ (C.interFst w)).compLp (a₀ i)),
    (toSpanSingleton ℂ (C.interFst w)).coeFn_compLp (a₀ i),
    ComplexMethodSpace.toSum.coeFn_compLp
      ((toSpanSingleton ℂ (ComplexMethodSpace.ofInter θ w)).compLp (a i)),
    (toSpanSingleton ℂ (ComplexMethodSpace.ofInter θ w)).coeFn_compLp (a i)] with ω h h₁ h₂ h₃ h₄
  rw [h₃, h₄, h, toSpanSingleton_apply, map_smul, ComplexMethodSpace.toSum_ofInter hθ', ← map_smul,
    ← toSpanSingleton_apply, ← h₂, ← h₁, interFst_apply, coe_chaosTermInter_fst, coe_chaosTerm,
    ← interFst_apply]

end Inclusion

section Truncation

variable {α β : ι → Ω → ℂ} (h₀ : BiorthogonalAt α β p₀ μ) (h₁ : BiorthogonalAt α β p₁ μ)
  {a : ι → Lp ℂ p μ} (ha : ∀ i, a i =ᵐ[μ] h₀.coord i) (hθ : θ ∈ Ioo (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

include ha in
/-- **Interpolating closed spans of coefficient sums.** If arbitrarily large truncations are bounded
on the closed spans in `L^{p₀}(μ; X₀)` and `L^{p₁}(μ; X₁)`, then the canonical map takes its values
in the closed span of the coefficient sums `∑ i, a i ⊗ x i` with `x i ∈ [X₀, X₁]_θ`. The bounds
`M₀` and `M₁` do not enter the conclusion. -/
theorem firstChaosComplexMethodToLp_mem_firstChaos {M₀ M₁ : ℝ}
    (hM : ∃ᶠ t in atTop,
      (∀ f : firstChaos h₀.coord X₀, ‖h₀.truncation X₀ t (f : Lp X₀ p₀ μ)‖ ≤ M₀ * ‖f‖) ∧
      ∀ g : firstChaos h₁.coord X₁, ‖h₁.truncation X₁ t (g : Lp X₁ p₁ μ)‖ ≤ M₁ * ‖g‖)
    (u : (C.firstChaosCouple h₀.coord h₁.coord).ComplexMethodSpace θ) :
    C.firstChaosComplexMethodToLp h₀.coord h₁.coord hθ hp hp_top u ∈
      firstChaos a (C.ComplexMethodSpace θ) := by
  set T := C.firstChaosComplexMethodToLp h₀.coord h₁.coord hθ hp hp_top
  have hcl := (isClosed_firstChaos (E := C.ComplexMethodSpace θ) a).preimage T.continuous
  refine hcl.closure_subset_iff.2 ?_ ((ComplexMethodSpace.denseRange_ofInter θ).dense_image
    (ComplexMethodSpace.ofInter θ).continuous (C.dense_iSup_range_chaosTermInter h₀ h₁ hM) u)
  rintro _ ⟨x, hx, rfl⟩
  have hle : ⨆ i, (C.chaosTermInter (h₀.coord_ae_eq_coord h₁) i).range ≤
      (firstChaos a (C.ComplexMethodSpace θ)).comap
        (T.comp (ComplexMethodSpace.ofInter θ)).toLinearMap := by
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨w, rfl⟩
    rw [Submodule.mem_comap]
    exact (C.firstChaosComplexMethodToLp_ofInter_chaosTermInter hθ hp hp_top
      (h₀.coord_ae_eq_coord h₁) ha i w).symm ▸ compLp_toSpanSingleton_mem_firstChaos a i _
  exact hle hx

variable {K₀ K₁ : ℝ}
  (hK : ∃ᶠ t in atTop, ‖h₀.truncation X₀ t‖ ≤ K₀ ∧ ‖h₁.truncation X₁ t‖ ≤ K₁)

include hK in
omit [ContinuousAdd V] [T2Space V] [SigmaFinite μ] in
/-- Bounds of the truncations on the whole Bochner spaces restrict to the closed spans. -/
private theorem frequently_norm_truncation_le :
    ∃ᶠ t in atTop,
      (∀ f : firstChaos h₀.coord X₀, ‖h₀.truncation X₀ t (f : Lp X₀ p₀ μ)‖ ≤ K₀ * ‖f‖) ∧
      ∀ g : firstChaos h₁.coord X₁, ‖h₁.truncation X₁ t (g : Lp X₁ p₁ μ)‖ ≤ K₁ * ‖g‖ :=
  hK.mono fun _ ht ↦ ⟨fun f ↦ le_of_opNorm_le _ ht.1 (f : Lp X₀ p₀ μ),
    fun g ↦ le_of_opNorm_le _ ht.2 (g : Lp X₁ p₁ μ)⟩

include hK in
/-- **The inverse estimate.** If arbitrarily large truncations are bounded by `K₀` on
`L^{p₀}(μ; X₀)` and by `K₁` on `L^{p₁}(μ; X₁)`, then the canonical map `T` satisfies
`‖u‖ ≤ K₀ ^ (1 - θ) * K₁ ^ θ * ‖T u‖`. -/
theorem norm_le_rpow_mul_rpow_mul_norm_firstChaosComplexMethodToLp
    (u : (C.firstChaosCouple h₀.coord h₁.coord).ComplexMethodSpace θ) :
    ‖u‖ ≤ K₀ ^ (1 - θ) * K₁ ^ θ *
      ‖C.firstChaosComplexMethodToLp h₀.coord h₁.coord hθ hp hp_top u‖ := by
  set T := C.firstChaosComplexMethodToLp h₀.coord h₁.coord hθ hp hp_top
  have hθ' := Ioo_subset_Icc_self hθ
  have hcl : IsClosed {u | ‖u‖ ≤ K₀ ^ (1 - θ) * K₁ ^ θ * ‖T u‖} :=
    isClosed_le continuous_norm (continuous_const.mul T.continuous.norm)
  refine hcl.closure_subset_iff.2 ?_ ((ComplexMethodSpace.denseRange_ofInter θ).dense_image
    (ComplexMethodSpace.ofInter θ).continuous
    (C.dense_iSup_range_chaosTermInter h₀ h₁ (frequently_norm_truncation_le h₀ h₁ hK)) u)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨t, ⟨ht₀, ht₁⟩, hx₀, -⟩ :=
    (hK.and_eventually (C.eventually_truncation_eq_of_mem_iSup_range h₀ h₁ hx)).exists
  -- The truncations of the two Bochner spaces form a map of couples that fixes `x`.
  have hQ (y : (C.bochnerCouple p₀ p₁ μ).inter) :
      (C.firstChaosCouple h₀.coord h₁.coord).fstToSum
          (h₀.truncation X₀ t ((C.bochnerCouple p₀ p₁ μ).interFst y)) =
        (C.firstChaosCouple h₀.coord h₁.coord).sndToSum
          (((h₁.truncation X₁ t).comp (bochnerUpperEndpoint ℂ X₁ p₁ μ).subtypeL)
            ((C.bochnerCouple p₀ p₁ μ).interSnd y)) :=
    C.fstToSum_truncation_eq_sndToSum_truncation h₀ h₁ t
      (by simpa using C.mem_bochnerCouple_inter_iff.1 y.property)
  let y := (C.firstChaosCouple h₀.coord h₁.coord).interMap _ _
    (C.fstToSum_subtypeL_eq_sndToSum_upperInclusion h₀.coord h₁.coord) x
  have hxy : ComplexMethodSpace.map θ _ _ hQ (ComplexMethodSpace.ofInter θ y) =
      ComplexMethodSpace.ofInter θ x :=
    ComplexMethodSpace.map_ofInter _ _ hQ hθ' (by simpa [y] using hx₀.symm)
  have hTx : ‖T (ComplexMethodSpace.ofInter θ x)‖ = ‖ComplexMethodSpace.ofInter θ y‖ := by
    rw [← ComplexMethodSpace.map_ofInter _ _
      (C.fstToSum_subtypeL_eq_sndToSum_upperInclusion h₀.coord h₁.coord) hθ' (x := x) (y := y)
      (by simp [y])]
    exact (C.bochnerComplexMethodEquiv hθ hp hp_top).norm_map _
  rw [Set.mem_ofPred_eq, hTx, ← hxy]
  exact ComplexMethodSpace.norm_map_le _ _ hQ hθ' ((norm_nonneg (h₀.truncation X₀ t)).trans ht₀)
    ((norm_nonneg (h₁.truncation X₁ t)).trans ht₁) (le_of_opNorm_le _ ht₀)
    (fun g ↦ le_of_opNorm_le _ ht₁ (g : Lp X₁ p₁ μ)) _

include ha hK in
/-- If arbitrarily large truncations are bounded on the Bochner spaces `L^{p₀}(μ; X₀)` and
`L^{p₁}(μ; X₁)`, then the canonical map is onto the closed span of the coefficient sums
`∑ i, a i ⊗ x i` with `x i ∈ [X₀, X₁]_θ`. -/
theorem range_firstChaosComplexMethodToLp :
    (C.firstChaosComplexMethodToLp h₀.coord h₁.coord hθ hp hp_top).range =
      firstChaos a (C.ComplexMethodSpace θ) := by
  set T := C.firstChaosComplexMethodToLp h₀.coord h₁.coord hθ hp hp_top
  have hR : IsClosed (T.range : Set (Lp (C.ComplexMethodSpace θ) p μ)) := by
    obtain ⟨t, ht₀, ht₁⟩ := hK.exists
    have hK₀ := (norm_nonneg (h₀.truncation X₀ t)).trans ht₀
    have hK₁ := (norm_nonneg (h₁.truncation X₁ t)).trans ht₁
    exact (AddMonoidHomClass.antilipschitz_of_bound T
      (K := ⟨K₀ ^ (1 - θ) * K₁ ^ θ, by positivity⟩)
      (C.norm_le_rpow_mul_rpow_mul_norm_firstChaosComplexMethodToLp h₀ h₁ hθ hp hp_top
        hK)).isClosed_range T.uniformContinuous
  refine le_antisymm ?_ ((firstChaos_le_iff a _ ?_).2 fun i y ↦ ?_)
  · rintro _ ⟨u, rfl⟩
    exact C.firstChaosComplexMethodToLp_mem_firstChaos h₀ h₁ ha hθ hp hp_top
      (frequently_norm_truncation_le h₀ h₁ hK) u
  · exact hR
  · refine (ComplexMethodSpace.denseRange_ofInter θ).induction_on
      (p := fun y ↦ (toSpanSingleton ℂ y).compLp (a i) ∈ T.range) y ?_ fun w ↦
      ⟨_, C.firstChaosComplexMethodToLp_ofInter_chaosTermInter hθ hp hp_top
        (h₀.coord_ae_eq_coord h₁) ha i w⟩
    simpa only [Set.preimage, Function.comp_apply, coe_chaosTerm, SetLike.mem_coe] using
      hR.preimage (continuous_subtypeVal.comp (chaosTerm a i).continuous)

/-- **Complex interpolation commutes with forming closed spans of coefficient sums**, if arbitrarily
large truncations are bounded by `K₀` and `K₁` on the Bochner spaces `L^{p₀}(μ; X₀)` and
`L^{p₁}(μ; X₁)`. The isomorphism is the canonical map `firstChaosComplexMethodToLp`. It has norm at
most one (`norm_firstChaosComplexMethodEquiv_le`), and its inverse has norm at most
`K₀ ^ (1 - θ) * K₁ ^ θ` (`norm_firstChaosComplexMethodEquiv_symm_le`). -/
def firstChaosComplexMethodEquiv :
    (C.firstChaosCouple h₀.coord h₁.coord).ComplexMethodSpace θ ≃L[ℂ]
      firstChaos a (C.ComplexMethodSpace θ) :=
  .ofBijective ((C.firstChaosComplexMethodToLp h₀.coord h₁.coord hθ hp hp_top).codRestrict _
      (C.firstChaosComplexMethodToLp_mem_firstChaos h₀ h₁ ha hθ hp hp_top
        (frequently_norm_truncation_le h₀ h₁ hK)))
    (LinearMap.ker_eq_bot.2 fun _ _ h ↦ C.firstChaosComplexMethodToLp_injective hθ hp hp_top
      (congrArg Subtype.val h))
    (LinearMap.range_eq_top.2 fun f ↦ by
      obtain ⟨u, hu⟩ := (C.range_firstChaosComplexMethodToLp h₀ h₁ ha hθ hp hp_top hK).ge f.property
      exact ⟨u, Subtype.ext hu⟩)

@[simp]
theorem coe_firstChaosComplexMethodEquiv
    (u : (C.firstChaosCouple h₀.coord h₁.coord).ComplexMethodSpace θ) :
    (C.firstChaosComplexMethodEquiv h₀ h₁ ha hθ hp hp_top hK u : Lp (C.ComplexMethodSpace θ) p μ) =
      C.firstChaosComplexMethodToLp h₀.coord h₁.coord hθ hp hp_top u :=
  (rfl)

/-- The equivalence does not increase norms. -/
theorem norm_firstChaosComplexMethodEquiv_le
    (u : (C.firstChaosCouple h₀.coord h₁.coord).ComplexMethodSpace θ) :
    ‖C.firstChaosComplexMethodEquiv h₀ h₁ ha hθ hp hp_top hK u‖ ≤ ‖u‖ := by
  rw [← Submodule.norm_coe, coe_firstChaosComplexMethodEquiv]
  exact C.norm_firstChaosComplexMethodToLp_le hθ hp hp_top u

/-- The inverse of the equivalence has norm at most `K₀ ^ (1 - θ) * K₁ ^ θ`. -/
theorem norm_firstChaosComplexMethodEquiv_symm_le (f : firstChaos a (C.ComplexMethodSpace θ)) :
    ‖(C.firstChaosComplexMethodEquiv h₀ h₁ ha hθ hp hp_top hK).symm f‖ ≤
      K₀ ^ (1 - θ) * K₁ ^ θ * ‖f‖ := by
  refine (C.norm_le_rpow_mul_rpow_mul_norm_firstChaosComplexMethodToLp h₀ h₁ hθ hp hp_top hK
    _).trans_eq ?_
  rw [← C.coe_firstChaosComplexMethodEquiv h₀ h₁ ha hθ hp hp_top hK,
    ContinuousLinearEquiv.apply_symm_apply, Submodule.norm_coe]

end Truncation

section Product

variable {κ : Type*} {z : κ → Ω → ℂ} {A : ι → Finset κ} {α β : ι → Ω → ℂ}

/-- For coordinates that are products of independent centered random variables over finite sets of
indices, the canonical map takes its values in the closed span of the coefficient sums
`∑ i, a i ⊗ x i` with `x i ∈ [X₀, X₁]_θ`. No property of `X₀` and `X₁` is needed. -/
theorem firstChaosComplexMethodToLp_mem_firstChaos_of_ae_eq_finsetProd
    (h₀ : BiorthogonalAt α β p₀ μ) (h₁ : BiorthogonalAt α β p₁ μ)
    (hi : ProbabilityTheory.iIndepFun z μ) (hz : ∀ q, Integrable (z q) μ)
    (h0 : ∀ q, ∫ ω, z q ω ∂μ = 0) (hα : ∀ i, α i =ᵐ[μ] fun ω ↦ ∏ q ∈ A i, z q ω)
    {a : ι → Lp ℂ p μ} (ha : ∀ i, a i =ᵐ[μ] h₀.coord i) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (u : (C.firstChaosCouple h₀.coord h₁.coord).ComplexMethodSpace θ) :
    C.firstChaosComplexMethodToLp h₀.coord h₁.coord hθ hp hp_top u ∈
      firstChaos a (C.ComplexMethodSpace θ) := by
  refine C.firstChaosComplexMethodToLp_mem_firstChaos (M₀ := 1) (M₁ := 1) h₀ h₁ ha hθ hp hp_top
    ((h₀.injective_of_ae_eq_finsetProd hα).frequently_forall_mem_iff_subset.mono ?_) u
  rintro t ⟨S, hS⟩
  exact ⟨fun f ↦ (h₀.norm_truncation_le_of_ae_eq_finsetProd hi hz h0 hα hS f).trans_eq
      (one_mul _).symm,
    fun g ↦ (h₁.norm_truncation_le_of_ae_eq_finsetProd hi hz h0 hα hS g).trans_eq (one_mul _).symm⟩

/-- **Interpolating random sums over products of unit coordinates.** Let `z (j, i)` be independent
with a common unit law, for `j` in a finite type. Then the canonical map takes the complex
interpolation space of the closed spans of the sums `∑ i, (∏ j, z (j, i j)) ⊗ x i` in
`L^{p₀}(μ; X₀)` and `L^{p₁}(μ; X₁)` into the closed span of the same sums in
`Lᵖ(μ; [X₀, X₁]_θ)`. -/
theorem firstChaosComplexMethodToLp_mem_firstChaos_of_isUnitLaw [Fintype κ] {z : κ × ι → Ω → ℂ}
    {ν : Measure ℂ} (hν : ν.IsUnitLaw) (hi : ProbabilityTheory.iIndepFun z μ)
    (hz : ∀ q, ProbabilityTheory.HasLaw (z q) ν μ) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (u : (C.firstChaosCouple (hν.biorthogonalAt_prod_apply hi hz p₀).coord
      (hν.biorthogonalAt_prod_apply hi hz p₁).coord).ComplexMethodSpace θ) :
    C.firstChaosComplexMethodToLp _ _ hθ hp hp_top u ∈
      firstChaos (hν.biorthogonalAt_prod_apply hi hz p).coord (C.ComplexMethodSpace θ) := by
  have := hi.isProbabilityMeasure
  have hmean (q : κ × ι) : ∫ ω, z q ω ∂μ = 0 := (hz q).integral_eq.trans hν.integral_id
  have hint (q : κ × ι) : Integrable (z q) μ :=
    ((hz q).memLp hν.memLp_id_top).integrable le_top
  exact C.firstChaosComplexMethodToLp_mem_firstChaos_of_ae_eq_finsetProd _ _ hi hint hmean
    (A := tupleGraph) (fun i ↦ .of_forall fun ω ↦ (prod_tupleGraph i fun q ↦ z q ω).symm)
    (fun i ↦ (hν.biorthogonalAt_prod_apply hi hz p).coord_ae_eq_coord _ i) hθ hp hp_top u

end Product

end TauCeti.CompatibleCouple
