/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple.Map
public import TauCeti.MeasureTheory.Function.Lp.L1AddLinfty
public import TauCeti.Probability.RandomSums.FirstChaos.Basic

/-!
# The compatible couple of two spaces of coefficient sums

Let `(X₀, X₁)` be a compatible couple of normed spaces, and let `a₀` and `a₁` be families of scalar
functions in `L^{p₀}(μ)` and `L^{p₁}(μ)`. The closed spans `firstChaos a₀ X₀ ⊆ L^{p₀}(μ; X₀)` and
`firstChaos a₁ X₁ ⊆ L^{p₁}(μ; X₁)` of the coefficient sums `∑ i, a i ⊗ x i` form a compatible
couple, `TauCeti.CompatibleCouple.firstChaosCouple`. Both spans are embedded into `L¹ + L^∞` of the
Banach sum `X₀ + X₁`, as the spaces of the Bochner couple `TauCeti.CompatibleCouple.bochnerCouple`
are. Thus two coefficient sums are identified exactly when their values agree almost everywhere in
the ambient space of `(X₀, X₁)`
(`TauCeti.CompatibleCouple.firstChaosCouple_embed₀_eq_embed₁_iff`). The measure and the two
exponents are arbitrary.

When the two families agree almost everywhere, as they do for the classes of one family of functions
at two exponents, a vector `w` of `X₀ ∩ X₁` gives the element `a i ⊗ w` of the intersection of the
two spans. This is the continuous linear map `TauCeti.CompatibleCouple.chaosTermInter`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.15–7.4.17, pp. 118–121.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V Ω ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [MeasurableSpace Ω] {μ : Measure Ω} {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- The compatible couple of the closed spans of coefficient sums `∑ i, a₀ i ⊗ x i` in
`L^{p₀}(μ; X₀)` and `∑ i, a₁ i ⊗ y i` in `L^{p₁}(μ; X₁)`, for a compatible couple `(X₀, X₁)`. Both
are embedded into `L¹ + L^∞` of the Banach sum `X₀ + X₁`. -/
def firstChaosCouple (C : CompatibleCouple 𝕜 X₀ X₁ V) (a₀ : ι → Lp 𝕜 p₀ μ) (a₁ : ι → Lp 𝕜 p₁ μ) :
    CompatibleCouple 𝕜 (firstChaos a₀ X₀) (firstChaos a₁ X₁) (L1AddLinfty 𝕜 C.SumSpace μ) where
  embed₀ := L1AddLinfty.ofLp.comp ((C.fstToSum.compLpL p₀ μ).comp (firstChaos a₀ X₀).subtypeL)
  embed₁ := L1AddLinfty.ofLp.comp ((C.sndToSum.compLpL p₁ μ).comp (firstChaos a₁ X₁).subtypeL)
  embed₀_injective := L1AddLinfty.ofLp_injective.comp
    ((C.fstToSum.compLp_injective C.fstToSum_injective).comp Subtype.val_injective)
  embed₁_injective := L1AddLinfty.ofLp_injective.comp
    ((C.sndToSum.compLp_injective C.sndToSum_injective).comp Subtype.val_injective)

variable (C : CompatibleCouple 𝕜 X₀ X₁ V) {a₀ : ι → Lp 𝕜 p₀ μ} {a₁ : ι → Lp 𝕜 p₁ μ}

@[simp]
theorem firstChaosCouple_embed₀_apply (f : firstChaos a₀ X₀) :
    (C.firstChaosCouple a₀ a₁).embed₀ f = L1AddLinfty.ofLp (C.fstToSum.compLp (f : Lp X₀ p₀ μ)) :=
  (rfl)

@[simp]
theorem firstChaosCouple_embed₁_apply (g : firstChaos a₁ X₁) :
    (C.firstChaosCouple a₀ a₁).embed₁ g = L1AddLinfty.ofLp (C.sndToSum.compLp (g : Lp X₁ p₁ μ)) :=
  (rfl)

/-- Elements of the two spans have the same image in `L¹ + L^∞` exactly when their values agree
almost everywhere in the ambient space of `(X₀, X₁)`. -/
theorem firstChaosCouple_embed₀_eq_embed₁_iff (f : firstChaos a₀ X₀) (g : firstChaos a₁ X₁) :
    (C.firstChaosCouple a₀ a₁).embed₀ f = (C.firstChaosCouple a₀ a₁).embed₁ g ↔
      ∀ᵐ ω ∂μ, C.embed₀ ((f : Lp X₀ p₀ μ) ω) = C.embed₁ ((g : Lp X₁ p₁ μ) ω) := by
  rw [firstChaosCouple_embed₀_apply, firstChaosCouple_embed₁_apply, L1AddLinfty.ofLp_eq_ofLp_iff]
  refine Filter.eventually_congr ?_
  filter_upwards [C.fstToSum.coeFn_compLp (f : Lp X₀ p₀ μ),
    C.sndToSum.coeFn_compLp (g : Lp X₁ p₁ μ)] with ω h₀ h₁
  rw [h₀, h₁, ← C.sumSpaceEmbed_injective.eq_iff, sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum]

/-- A pair lies in the intersection of the two spans exactly when its components agree almost
everywhere in the ambient space of `(X₀, X₁)`. -/
theorem mem_firstChaosCouple_inter_iff {x : firstChaos a₀ X₀ × firstChaos a₁ X₁} :
    x ∈ (C.firstChaosCouple a₀ a₁).inter ↔
      ∀ᵐ ω ∂μ, C.embed₀ ((x.1 : Lp X₀ p₀ μ) ω) = C.embed₁ ((x.2 : Lp X₁ p₁ μ) ω) := by
  rw [mem_inter_iff, firstChaosCouple_embed₀_eq_embed₁_iff]

variable (ha : ∀ i, a₀ i =ᵐ[μ] a₁ i)

include ha in
/-- For families of coordinates that agree almost everywhere, `a₀ i ⊗ w` and `a₁ i ⊗ w` are the same
element of the sum of the two spans when `w ∈ X₀ ∩ X₁`. -/
theorem firstChaosCouple_fstToSum_chaosTerm_interFst (i : ι) (w : C.inter) :
    (C.firstChaosCouple a₀ a₁).fstToSum (chaosTerm a₀ i (C.interFst w)) =
      (C.firstChaosCouple a₀ a₁).sndToSum (chaosTerm a₁ i (C.interSnd w)) := by
  rw [fstToSum_eq_sndToSum_iff, firstChaosCouple_embed₀_eq_embed₁_iff, coe_chaosTerm, coe_chaosTerm]
  filter_upwards [ha i, (toSpanSingleton 𝕜 (C.interFst w)).coeFn_compLp (a₀ i),
    (toSpanSingleton 𝕜 (C.interSnd w)).coeFn_compLp (a₁ i)] with ω h h₀ h₁
  rw [h₀, h₁, h, toSpanSingleton_apply, toSpanSingleton_apply, map_smul, map_smul,
    C.embed₀_interFst]

/-- The elementary tensor `w ↦ a i ⊗ w` from `X₀ ∩ X₁` into the intersection of the two spans, for
families of coordinates that agree almost everywhere. -/
def chaosTermInter (i : ι) : C.inter →L[𝕜] (C.firstChaosCouple a₀ a₁).inter :=
  C.interMap (chaosTerm a₀ i) (chaosTerm a₁ i) (C.firstChaosCouple_fstToSum_chaosTerm_interFst ha i)

@[simp]
theorem coe_chaosTermInter_fst (i : ι) (w : C.inter) :
    (C.chaosTermInter ha i w).val.1 = chaosTerm a₀ i w.val.1 := by
  simp [chaosTermInter]

@[simp]
theorem coe_chaosTermInter_snd (i : ι) (w : C.inter) :
    (C.chaosTermInter ha i w).val.2 = chaosTerm a₁ i w.val.2 := by
  simp [chaosTermInter]

end TauCeti.CompatibleCouple
