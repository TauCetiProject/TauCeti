/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.Bochner
public import TauCeti.Probability.RandomSums.FirstChaos.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn

/-!
# The compatible couple of two spaces of coefficient sums

Let `(X₀, X₁)` be a compatible couple of normed spaces, let `1 ≤ p₀, p₁ ≤ ∞`, and let `a₀` and `a₁`
be families of scalar functions in `L^{p₀}(μ)` and `L^{p₁}(μ)`, possibly with different index types.
The closed spans `firstChaos a₀ X₀ ⊆ L^{p₀}(μ; X₀)` and `firstChaos a₁ X₁ ⊆ L^{p₁}(μ; X₁)` of the
coefficient sums `∑ i, a i ⊗ x i` form a compatible couple,
`TauCeti.CompatibleCouple.firstChaosCouple`. Both spans are embedded into `L¹ + L^∞` of the normed
sum `X₀ + X₁`, which is complete when both endpoints are, as the spaces of the Bochner couple
`TauCeti.CompatibleCouple.bochnerCouple` are. Thus two coefficient sums are identified exactly when
their values agree almost everywhere in the ambient space of `(X₀, X₁)`
(`TauCeti.CompatibleCouple.firstChaosCouple_embed₀_eq_embed₁_iff`). The measure is arbitrary.

The inclusions of the two spans form a map into the Bochner couple
(`TauCeti.CompatibleCouple.fstToSum_subtypeL_eq_sndToSum_inclusionL`) when the second span lies in
the upper endpoint of that couple. This is a condition only for `p₁ = ∞`, and there it suffices that
the functions `a₁ i` have σ-finite support (`TauCeti.firstChaos_le_bochnerUpperEndpoint`). For two
families that agree almost everywhere this holds for every measure, unless both exponents are
infinite (`TauCeti.firstChaos_le_bochnerUpperEndpoint_of_ae_eq`).

When the families agree almost everywhere at `i`, a vector `w` of `X₀ ∩ X₁` gives the element
`a i ⊗ w` of the intersection of the two spans. This is the continuous linear map
`TauCeti.CompatibleCouple.chaosTermInter`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.15–7.4.17, pp. 118–121.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace TauCeti

/-- The closed span of coefficient sums `∑ i, a i ⊗ x i` lies in the upper endpoint of the Bochner
couple if, for `p = ∞`, every `a i` vanishes off a set on which the measure is σ-finite. For `p < ∞`
there is no condition, and for a σ-finite measure the condition always holds
(`MeasureTheory.AEStronglyMeasurable.aefinStronglyMeasurable`). -/
theorem firstChaos_le_bochnerUpperEndpoint {𝕜 X Ω ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {a : ι → Lp 𝕜 p μ} (h : p = ∞ → ∀ i, AEFinStronglyMeasurable (a i) μ) :
    firstChaos a X ≤ bochnerUpperEndpoint 𝕜 X p μ :=
  (firstChaos_le_iff a _ isClosed_bochnerUpperEndpoint).2 fun i x ↦
    mem_bochnerUpperEndpoint_iff.2 fun hp ↦
      ((toSpanSingleton 𝕜 x).continuous.comp_aefinStronglyMeasurable (h hp i) (map_zero _)).congr
      (((toSpanSingleton 𝕜 x).coeFn_compLp (a i)).mono fun _ h ↦ h.symm)

/-- Let `a₀` and `a₁` be families in `L^{p₀}(μ)` and `L^{p₁}(μ)` that agree almost everywhere.
Unless both exponents are infinite, the closed span of the coefficient sums `∑ i, a₁ i ⊗ x i` lies
in the upper endpoint of the Bochner couple. The measure is arbitrary. -/
theorem firstChaos_le_bochnerUpperEndpoint_of_ae_eq {𝕜 X Ω ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [MeasurableSpace Ω] {μ : Measure Ω} {p₀ p₁ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] {a₀ : ι → Lp 𝕜 p₀ μ} {a₁ : ι → Lp 𝕜 p₁ μ} (h₀₁ : ∀ i, a₀ i =ᵐ[μ] a₁ i)
    (hp : ¬(p₀ = ∞ ∧ p₁ = ∞)) : firstChaos a₁ X ≤ bochnerUpperEndpoint 𝕜 X p₁ μ := by
  refine firstChaos_le_bochnerUpperEndpoint fun hp₁ i ↦ ?_
  have hf : a₀ i ∈ bochnerUpperEndpoint 𝕜 𝕜 p₀ μ := by
    rw [bochnerUpperEndpoint_eq_top fun hp₀ ↦ hp ⟨hp₀, hp₁⟩]
    exact Submodule.mem_top
  exact mem_bochnerUpperEndpoint_iff.mp (mem_bochnerUpperEndpoint_of_ae_eq hf (h₀₁ i)) hp₁

namespace CompatibleCouple

variable {𝕜 X₀ X₁ V Ω ι₀ ι₁ ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [MeasurableSpace Ω] {μ : Measure Ω} {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- The compatible couple of the closed spans of coefficient sums `∑ i, a₀ i ⊗ x i` in
`L^{p₀}(μ; X₀)` and `∑ i, a₁ i ⊗ y i` in `L^{p₁}(μ; X₁)`, for a compatible couple `(X₀, X₁)`. Both
are embedded into `L¹ + L^∞` of the normed sum `X₀ + X₁`. -/
def firstChaosCouple (C : CompatibleCouple 𝕜 X₀ X₁ V) (a₀ : ι₀ → Lp 𝕜 p₀ μ)
    (a₁ : ι₁ → Lp 𝕜 p₁ μ) :
    CompatibleCouple 𝕜 (firstChaos a₀ X₀) (firstChaos a₁ X₁) (L1AddLinfty 𝕜 C.SumSpace μ) where
  embed₀ := L1AddLinfty.ofLp.comp ((C.fstToSum.compLpL p₀ μ).comp (firstChaos a₀ X₀).subtypeL)
  embed₁ := L1AddLinfty.ofLp.comp ((C.sndToSum.compLpL p₁ μ).comp (firstChaos a₁ X₁).subtypeL)
  embed₀_injective := L1AddLinfty.ofLp_injective.comp
    ((C.fstToSum.compLp_injective C.fstToSum_injective).comp Subtype.val_injective)
  embed₁_injective := L1AddLinfty.ofLp_injective.comp
    ((C.sndToSum.compLp_injective C.sndToSum_injective).comp Subtype.val_injective)

variable (C : CompatibleCouple 𝕜 X₀ X₁ V)

section Basic

variable {a₀ : ι₀ → Lp 𝕜 p₀ μ} {a₁ : ι₁ → Lp 𝕜 p₁ μ}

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
  rw [firstChaosCouple_embed₀_apply, firstChaosCouple_embed₁_apply,
    ofLp_fstToSum_compLp_eq_ofLp_sndToSum_compLp_iff]

/-- A pair lies in the intersection of the two spans exactly when its components agree almost
everywhere in the ambient space of `(X₀, X₁)`. -/
theorem mem_firstChaosCouple_inter_iff {x : firstChaos a₀ X₀ × firstChaos a₁ X₁} :
    x ∈ (C.firstChaosCouple a₀ a₁).inter ↔
      ∀ᵐ ω ∂μ, C.embed₀ ((x.1 : Lp X₀ p₀ μ) ω) = C.embed₁ ((x.2 : Lp X₁ p₁ μ) ω) := by
  rw [mem_inter_iff, firstChaosCouple_embed₀_eq_embed₁_iff]

variable (a₀) in
/-- The inclusions of the two closed spans into the endpoints of the Bochner couple are compatible,
so they induce maps of intersections, of sums and of interpolation spaces. -/
theorem fstToSum_subtypeL_eq_sndToSum_inclusionL
    (h : firstChaos a₁ X₁ ≤ bochnerUpperEndpoint 𝕜 X₁ p₁ μ)
    (x : (C.firstChaosCouple a₀ a₁).inter) :
    (C.bochnerCouple p₀ p₁ μ).fstToSum
        ((firstChaos a₀ X₀).subtypeL ((C.firstChaosCouple a₀ a₁).interFst x)) =
      (C.bochnerCouple p₀ p₁ μ).sndToSum
        (Submodule.inclusionL h ((C.firstChaosCouple a₀ a₁).interSnd x)) :=
  fstToSum_interFst_eq_sndToSum_interSnd_of_embed_eq _ _ LinearMap.id (fun _ ↦ by simp)
    (fun _ ↦ by simp) x

/-- Replacing a coordinate by an almost everywhere equal representative at another exponent
preserves the ambient image of the corresponding elementary tensor in the first span. -/
theorem sumSpaceEmbed_fstToSum_chaosTerm {p : ℝ≥0∞} [Fact (1 ≤ p)] {c : Lp 𝕜 p μ}
    (i : ι₀) (hc : c =ᵐ[μ] a₀ i) (x : X₀) :
    (C.firstChaosCouple a₀ a₁).sumSpaceEmbed
        ((C.firstChaosCouple a₀ a₁).fstToSum (chaosTerm a₀ i x)) =
      L1AddLinfty.ofLp ((toSpanSingleton 𝕜 (C.fstToSum x)).compLp c) := by
  rw [sumSpaceEmbed_fstToSum, firstChaosCouple_embed₀_apply, coe_chaosTerm,
    compLp_compLp, comp_toSpanSingleton, L1AddLinfty.ofLp_eq_ofLp_iff]
  filter_upwards [hc, coeFn_compLp (toSpanSingleton 𝕜 (C.fstToSum x)) (a₀ i),
    coeFn_compLp (toSpanSingleton 𝕜 (C.fstToSum x)) c] with ω h h₀ h₁
  rw [h₀, h₁, h]

end Basic

section Matching

variable {a₀ : ι → Lp 𝕜 p₀ μ} {a₁ : ι → Lp 𝕜 p₁ μ}
  (i : ι) (ha : a₀ i =ᵐ[μ] a₁ i)

include ha in
/-- If the coordinates agree almost everywhere at `i`, `a₀ i ⊗ w` and `a₁ i ⊗ w` are the same
element of the sum of the two spans when `w ∈ X₀ ∩ X₁`. -/
theorem firstChaosCouple_fstToSum_chaosTerm_interFst (w : C.inter) :
    (C.firstChaosCouple a₀ a₁).fstToSum (chaosTerm a₀ i (C.interFst w)) =
      (C.firstChaosCouple a₀ a₁).sndToSum (chaosTerm a₁ i (C.interSnd w)) := by
  rw [fstToSum_eq_sndToSum_iff, firstChaosCouple_embed₀_eq_embed₁_iff, coe_chaosTerm, coe_chaosTerm]
  filter_upwards [ha, (toSpanSingleton 𝕜 (C.interFst w)).coeFn_compLp (a₀ i),
    (toSpanSingleton 𝕜 (C.interSnd w)).coeFn_compLp (a₁ i)] with ω h h₀ h₁
  rw [h₀, h₁, h, toSpanSingleton_apply, toSpanSingleton_apply, map_smul, map_smul,
    C.embed₀_interFst]

/-- The elementary tensor `w ↦ a i ⊗ w` from `X₀ ∩ X₁` into the intersection of the two spans, for
coordinates that agree almost everywhere at `i`. -/
def chaosTermInter : C.inter →L[𝕜] (C.firstChaosCouple a₀ a₁).inter :=
  C.interMap (chaosTerm a₀ i) (chaosTerm a₁ i) (C.firstChaosCouple_fstToSum_chaosTerm_interFst i ha)

@[simp]
theorem coe_chaosTermInter_fst (w : C.inter) :
    (C.chaosTermInter i ha w).val.1 = chaosTerm a₀ i w.val.1 := by
  simp [chaosTermInter]

@[simp]
theorem coe_chaosTermInter_snd (w : C.inter) :
    (C.chaosTermInter i ha w).val.2 = chaosTerm a₁ i w.val.2 := by
  simp [chaosTermInter]

end Matching

end CompatibleCouple

end TauCeti
