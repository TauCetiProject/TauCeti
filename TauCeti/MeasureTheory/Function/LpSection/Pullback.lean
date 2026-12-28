/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import TauCeti.MeasureTheory.Function.LpSection.BundleMap
public import TauCeti.Topology.VectorBundle.BundleMap.Pullback

/-!
# `Lᵖ` sections of a pullback bundle

Let `E → M` be a vector bundle over `𝕜 = ℝ` or `ℂ` whose fibres carry norms varying continuously
over the total space, and let `f : N → M` be a continuous map that is measure preserving from `ν`
to `μ`. Composition with `f` sends a section `s` of `E` to the section `y ↦ s (f y)` of the
pullback bundle `f *ᵖ E`, whose fibre at `y` is `E (f y)`, and is a linear isometry
`Lᵖ(E, μ) → Lᵖ(f *ᵖ E, ν)` (`TauCeti.LpSection.pullbackₗᵢ`).

When `f` is moreover a measurable embedding, every section of the pullback bundle is the pullback of
a section of `E`, because `f` is injective, and the pulled-back section is measurable exactly when
the original one is (`TauCeti.aestronglyMeasurableSection_pullback_iff`). Pullback is then a linear
isometric equivalence `Lᵖ(E, μ) ≃ₗᵢ Lᵖ(f *ᵖ E, ν)` (`TauCeti.LpSection.pullbackEquiv`).

The main case is the inclusion of a measurable subset `U` of the base. The restriction `E|_U` is the
pullback of `E` along `Subtype.val : U → M`, its natural measure is `μ.comap Subtype.val`, and

`Lᵖ(E|_U, μ.comap Subtype.val) ≃ₗᵢ Lᵖ(E, μ.restrict U)`

(`TauCeti.LpSection.subtypeEquiv`). So the sections over the subspace `U` and the sections over `M`
that only matter on `U` form the same space. For `p = 2` this is a unitary operator.

## Main definitions

* `TauCeti.LpSection.pullbackₗᵢ`: pullback along a continuous measure-preserving map.
* `TauCeti.LpSection.pullbackEquiv`: pullback along a continuous measure-preserving measurable
  embedding, as a linear isometric equivalence.
* `TauCeti.LpSection.subtypeEquiv`: the identification
  `Lᵖ(E|_U, μ.comap Subtype.val) ≃ₗᵢ Lᵖ(E, μ.restrict U)`.

## References

* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 3rd ed., §10.2.3, for the `L²` spaces
  of sections.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti

/-- Every section of the pullback of a family of nonempty types along an injective map is the
pullback of a section. -/
private theorem exists_section_comp_eq {M N : Type*} {E : M → Type*} [∀ x, Nonempty (E x)]
    {f : N → M} (hf : Function.Injective f) (t : ∀ y, E (f y)) :
    ∃ s : ∀ x, E x, ∀ y, s (f y) = t y := by
  have h (x : M) : ∃ v : E x, ∀ (y : N) (hy : f y = x), v = (hy ▸ t y : E x) := by
    by_cases hx : ∃ y, f y = x
    · obtain ⟨y, rfl⟩ := hx
      refine ⟨t y, fun y' hy' ↦ ?_⟩
      obtain rfl := hf hy'
      rfl
    · exact ⟨Classical.arbitrary _, fun y hy ↦ (hx ⟨y, hy⟩).elim⟩
  choose s hs using h
  exact ⟨s, fun y ↦ hs (f y) y rfl⟩

variable {𝕜 M N F : Type*} [RCLike 𝕜] [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-! ### Measurability of pulled-back sections -/

section Measurable

variable [MeasurableSpace M] [MeasurableSpace N] [OpensMeasurableSpace M]
  {μ : Measure M} {ν : Measure N}

/-- The pullback `y ↦ s (f y)` of a section `s` along a continuous measure-preserving measurable
embedding is a.e.-strongly measurable exactly when `s` is. -/
theorem aestronglyMeasurableSection_pullback_iff (f : C(N, M)) (hf : MeasurableEmbedding f)
    (hψ : MeasurePreserving f ν μ) {s : ∀ x, E x} :
    AEStronglyMeasurableSection 𝕜 F (E := (f : N → M) *ᵖ E) ν (fun y ↦ s (f y)) ↔
      AEStronglyMeasurableSection 𝕜 F μ s := by
  -- The atlas charts of the pullback bundle are the pullbacks of the atlas charts `e` of `E`, and
  -- the coordinates of the pulled-back section in the pullback of `e` are the coordinates of `s`
  -- in `e`, composed with `f`.
  have key (e : Trivialization F (π F E)) [MemTrivializationAtlas e] :
      AEStronglyMeasurable (fun y ↦ (e.pullback f).continuousLinearMapAt 𝕜 y (s (f y)))
          (ν.restrict (e.pullback f).baseSet) ↔
        AEStronglyMeasurable (fun x ↦ e.continuousLinearMapAt 𝕜 x (s x))
          (μ.restrict e.baseSet) := by
    rw [Trivialization.pullback_baseSet,
      ← (hψ.restrict_preimage e.open_baseSet.measurableSet).aestronglyMeasurable_comp_iff hf]
    exact aestronglyMeasurable_congr (.of_forall fun y ↦
      DFunLike.congr_fun (e.continuousLinearMapAt_pullback (𝕜 := 𝕜) f y) (s (f y)))
  refine ⟨fun h ↦ .mk fun e _ ↦
    (key e).1 (h.aestronglyMeasurable_continuousLinearMapAt (e.pullback f)), fun h ↦ .mk ?_⟩
  intro e' he'
  obtain ⟨e, he, rfl⟩ := he'.out
  exact (key e).2 (h.aestronglyMeasurable_continuousLinearMapAt e)

end Measurable

/-! ### Pullback of `Lᵖ` sections -/

namespace LpSection

variable [MeasurableSpace M] [MeasurableSpace N] {μ : Measure M} {ν : Measure N}
  [OpensMeasurableSpace M] [SecondCountableTopology M]
  [OpensMeasurableSpace N] [SecondCountableTopology N] [ContinuousFiberNorm F E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (𝕜 F E p) in
/-- **Pullback of `Lᵖ` sections** along a continuous map `f` that is measure preserving from `ν` to
`μ`: the linear isometry `s ↦ (y ↦ s (f y))` from `Lᵖ(E, μ)` to `Lᵖ(f *ᵖ E, ν)`. -/
def pullbackₗᵢ (f : C(N, M)) (hψ : MeasurePreserving f ν μ) :
    LpSection 𝕜 F E p μ →ₗᵢ[𝕜] LpSection 𝕜 F ((f : N → M) *ᵖ E) p ν :=
  compBundleMapₗᵢ p hψ (fun y ↦ Pullback.fiberₗᵢ (E := E) 𝕜 f y)
    (isContinuousBundleMap_pullback 𝕜 F E f)

/-- The pullback of `g` along `f` agrees almost everywhere with `y ↦ g (f y)`. -/
theorem coeFn_pullbackₗᵢ (f : C(N, M)) (hψ : MeasurePreserving f ν μ)
    (g : LpSection 𝕜 F E p μ) : ∀ᵐ y ∂ν, pullbackₗᵢ 𝕜 F E p f hψ g y = g (f y) :=
  (coeFn_compBundleMapₗᵢ hψ (isContinuousBundleMap_pullback 𝕜 F E f) g).mono fun y hy ↦
    hy.trans (Pullback.fiberₗᵢ_apply 𝕜 f y _)

/-- Pullback along a continuous measure-preserving measurable embedding is surjective on `Lᵖ`
sections. -/
theorem pullbackₗᵢ_surjective (f : C(N, M)) (hf : MeasurableEmbedding f)
    (hψ : MeasurePreserving f ν μ) : Function.Surjective (pullbackₗᵢ 𝕜 F E p f hψ) := by
  intro t
  obtain ⟨s, hs⟩ := exists_section_comp_eq (E := E) hf.injective fun y ↦ t y
  have hsm : AEStronglyMeasurableSection 𝕜 F μ s :=
    (aestronglyMeasurableSection_pullback_iff f hf hψ).1
      (t.aestronglyMeasurableSection.congr (.of_forall fun y ↦ (hs y).symm))
  have hsp : MemLp (fun x ↦ ‖s x‖) p μ := by
    rw [← hψ.map_eq, hf.memLp_map_measure_iff]
    -- The norm of the fibre of the pullback bundle at `y` is that of `E (f y)`.
    exact t.memLp_norm.ae_eq (.of_forall fun y ↦ (congrArg norm (hs y)).symm)
  refine ⟨mk s hsm hsp, ext _ _ ?_⟩
  filter_upwards [coeFn_pullbackₗᵢ f hψ (mk s hsm hsp),
    hψ.quasiMeasurePreserving.ae (coeFn_mk hsm hsp)] with y h₁ h₂
  exact h₁.trans (h₂.trans (hs y))

variable (𝕜 F E p) in
/-- **`Lᵖ` sections of a pullback bundle.** Pullback along a continuous measurable embedding `f`
that is measure preserving from `ν` to `μ` is a linear isometric equivalence
`Lᵖ(E, μ) ≃ₗᵢ Lᵖ(f *ᵖ E, ν)`. -/
def pullbackEquiv (f : C(N, M)) (hf : MeasurableEmbedding f) (hψ : MeasurePreserving f ν μ) :
    LpSection 𝕜 F E p μ ≃ₗᵢ[𝕜] LpSection 𝕜 F ((f : N → M) *ᵖ E) p ν :=
  .ofSurjective (pullbackₗᵢ 𝕜 F E p f hψ) (pullbackₗᵢ_surjective f hf hψ)

/-- The isometric equivalence `TauCeti.LpSection.pullbackEquiv` is pullback. -/
@[simp]
theorem coe_pullbackEquiv (f : C(N, M)) (hf : MeasurableEmbedding f)
    (hψ : MeasurePreserving f ν μ) :
    ⇑(pullbackEquiv 𝕜 F E p f hf hψ) = pullbackₗᵢ 𝕜 F E p f hψ :=
  LinearIsometryEquiv.coe_ofSurjective _ _

/-- The section of `E` corresponding to a section `t` of the pullback bundle takes the value `t y`
at `f y`, for almost every `y`. -/
theorem coeFn_pullbackEquiv_symm (f : C(N, M)) (hf : MeasurableEmbedding f)
    (hψ : MeasurePreserving f ν μ) (t : LpSection 𝕜 F ((f : N → M) *ᵖ E) p ν) :
    ∀ᵐ y ∂ν, (pullbackEquiv 𝕜 F E p f hf hψ).symm t (f y) = t y := by
  have h := coeFn_pullbackₗᵢ f hψ ((pullbackEquiv 𝕜 F E p f hf hψ).symm t)
  rw [← coe_pullbackEquiv f hf hψ, LinearIsometryEquiv.apply_symm_apply] at h
  exact h.mono fun y hy ↦ hy.symm

/-! ### Restriction of the bundle to a measurable subset -/

variable {U : Set M}

variable (𝕜 F E p) in
/-- **`Lᵖ` sections over a measurable subset.** For a measurable subset `U` of the base, the `Lᵖ`
sections of the restriction `E|_U`, the pullback of `E` along the inclusion of `U`, for the measure
`μ.comap Subtype.val` on the subspace `U`, are the `Lᵖ` sections of `E` for the restricted measure
`μ.restrict U`. For `p = 2` this is a unitary operator. -/
def subtypeEquiv (μ : Measure M) (hU : MeasurableSet U) :
    LpSection 𝕜 F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ E) p
        (μ.comap Subtype.val) ≃ₗᵢ[𝕜]
      LpSection 𝕜 F E p (μ.restrict U) :=
  (pullbackEquiv 𝕜 F E p (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M))
    (MeasurableEmbedding.subtypeVal hU) (measurePreserving_subtypeVal hU)).symm

/-- The section over `M` corresponding to a section `t` of `E|_U` agrees with `t` at almost every
point of `U`. -/
theorem coeFn_subtypeEquiv (hU : MeasurableSet U)
    (t : LpSection 𝕜 F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ E) p
      (μ.comap Subtype.val)) :
    ∀ᵐ x : U ∂μ.comap Subtype.val, subtypeEquiv 𝕜 F E p μ hU t x = t x :=
  coeFn_pullbackEquiv_symm (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M))
    (MeasurableEmbedding.subtypeVal hU) (measurePreserving_subtypeVal hU) t

/-- The section of `E|_U` corresponding to a section `g` over `M` for the measure `μ.restrict U` is
the restriction of `g` to the points of `U`, almost everywhere. -/
theorem coeFn_subtypeEquiv_symm (hU : MeasurableSet U) (g : LpSection 𝕜 F E p (μ.restrict U)) :
    ∀ᵐ x : U ∂μ.comap Subtype.val, (subtypeEquiv 𝕜 F E p μ hU).symm g x = g x := by
  rw [subtypeEquiv, LinearIsometryEquiv.symm_symm, coe_pullbackEquiv]
  exact coeFn_pullbackₗᵢ (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M))
    (measurePreserving_subtypeVal hU) g

end LpSection

end TauCeti
