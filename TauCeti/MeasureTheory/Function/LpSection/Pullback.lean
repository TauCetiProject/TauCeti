/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import TauCeti.MeasureTheory.Function.LpSection.BundleMap
public import TauCeti.MeasureTheory.Function.LpSection.Measurable.Pullback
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

variable {𝕜 M N F : Type*} [RCLike 𝕜] [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]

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
    ((isContinuousBundleMap_pullback 𝕜 F E f).aestronglyMeasurableBundleMap hψ.aemeasurable)

/-- The pullback of `g` along `f` agrees almost everywhere with `y ↦ g (f y)`. -/
theorem coeFn_pullbackₗᵢ (f : C(N, M)) (hψ : MeasurePreserving f ν μ)
    (g : LpSection 𝕜 F E p μ) : ∀ᵐ y ∂ν, pullbackₗᵢ 𝕜 F E p f hψ g y = g (f y) :=
  (coeFn_compBundleMapₗᵢ hψ ((isContinuousBundleMap_pullback 𝕜 F E f).aestronglyMeasurableBundleMap
    hψ.aemeasurable) g).mono fun y hy ↦ hy.trans (Pullback.fiberₗᵢ_apply 𝕜 f y _)

/-- The pullback of the class of a section `s` along `f` is the class of `y ↦ s (f y)`. -/
@[simp]
theorem pullbackₗᵢ_mk (f : C(N, M)) (hψ : MeasurePreserving f ν μ) {s : ∀ x, E x}
    (hs : AEStronglyMeasurableSection 𝕜 F μ s) (hsp : MemLp (fun x ↦ ‖s x‖) p μ) :
    pullbackₗᵢ 𝕜 F E p f hψ (mk s hs hsp) =
      mk (E := (f : N → M) *ᵖ E) (fun y ↦ s (f y)) (hs.pullback f hψ.quasiMeasurePreserving)
        (hsp.comp_measurePreserving hψ) := by
  refine ext _ _ ?_
  filter_upwards [coeFn_pullbackₗᵢ f hψ (mk s hs hsp),
    hψ.quasiMeasurePreserving.ae (coeFn_mk hs hsp),
    coeFn_mk (E := (f : N → M) *ᵖ E) (hs.pullback f hψ.quasiMeasurePreserving)
      (hsp.comp_measurePreserving hψ)] with y h₁ h₂ h₃
  -- `h₂` is an equality in `E (f y)`, which is the fibre of the pullback bundle at `y` only after
  -- unfolding, so `rw` cannot be used here.
  exact h₁.trans (h₂.trans h₃.symm)

/-- Pullback along a continuous measure-preserving measurable embedding is surjective on `Lᵖ`
sections. -/
theorem pullbackₗᵢ_surjective (f : C(N, M)) (hf : MeasurableEmbedding f)
    (hψ : MeasurePreserving f ν μ) : Function.Surjective (pullbackₗᵢ 𝕜 F E p f hψ) := by
  intro t
  obtain ⟨s, hst⟩ := sectionPullback_surjective (E := E) hf.injective t
  have hs (y : N) : s (f y) = t y := (sectionPullback_apply f s y).symm.trans (congrFun hst y)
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
  -- As in `pullbackₗᵢ_mk`, the fibres agree only after unfolding.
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

/-- The section of `E|_U` corresponding to the class of a section `s` over `M` for the measure
`μ.restrict U` is the class of the restriction of `s` to the points of `U`.

This is not a `simp` lemma, because `simp` unfolds the coercion of the bundled inclusion `C(U, M)`
in the type of the left-hand side. -/
theorem subtypeEquiv_symm_mk (hU : MeasurableSet U) {s : ∀ x, E x}
    (hs : AEStronglyMeasurableSection 𝕜 F (μ.restrict U) s)
    (hsp : MemLp (fun x ↦ ‖s x‖) p (μ.restrict U)) :
    (subtypeEquiv 𝕜 F E p μ hU).symm (mk s hs hsp) =
      mk (E := (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ E) (fun x ↦ s x)
        (hs.pullback ⟨Subtype.val, continuous_subtypeVal⟩
          (measurePreserving_subtypeVal hU).quasiMeasurePreserving)
        (hsp.comp_measurePreserving (measurePreserving_subtypeVal hU)) := by
  rw [subtypeEquiv, LinearIsometryEquiv.symm_symm, coe_pullbackEquiv]
  exact pullbackₗᵢ_mk (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M))
    (measurePreserving_subtypeVal hU) hs hsp

end LpSection

end TauCeti
