/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
public import TauCeti.Analysis.Calculus.TangentCone.Chart
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import TauCeti.Analysis.Calculus.TangentCone.LevelSet

/-!
# Transverse intersections of flattened sets

Let `S₁` and `S₂` be subsets of a Banach space which are flattened, near a common point `y`, onto
closed linear subspaces by charts with invertible strict derivatives at `y`. They meet
**transversally** at `y` when their tangent spaces at `y` span the whole space. The tangent spaces
are taken intrinsically, as the spans of Mathlib's tangent cones `tangentConeAt`; by
`TauCeti.IsSliceChart.span_tangentConeAt_eq_comap` this agrees with the tangent space read off
either chart.

Over any nontrivially normed field, with no complementation hypothesis on the model subspaces or
their intersection, the tangent cone of `S₁ ∩ S₂` at `y` already equals the intersection of the
two tangent spaces. Passing to the quotient spaces `Eᵢ ⧸ Lᵢ` turns the slice charts into a map with
surjective strict derivative at `y`, to which Lyusternik's theorem
(`HasStrictFDerivAt.tangentConeAt_preimage_singleton`) applies directly. The same holds for the cut
of a flattened set by a level set `g⁻¹ {0}` through `y` of a map `g` with surjective strict
derivative `g'` at `y`, when the tangent space of the flattened set and `ker g'` span the whole
space.

Over `ℝ` or `ℂ`, when the charts are `C^n` near `y` (`n ≠ 0`) with inverses differentiable at the
images of `y`, and the intersection of the tangent spaces is complemented, a `C^n` chart with `C^n`
inverse flattens `S₁ ∩ S₂` near `y` onto that intersection. The model subspaces need only be closed.
The same holds for the cut by a level set of a map `g` that is `C^n` near `y`. In finite dimensions
every subspace is closed and complemented, and the dimension of the intersection is
`dim T₁ + dim T₂ - dim E`.

## Main results

* `TauCeti.tangentConeAt_inter_preimage_zero` and its span form
  `TauCeti.span_tangentConeAt_inter_preimage_zero`: the tangent cone of the cut of a flattened set
  by a transverse regular level set is the intersection of its tangent space with `ker g'`.
* `TauCeti.tangentConeAt_inter_of_span_tangentConeAt_sup_eq_top` and its span form
  `TauCeti.span_tangentConeAt_inter_of_span_tangentConeAt_sup_eq_top`: the tangent cone of a
  transverse intersection of flattened sets is the intersection of their tangent spaces.
* `TauCeti.exists_isSliceChart_inter_of_span_tangentConeAt_sup_eq_top` and
  `TauCeti.exists_isSliceChart_inter_preimage_zero`: `C^n` flattening charts for a transverse
  intersection and for a transverse regular-level cut, when the intersection of the tangent spaces
  is complemented.

## References

* V. Guillemin and A. Pollack, *Differential Topology*, Prentice-Hall, 1974, Chapter 1, §5.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace TauCeti

section TangentCone

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **The normal equation of a flattened set.** Let a chart `e₁` with invertible strict derivative
`A₁` at a point `y ∈ S` of its source flatten `S` onto the closed subspace `L`. On the source of
`e₁` the set `S` is the zero set of `z ↦ L.mkQL (e₁ z)`, whose strict derivative at `y` is onto the
Banach space `E' ⧸ L`, with kernel the tangent space of `S` at `y`. -/
private theorem mkQL_comp_chart_spec {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {S : Set E} {L : Submodule 𝕜 E'} [hL : IsClosed (L : Set E')]
    {e₁ : OpenPartialHomeomorph E E'} {y : E} {A₁ : E ≃L[𝕜] E'}
    (h₁ : IsSliceChart e₁ (L : Set E') S) (hy₁ : y ∈ e₁.source) (hyS : y ∈ S)
    (hA₁ : HasStrictFDerivAt e₁ (A₁ : E →L[𝕜] E') y) :
    CompleteSpace (E' ⧸ L) ∧
      HasStrictFDerivAt (fun z ↦ L.mkQL (e₁ z)) (L.mkQL.comp (A₁ : E →L[𝕜] E')) y ∧
      (L.mkQL.comp (A₁ : E →L[𝕜] E')).range = ⊤ ∧
      (L.mkQL.comp (A₁ : E →L[𝕜] E')).ker = Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ∧
      ∀ z ∈ e₁.source, L.mkQL (e₁ z) = 0 ↔ z ∈ S := by
  have : CompleteSpace E' :=
    (completeSpace_congr (e := A₁.toEquiv) A₁.isUniformEmbedding).1 inferInstance
  exact ⟨inferInstance, L.mkQL.hasStrictFDerivAt.comp y hA₁,
    LinearMap.range_eq_top.2 (L.mkQ_surjective.comp A₁.surjective),
    h₁.ker_comp_eq_span_tangentConeAt hL hy₁ hyS hA₁.hasFDerivAt (Submodule.ker_mkQ L),
    fun z hz ↦ h₁.map_apply_eq_zero_iff (Submodule.ker_mkQ L) hz⟩

omit [CompleteSpace F] in
/-- **The combined normal equation of a transverse regular-level cut.** In the situation of
`mkQL_comp_chart_spec`, let `g` have surjective strict derivative `g'` at `y`, whose kernel spans
`E` together with the tangent space of `S`. On the source of `e₁` the cut `S ∩ g⁻¹ {0}` is the zero
set of `z ↦ (L.mkQL (e₁ z), g z)`, whose strict derivative at `y` is surjective, with kernel the
intersection of the tangent space of `S` with `ker g'`. -/
private theorem mkQL_comp_chart_prod_spec {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {S : Set E} {L : Submodule 𝕜 E'} [IsClosed (L : Set E')]
    {e₁ : OpenPartialHomeomorph E E'} {y : E} {A₁ : E ≃L[𝕜] E'}
    (h₁ : IsSliceChart e₁ (L : Set E') S) (hy₁ : y ∈ e₁.source) (hyS : y ∈ S)
    (hA₁ : HasStrictFDerivAt e₁ (A₁ : E →L[𝕜] E') y)
    {g : E → F} {g' : E →L[𝕜] F} (hg : HasStrictFDerivAt g g' y) (hg' : g'.range = ⊤)
    (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊔ g'.ker = ⊤) :
    HasStrictFDerivAt (fun z ↦ (L.mkQL (e₁ z), g z))
        ((L.mkQL.comp (A₁ : E →L[𝕜] E')).prod g') y ∧
      ((L.mkQL.comp (A₁ : E →L[𝕜] E')).prod g').range = ⊤ ∧
      ((L.mkQL.comp (A₁ : E →L[𝕜] E')).prod g').ker =
        Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊓ g'.ker ∧
      ∀ z ∈ e₁.source, (L.mkQL (e₁ z), g z) = 0 ↔ z ∈ S ∩ g ⁻¹' {0} := by
  obtain ⟨-, hq, hsurj, hker, hzero⟩ := mkQL_comp_chart_spec h₁ hy₁ hyS hA₁
  refine ⟨hq.prodMk hg, ?_, ?_, fun z hz ↦ ?_⟩
  · rw [ContinuousLinearMap.range_prod_eq (by rw [hker]; exact htr), hsurj, hg',
      Submodule.prod_top]
  · rw [ContinuousLinearMap.ker_prod, hker]
  · rw [Prod.mk_eq_zero, hzero z hz, mem_inter_iff, mem_preimage, mem_singleton_iff]

/-- The tangent cone of a transverse regular-level cut in a Banach space. Let a chart with
invertible strict derivative at `y ∈ S` flatten `S` onto a closed subspace, and let `g` have
surjective strict derivative `g'` at `y`, with `g y = 0`. If the tangent space of `S` at `y` and
`ker g'` span the whole space, then the tangent cone of `S ∩ g⁻¹ {0}` at `y` is their intersection.
No subspace is assumed to be complemented. -/
theorem tangentConeAt_inter_preimage_zero {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {S : Set E} {L : Submodule 𝕜 E'} {e₁ : OpenPartialHomeomorph E E'} {y : E} {A₁ : E ≃L[𝕜] E'}
    (h₁ : IsSliceChart e₁ (L : Set E') S) (hL : IsClosed (L : Set E')) (hy₁ : y ∈ e₁.source)
    (hyS : y ∈ S) (hA₁ : HasStrictFDerivAt e₁ (A₁ : E →L[𝕜] E') y)
    {g : E → F} {g' : E →L[𝕜] F} (hg : HasStrictFDerivAt g g' y) (hg' : g'.range = ⊤)
    (hgy : g y = 0) (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊔ g'.ker = ⊤) :
    tangentConeAt 𝕜 (S ∩ g ⁻¹' {0}) y =
      ((Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊓ g'.ker : Submodule 𝕜 E) : Set E) := by
  have : IsClosed (L : Set E') := hL
  obtain ⟨_, -⟩ := mkQL_comp_chart_spec h₁ hy₁ hyS hA₁
  obtain ⟨hΦ, hrange, hker, hzero⟩ := mkQL_comp_chart_prod_spec h₁ hy₁ hyS hA₁ hg hg' htr
  have hcone := hΦ.tangentConeAt_preimage_singleton hrange
  rw [(hzero y hy₁).2 ⟨hyS, hgy⟩, hker] at hcone
  rw [← hcone]
  refine tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEqSet.2 ?_)
  filter_upwards [e₁.open_source.mem_nhds hy₁] with z hz
  exact (hzero z hz).symm

/-- The tangent space of a transverse regular-level cut in a Banach space. Let a chart with
invertible strict derivative at `y` flatten `S` onto a closed subspace, and let `g` have surjective
strict derivative `g'` at `y`, with `g y = 0`. If the tangent space of `S` at `y` and `ker g'` span
the whole space, then the tangent space of `S ∩ g⁻¹ {0}` at `y`, expressed as the span of its
tangent cone, is their intersection. No subspace is assumed to be complemented. -/
theorem span_tangentConeAt_inter_preimage_zero {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {S : Set E} {L : Submodule 𝕜 E'} {e₁ : OpenPartialHomeomorph E E'} {y : E}
    {A₁ : E ≃L[𝕜] E'} (h₁ : IsSliceChart e₁ (L : Set E') S) (hL : IsClosed (L : Set E'))
    (hy₁ : y ∈ e₁.source) (hA₁ : HasStrictFDerivAt e₁ (A₁ : E →L[𝕜] E') y)
    {g : E → F} {g' : E →L[𝕜] F} (hg : HasStrictFDerivAt g g' y) (hg' : g'.range = ⊤)
    (hgy : g y = 0) (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊔ g'.ker = ⊤) :
    Submodule.span 𝕜 (tangentConeAt 𝕜 (S ∩ g ⁻¹' {0}) y) =
      Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊓ g'.ker := by
  by_cases hyS : y ∈ S
  · rw [tangentConeAt_inter_preimage_zero h₁ hL hy₁ hyS hA₁ hg hg' hgy htr, Submodule.span_eq]
  have h0 := h₁.tangentConeAt_eq_empty hL hy₁ hyS
  rw [h0, Set.eq_empty_of_subset_empty ((tangentConeAt_mono Set.inter_subset_left).trans h0.le)]
  simp

/-- The tangent cone of a transverse intersection in a Banach space. Let charts with invertible
strict derivatives at a common point `y ∈ S₁ ∩ S₂` flatten `S₁` and `S₂` onto closed subspaces. If
the tangent spaces of `S₁` and `S₂` at `y` span the whole space, then the tangent cone of `S₁ ∩ S₂`
at `y` is their intersection. No subspace is assumed to be complemented. -/
theorem tangentConeAt_inter_of_span_tangentConeAt_sup_eq_top {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    {S₁ S₂ : Set E} {L₁ : Submodule 𝕜 E₁} {L₂ : Submodule 𝕜 E₂}
    {e₁ : OpenPartialHomeomorph E E₁} {e₂ : OpenPartialHomeomorph E E₂} {y : E}
    {A₁ : E ≃L[𝕜] E₁} {A₂ : E ≃L[𝕜] E₂}
    (h₁ : IsSliceChart e₁ (L₁ : Set E₁) S₁) (h₂ : IsSliceChart e₂ (L₂ : Set E₂) S₂)
    (hL₁ : IsClosed (L₁ : Set E₁)) (hL₂ : IsClosed (L₂ : Set E₂))
    (hy₁ : y ∈ e₁.source) (hy₂ : y ∈ e₂.source) (hyS₁ : y ∈ S₁) (hyS₂ : y ∈ S₂)
    (hA₁ : HasStrictFDerivAt e₁ (A₁ : E →L[𝕜] E₁) y)
    (hA₂ : HasStrictFDerivAt e₂ (A₂ : E →L[𝕜] E₂) y)
    (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) ⊔
      Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y) = ⊤) :
    tangentConeAt 𝕜 (S₁ ∩ S₂) y =
      ((Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) ⊓
        Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y) : Submodule 𝕜 E) : Set E) := by
  have : IsClosed (L₂ : Set E₂) := hL₂
  obtain ⟨_, hq, hsurj, hker, hzero⟩ := mkQL_comp_chart_spec h₂ hy₂ hyS₂ hA₂
  rw [← hker] at htr ⊢
  rw [← tangentConeAt_inter_preimage_zero h₁ hL₁ hy₁ hyS₁ hA₁ hq hsurj ((hzero y hy₂).2 hyS₂) htr]
  refine tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEqSet.2 ?_)
  filter_upwards [e₂.open_source.mem_nhds hy₂] with z hz
  exact and_congr_right fun _ ↦ (hzero z hz).symm

/-- **The tangent space of a transverse intersection.** Let charts with invertible strict
derivatives at `y` flatten the subsets `S₁` and `S₂` of a Banach space onto closed subspaces. If the
tangent spaces of `S₁` and `S₂` at `y` span the whole space, then the tangent space of `S₁ ∩ S₂` at
`y`, taken intrinsically as the span of its tangent cone, is their intersection. No subspace is
assumed to be complemented. -/
theorem span_tangentConeAt_inter_of_span_tangentConeAt_sup_eq_top {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    {S₁ S₂ : Set E} {L₁ : Submodule 𝕜 E₁} {L₂ : Submodule 𝕜 E₂}
    {e₁ : OpenPartialHomeomorph E E₁} {e₂ : OpenPartialHomeomorph E E₂} {y : E}
    {A₁ : E ≃L[𝕜] E₁} {A₂ : E ≃L[𝕜] E₂}
    (h₁ : IsSliceChart e₁ (L₁ : Set E₁) S₁) (h₂ : IsSliceChart e₂ (L₂ : Set E₂) S₂)
    (hL₁ : IsClosed (L₁ : Set E₁)) (hL₂ : IsClosed (L₂ : Set E₂))
    (hy₁ : y ∈ e₁.source) (hy₂ : y ∈ e₂.source)
    (hA₁ : HasStrictFDerivAt e₁ (A₁ : E →L[𝕜] E₁) y)
    (hA₂ : HasStrictFDerivAt e₂ (A₂ : E →L[𝕜] E₂) y)
    (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) ⊔
      Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y) = ⊤) :
    Submodule.span 𝕜 (tangentConeAt 𝕜 (S₁ ∩ S₂) y) =
      Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) ⊓ Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y) := by
  by_cases hyS₁ : y ∈ S₁
  swap
  · have h0 := h₁.tangentConeAt_eq_empty hL₁ hy₁ hyS₁
    rw [h0, Set.eq_empty_of_subset_empty ((tangentConeAt_mono inter_subset_left).trans h0.le)]
    simp
  by_cases hyS₂ : y ∈ S₂
  swap
  · have h0 := h₂.tangentConeAt_eq_empty hL₂ hy₂ hyS₂
    rw [h0, Set.eq_empty_of_subset_empty ((tangentConeAt_mono inter_subset_right).trans h0.le)]
    simp
  rw [tangentConeAt_inter_of_span_tangentConeAt_sup_eq_top h₁ h₂ hL₁ hL₂ hy₁ hy₂ hyS₁ hyS₂
    hA₁ hA₂ htr, Submodule.span_eq]

end TangentCone

section SliceChart

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

omit [CompleteSpace E] in
/-- At a point of the chart's source outside `S`, the intersection `S ∩ T` is flattened onto the
zero subspace near that point by a `C^n` chart with `C^n` inverse. -/
private theorem exists_isSliceChart_inter_of_notMem {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {n : ℕ∞ω} {S T : Set E} {L : Submodule 𝕜 E'}
    {e : OpenPartialHomeomorph E E'} {y : E} (A : E ≃L[𝕜] E') (h : IsSliceChart e (L : Set E') S)
    (hL : IsClosed (L : Set E')) (hy : y ∈ e.source) (hyS : y ∉ S) :
    ∃ e' : OpenPartialHomeomorph E E, y ∈ e'.source ∧
      (∀ z ∈ e'.source, ContDiffAt 𝕜 n e' z) ∧
      (∀ z ∈ e'.target, ContDiffAt 𝕜 n e'.symm z) ∧
      IsSliceChart e' ((⊥ : Submodule 𝕜 E) : Set E) (S ∩ T) := by
  obtain ⟨U, hU, hdisj⟩ := h.exists_mem_nhds_disjoint hL hy hyS
  have : Nontrivial E := by
    by_contra h'
    rw [not_nontrivial_iff_subsingleton] at h'
    have : Subsingleton E' := A.symm.injective.subsingleton
    exact hyS ((h.mem_iff hy).2 (by rw [Subsingleton.elim (e y) 0]; exact L.zero_mem))
  exact exists_isSliceChart_bot_of_disjoint hU (hdisj.mono_right inter_subset_left)

/-- At a point `y ∈ S`, the combined normal equation of a slice chart of `S` and a transverse level
set of `g` supplies a `C^n` flattening chart for any set `Z` which agrees with `S ∩ g⁻¹ {0}` near
`y`. -/
private theorem exists_isSliceChart_of_eventually_mem_iff {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {n : ℕ∞ω} (hn : n ≠ 0) {S Z : Set E} {L : Submodule 𝕜 E'}
    {e₁ : OpenPartialHomeomorph E E'} {y : E} {A₁ : E ≃L[𝕜] E'}
    (h₁ : IsSliceChart e₁ (L : Set E') S) (hL : IsClosed (L : Set E')) (hy₁ : y ∈ e₁.source)
    (hyS : y ∈ S) (hA₁ : HasStrictFDerivAt e₁ (A₁ : E →L[𝕜] E') y)
    (hc₁ : ∀ᶠ z in 𝓝 y, ContDiffAt 𝕜 n e₁ z)
    {g : E → F} {g' : E →L[𝕜] F} (hg : HasStrictFDerivAt g g' y) (hg' : g'.range = ⊤)
    (hC : ∀ᶠ z in 𝓝 y, ContDiffAt 𝕜 n g z)
    (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊔ g'.ker = ⊤)
    (hI : (Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊓ g'.ker).ClosedComplemented)
    (hZ : ∀ᶠ z in 𝓝 y, z ∈ S ∩ g ⁻¹' {0} ↔ z ∈ Z) :
    ∃ e : OpenPartialHomeomorph E E, y ∈ e.source ∧
      (∀ z ∈ e.source, ContDiffAt 𝕜 n e z) ∧
      (∀ z ∈ e.target, ContDiffAt 𝕜 n e.symm z) ∧
      IsSliceChart e ((Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊓ g'.ker : Submodule 𝕜 E) : Set E)
        Z := by
  have : IsClosed (L : Set E') := hL
  obtain ⟨_, -⟩ := mkQL_comp_chart_spec h₁ hy₁ hyS hA₁
  obtain ⟨hΦ, hrange, hker, hzero⟩ := mkQL_comp_chart_prod_spec h₁ hy₁ hyS hA₁ hg hg' htr
  have hsource := e₁.open_source.mem_nhds hy₁
  have hΦC : ∀ᶠ z in 𝓝 y, ContDiffAt 𝕜 n (fun z ↦ (L.mkQL (e₁ z), g z)) z := by
    filter_upwards [hc₁, hC] with z hz hgz
    exact (L.mkQL.contDiff.contDiffAt.comp z hz).prodMk hgz
  obtain ⟨e, hye, -, hCe, hCs, he⟩ := hΦ.hasFDerivAt.exists_isSliceChart_ker_of_eventually hn hΦC
    hrange (hker ▸ hI) (Q := fun _ ↦ True) (Eventually.of_forall fun _ ↦ trivial)
    (by filter_upwards [hsource, hZ] with z hz hzZ using (hzero z hz).trans hzZ)
  rw [hker] at he
  exact ⟨e, hye, fun z hz ↦ hCe.contDiffAt (e.open_source.mem_nhds hz),
    fun z hz ↦ hCs.contDiffAt (e.open_target.mem_nhds hz), he⟩

/-- **A transverse intersection of embedded submanifolds is an embedded submanifold.** Let
charts `e₁` and `e₂` which are `C^n` near `y` (`n ≠ 0`), with inverses differentiable at the images
of `y`, flatten `S₁` and `S₂` onto closed subspaces. If the tangent spaces of `S₁` and `S₂` at `y`
span the whole space and their intersection is complemented, then a `C^n` chart with `C^n` inverse
flattens `S₁ ∩ S₂` near `y` onto that intersection. -/
theorem exists_isSliceChart_inter_of_span_tangentConeAt_sup_eq_top {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    {n : ℕ∞ω} (hn : n ≠ 0) {S₁ S₂ : Set E} {L₁ : Submodule 𝕜 E₁} {L₂ : Submodule 𝕜 E₂}
    {e₁ : OpenPartialHomeomorph E E₁} {e₂ : OpenPartialHomeomorph E E₂} {y : E}
    (h₁ : IsSliceChart e₁ (L₁ : Set E₁) S₁) (h₂ : IsSliceChart e₂ (L₂ : Set E₂) S₂)
    (hy₁ : y ∈ e₁.source) (hy₂ : y ∈ e₂.source)
    (hc₁ : ∀ᶠ z in 𝓝 y, ContDiffAt 𝕜 n e₁ z) (hc₂ : ∀ᶠ z in 𝓝 y, ContDiffAt 𝕜 n e₂ z)
    (hs₁ : DifferentiableAt 𝕜 e₁.symm (e₁ y)) (hs₂ : DifferentiableAt 𝕜 e₂.symm (e₂ y))
    (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) ⊔
      Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y) = ⊤)
    (hL₁ : IsClosed (L₁ : Set E₁)) (hL₂ : IsClosed (L₂ : Set E₂))
    (hI : (Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) ⊓
      Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y)).ClosedComplemented) :
    ∃ e : OpenPartialHomeomorph E E, y ∈ e.source ∧
      (∀ z ∈ e.source, ContDiffAt 𝕜 n e z) ∧
      (∀ z ∈ e.target, ContDiffAt 𝕜 n e.symm z) ∧
      IsSliceChart e ((Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) ⊓
        Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y) : Submodule 𝕜 E) : Set E) (S₁ ∩ S₂) := by
  obtain ⟨A₁, hA₁⟩ := e₁.exists_hasStrictFDerivAt_of_chart hn hy₁ hc₁.self_of_nhds hs₁
  obtain ⟨A₂, hA₂⟩ := e₂.exists_hasStrictFDerivAt_of_chart hn hy₂ hc₂.self_of_nhds hs₂
  by_cases hyS₁ : y ∈ S₁
  swap
  · -- Near `y` the set `S₁` is empty, so the target subspace is zero.
    rw [h₁.tangentConeAt_eq_empty hL₁ hy₁ hyS₁, Submodule.span_empty, bot_inf_eq]
    exact exists_isSliceChart_inter_of_notMem A₁ h₁ hL₁ hy₁ hyS₁
  by_cases hyS₂ : y ∈ S₂
  swap
  · rw [h₂.tangentConeAt_eq_empty hL₂ hy₂ hyS₂, Submodule.span_empty, inf_bot_eq, inter_comm]
    exact exists_isSliceChart_inter_of_notMem A₂ h₂ hL₂ hy₂ hyS₂
  -- The normal equation of `S₂` turns the intersection into a level cut of `S₁`.
  have : IsClosed (L₂ : Set E₂) := hL₂
  obtain ⟨_, hq, hsurj, hker, hzero⟩ := mkQL_comp_chart_spec h₂ hy₂ hyS₂ hA₂
  rw [← hker] at htr hI ⊢
  refine exists_isSliceChart_of_eventually_mem_iff hn h₁ hL₁ hy₁ hyS₁ hA₁ hc₁ hq hsurj
    (hc₂.mono fun z hz ↦ L₂.mkQL.contDiff.contDiffAt.comp z hz) htr hI ?_
  filter_upwards [e₂.open_source.mem_nhds hy₂] with z hz
  exact and_congr_right fun _ ↦ hzero z hz

/-- **Cutting by a transverse regular level set.** Let a chart `e₁` which is `C^n` near
`y` (`n ≠ 0`), with inverse differentiable at `e₁ y`, flatten `S` onto a closed subspace, and let
`g` be `C^n` near `y`, with surjective derivative `g'` at `y`. If the tangent space of `S` at `y`
and `ker g'` span the whole space and their intersection is complemented, then a `C^n` chart with
`C^n` inverse flattens `S ∩ g⁻¹ {0}` near `y` onto that intersection. -/
theorem exists_isSliceChart_inter_preimage_zero {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {n : ℕ∞ω} (hn : n ≠ 0) {S : Set E} {L : Submodule 𝕜 E'}
    {e₁ : OpenPartialHomeomorph E E'} {y : E}
    (h₁ : IsSliceChart e₁ (L : Set E') S) (hy₁ : y ∈ e₁.source)
    (hc₁ : ∀ᶠ z in 𝓝 y, ContDiffAt 𝕜 n e₁ z) (hs₁ : DifferentiableAt 𝕜 e₁.symm (e₁ y))
    {g : E → F} {g' : E →L[𝕜] F} (hg : HasFDerivAt g g' y) (hg' : g'.range = ⊤)
    (hC : ∀ᶠ z in 𝓝 y, ContDiffAt 𝕜 n g z)
    (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊔ g'.ker = ⊤) (hL : IsClosed (L : Set E'))
    (hI : (Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊓ g'.ker).ClosedComplemented) :
    ∃ e : OpenPartialHomeomorph E E, y ∈ e.source ∧
      (∀ z ∈ e.source, ContDiffAt 𝕜 n e z) ∧
      (∀ z ∈ e.target, ContDiffAt 𝕜 n e.symm z) ∧
      IsSliceChart e ((Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊓ g'.ker : Submodule 𝕜 E) : Set E)
        (S ∩ g ⁻¹' {0}) := by
  obtain ⟨A₁, hA₁⟩ := e₁.exists_hasStrictFDerivAt_of_chart hn hy₁ hc₁.self_of_nhds hs₁
  by_cases hyS : y ∈ S
  · exact exists_isSliceChart_of_eventually_mem_iff hn h₁ hL hy₁ hyS hA₁ hc₁
      (hC.self_of_nhds.hasStrictFDerivAt hg hn) hg' hC htr hI (Eventually.of_forall fun _ ↦ Iff.rfl)
  · rw [h₁.tangentConeAt_eq_empty hL hy₁ hyS, Submodule.span_empty, bot_inf_eq]
    exact exists_isSliceChart_inter_of_notMem A₁ h₁ hL hy₁ hyS

end SliceChart

end TauCeti
