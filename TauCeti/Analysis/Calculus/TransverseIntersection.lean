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
import TauCeti.Topology.Algebra.Module.Complement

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
two tangent spaces. Passing to the quotient spaces `Eᵢ ⧸ Lᵢ` turns the slice charts into a
surjective strictly differentiable map, to which Lyusternik's theorem
(`HasStrictFDerivAt.tangentConeAt_preimage_singleton`) applies directly. The same holds for the cut
of a flattened set by a transverse regular level set `g⁻¹ {0}` of a map `g` strictly differentiable
at `y`.

Over `ℝ` or `ℂ`, when the charts are `C^n` (`n ≥ 1`) with inverses differentiable at the images of
`y`, and the model subspaces and the intersection of the tangent spaces are complemented, a `C^n`
chart with `C^n` inverse flattens `S₁ ∩ S₂` near `y` onto that intersection of subspaces. All
complementation hypotheses are automatic in finite dimensions, where the dimension of the
intersection is therefore `dim T₁ + dim T₂ - dim E`.

## Main results

* `TauCeti.tangentConeAt_inter_preimage_zero` and its span form
  `TauCeti.span_tangentConeAt_inter_preimage_zero`: the tangent cone of the cut of a flattened set
  by a transverse regular level set is the intersection of its tangent space with `ker g'`.
* `TauCeti.tangentConeAt_inter_of_span_tangentConeAt_sup_eq_top` and its span form
  `TauCeti.span_tangentConeAt_inter_of_span_tangentConeAt_sup_eq_top`: the tangent cone of a
  transverse intersection of flattened sets is the intersection of their tangent spaces.
* `TauCeti.exists_isSliceChart_inter_of_span_tangentConeAt_sup_eq_top` and
  `TauCeti.exists_isSliceChart_inter_preimage_zero`: `C^n` flattening charts for a transverse
  intersection and for a transverse regular-level cut when the subspaces are complemented.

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

/-- The tangent cone of a transverse regular-level cut of a flattened set in a Banach space is
exactly the intersection of its tangent space with the derivative's kernel. This requires only
closedness of the model subspace and strict differentiability of the chart and of `g` at `y`, with
no complementation hypothesis. -/
theorem tangentConeAt_inter_preimage_zero {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {S : Set E} {L : Submodule 𝕜 E'} {e₁ : OpenPartialHomeomorph E E'} {y : E} {A₁ : E ≃L[𝕜] E'}
    (h₁ : IsSliceChart e₁ (L : Set E') S) (hL : IsClosed (L : Set E')) (hy₁ : y ∈ e₁.source)
    (hyS : y ∈ S) (hA₁ : HasStrictFDerivAt e₁ (A₁ : E →L[𝕜] E') y)
    {g : E → F} {g' : E →L[𝕜] F} (hg : HasStrictFDerivAt g g' y) (hg' : g'.range = ⊤)
    (hgy : g y = 0) (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊔ g'.ker = ⊤) :
    tangentConeAt 𝕜 (S ∩ g ⁻¹' {0}) y =
      ((Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊓ g'.ker : Submodule 𝕜 E) : Set E) := by
  have : IsClosed (L : Set E') := hL
  have : CompleteSpace E' :=
    (UniformEquiv.mk A₁.toEquiv A₁.toContinuousLinearMap.uniformContinuous
      A₁.symm.toContinuousLinearMap.uniformContinuous).completeSpace_iff.1 inferInstance
  let q : E' →L[𝕜] E' ⧸ L := L.mkQL
  let D : E →L[𝕜] E' ⧸ L := q.comp (A₁ : E →L[𝕜] E')
  have hker₁ : D.ker = Submodule.span 𝕜 (tangentConeAt 𝕜 S y) :=
    h₁.ker_comp_eq_span_tangentConeAt hL hy₁ hyS hA₁.hasFDerivAt (Submodule.ker_mkQ L)
  have hsurj₁ : D.range = ⊤ :=
    LinearMap.range_eq_top.2 (L.mkQ_surjective.comp A₁.surjective)
  let Φ : E → (E' ⧸ L) × F := fun z ↦ (q (e₁ z), g z)
  have hΦ : HasStrictFDerivAt Φ (D.prod g') y := (q.hasStrictFDerivAt.comp y hA₁).prodMk hg
  have hrange : (D.prod g').range = ⊤ := by
    rw [ContinuousLinearMap.range_prod_eq (by rw [hker₁]; exact htr), hsurj₁, hg',
      Submodule.prod_top]
  have hker : (D.prod g').ker = Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊓ g'.ker := by
    rw [ContinuousLinearMap.ker_prod, hker₁]
  have hΦy : Φ y = 0 := Prod.ext ((h₁.map_apply_eq_zero_iff (Submodule.ker_mkQ L) hy₁).2 hyS) hgy
  have hsets : (S ∩ g ⁻¹' {0}) ∩ e₁.source = (Φ ⁻¹' {0}) ∩ e₁.source := by
    ext z
    by_cases hz : z ∈ e₁.source
    · simp [Φ, hz, Prod.ext_iff, h₁.map_apply_eq_zero_iff (q := q) (Submodule.ker_mkQ L) hz]
    · simp [hz]
  rw [← tangentConeAt_inter_nhds (e₁.open_source.mem_nhds hy₁), hsets,
    tangentConeAt_inter_nhds (e₁.open_source.mem_nhds hy₁)]
  simpa only [hΦy, hker] using hΦ.tangentConeAt_preimage_singleton hrange

/-- The tangent space of a transverse regular-level cut, expressed as the span of its tangent
cone, is the intersection of the original tangent space with the derivative's kernel. This requires
only closedness of the model subspace and strict differentiability of the chart and of `g` at `y`,
with no complementation hypothesis. -/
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

/-- The tangent cone of a transverse intersection of sets flattened onto closed subspaces in a
Banach space is exactly the intersection of their tangent spaces, with no complementation
hypothesis. -/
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
  have : CompleteSpace E₂ :=
    (UniformEquiv.mk A₂.toEquiv A₂.toContinuousLinearMap.uniformContinuous
      A₂.symm.toContinuousLinearMap.uniformContinuous).completeSpace_iff.1 inferInstance
  let q₂ : E₂ →L[𝕜] E₂ ⧸ L₂ := L₂.mkQL
  let D₂ : E →L[𝕜] E₂ ⧸ L₂ := q₂.comp (A₂ : E →L[𝕜] E₂)
  have hker₂ : D₂.ker = Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y) :=
    h₂.ker_comp_eq_span_tangentConeAt hL₂ hy₂ hyS₂ hA₂.hasFDerivAt (Submodule.ker_mkQ L₂)
  have hsurj₂ : D₂.range = ⊤ :=
    LinearMap.range_eq_top.2 (L₂.mkQ_surjective.comp A₂.surjective)
  have hsets : (S₁ ∩ S₂) ∩ e₂.source = (S₁ ∩ (fun z ↦ q₂ (e₂ z)) ⁻¹' {0}) ∩ e₂.source := by
    ext z
    by_cases hz : z ∈ e₂.source
    · simp [hz, h₂.map_apply_eq_zero_iff (q := q₂) (Submodule.ker_mkQ L₂) hz]
    · simp [hz]
  rw [← tangentConeAt_inter_nhds (e₂.open_source.mem_nhds hy₂), hsets,
    tangentConeAt_inter_nhds (e₂.open_source.mem_nhds hy₂), ← hker₂]
  exact tangentConeAt_inter_preimage_zero h₁ hL₁ hy₁ hyS₁ hA₁ (q₂.hasStrictFDerivAt.comp y hA₂)
    hsurj₂ ((h₂.map_apply_eq_zero_iff (Submodule.ker_mkQ L₂) hy₂).2 hyS₂) (by rwa [hker₂])

/-- **The tangent space of a transverse intersection.** For two transverse sets flattened onto
closed subspaces in a Banach space, the tangent space of `S₁ ∩ S₂` at `y`, taken intrinsically as
the span of its tangent cone, is the intersection of the tangent spaces of `S₁` and `S₂` at `y`,
with no complementation hypothesis. -/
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
/-- At a point of the chart's source outside `S`, a transverse intersection `S ∩ T` is flattened
onto the zero subspace near that point by a `C^n` chart with `C^n` inverse. -/
private theorem exists_isSliceChart_inter_of_notMem {n : ℕ∞ω} {S T : Set E} {L : Submodule 𝕜 E}
    {e : OpenPartialHomeomorph E E} {y : E} (h : IsSliceChart e (L : Set E) S)
    (hL : IsClosed (L : Set E)) (hy : y ∈ e.source) (hyS : y ∉ S) :
    ∃ e' : OpenPartialHomeomorph E E, y ∈ e'.source ∧
      (∀ z ∈ e'.source, ContDiffAt 𝕜 n e' z) ∧
      (∀ z ∈ e'.target, ContDiffAt 𝕜 n e'.symm z) ∧
      IsSliceChart e' ((⊥ : Submodule 𝕜 E) : Set E) (S ∩ T) := by
  obtain ⟨U, hU, hdisj⟩ := h.exists_mem_nhds_disjoint hL hy hyS
  have : Nontrivial E := by
    by_contra h'
    rw [not_nontrivial_iff_subsingleton] at h'
    exact hyS ((h.mem_iff hy).2 (by rw [Subsingleton.elim (e y) 0]; exact L.zero_mem))
  exact exists_isSliceChart_bot_of_disjoint hU (hdisj.mono_right inter_subset_left)

/-- At a common point `y ∈ S₁ ∩ S₂`, the combined normal equation of two transverse slice charts
supplies a `C^n` flattening chart for `S₁ ∩ S₂`. -/
private theorem exists_isSliceChart_inter_of_mem {n : ℕ∞ω} (hn : n ≠ 0)
    {S₁ S₂ : Set E} {L₁ L₂ : Submodule 𝕜 E} {e₁ e₂ : OpenPartialHomeomorph E E} {y : E}
    (h₁ : IsSliceChart e₁ (L₁ : Set E) S₁) (h₂ : IsSliceChart e₂ (L₂ : Set E) S₂)
    (hy₁ : y ∈ e₁.source) (hy₂ : y ∈ e₂.source) (hyS₁ : y ∈ S₁) (hyS₂ : y ∈ S₂)
    (hc₁ : ∀ z ∈ e₁.source, ContDiffAt 𝕜 n e₁ z) (hc₂ : ∀ z ∈ e₂.source, ContDiffAt 𝕜 n e₂ z)
    (hs₁ : DifferentiableAt 𝕜 e₁.symm (e₁ y)) (hs₂ : DifferentiableAt 𝕜 e₂.symm (e₂ y))
    (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) ⊔
      Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y) = ⊤)
    (hL₁ : L₁.ClosedComplemented) (hL₂ : L₂.ClosedComplemented)
    (hI : (Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) ⊓
      Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y)).ClosedComplemented) :
    ∃ e : OpenPartialHomeomorph E E, y ∈ e.source ∧
      (∀ z ∈ e.source, ContDiffAt 𝕜 n e z) ∧
      (∀ z ∈ e.target, ContDiffAt 𝕜 n e.symm z) ∧
      IsSliceChart e ((Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) ⊓
        Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y) : Submodule 𝕜 E) : Set E) (S₁ ∩ S₂) := by
  obtain ⟨C₁, hC₁⟩ := hL₁.exists_isTopCompl
  obtain ⟨C₂, hC₂⟩ := hL₂.exists_isTopCompl
  have : CompleteSpace C₁ := hC₁.isClosed'.completeSpace_coe
  have : CompleteSpace C₂ := hC₂.isClosed'.completeSpace_coe
  let P₁ : E →L[𝕜] C₁ := C₁.projectionOntoL L₁ hC₁.symm
  let P₂ : E →L[𝕜] C₂ := C₂.projectionOntoL L₂ hC₂.symm
  obtain ⟨A₁, hA₁⟩ := e₁.exists_hasStrictFDerivAt_of_chart hn hy₁ (hc₁ y hy₁) hs₁
  obtain ⟨A₂, hA₂⟩ := e₂.exists_hasStrictFDerivAt_of_chart hn hy₂ (hc₂ y hy₂) hs₂
  let D₁ : E →L[𝕜] C₁ := P₁.comp (A₁ : E →L[𝕜] E)
  let D₂ : E →L[𝕜] C₂ := P₂.comp (A₂ : E →L[𝕜] E)
  have hker₁ : D₁.ker = Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) :=
    h₁.ker_comp_eq_span_tangentConeAt hL₁.isClosed hy₁ hyS₁ hA₁.hasFDerivAt
      (Submodule.ker_projectionOntoL hC₁.symm)
  have hker₂ : D₂.ker = Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y) :=
    h₂.ker_comp_eq_span_tangentConeAt hL₂.isClosed hy₂ hyS₂ hA₂.hasFDerivAt
      (Submodule.ker_projectionOntoL hC₂.symm)
  have hsurj₁ : D₁.range = ⊤ :=
    LinearMap.range_eq_top.2 <| (Submodule.projectionOntoL_surjective hC₁.symm).comp A₁.surjective
  have hsurj₂ : D₂.range = ⊤ :=
    LinearMap.range_eq_top.2 <| (Submodule.projectionOntoL_surjective hC₂.symm).comp A₂.surjective
  let g : E → C₁ × C₂ := fun z ↦ (P₁ (e₁ z), P₂ (e₂ z))
  have hgC : ∀ z ∈ e₁.source ∩ e₂.source, ContDiffAt 𝕜 n g z := fun z hz ↦
    (P₁.contDiff.contDiffAt.comp z (hc₁ z hz.1)).prodMk
      (P₂.contDiff.contDiffAt.comp z (hc₂ z hz.2))
  have hrange : (D₁.prod D₂).range = ⊤ := by
    rw [ContinuousLinearMap.range_prod_eq (by rw [hker₁, hker₂]; exact htr), hsurj₁, hsurj₂,
      Submodule.prod_top]
  have hker : (D₁.prod D₂).ker =
      Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) ⊓ Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y) := by
    rw [ContinuousLinearMap.ker_prod, hker₁, hker₂]
  have hg : HasStrictFDerivAt g (D₁.prod D₂) y :=
    (P₁.hasStrictFDerivAt.comp y hA₁).prodMk (P₂.hasStrictFDerivAt.comp y hA₂)
  obtain ⟨e, hye, hes, hC, hCs, he⟩ := hg.exists_isSliceChart_preimage_zero hrange
    (by rwa [hker]) (e₁.open_source.inter e₂.open_source) ⟨hy₁, hy₂⟩ hgC
  refine ⟨e, hye, hC, hCs, isSliceChart_iff.2 fun z hz ↦ ?_⟩
  rw [← hker, ← he.mem_iff hz]
  simp [g, h₁.map_apply_eq_zero_iff (q := P₁) (Submodule.ker_projectionOntoL hC₁.symm) (hes hz).1,
    h₂.map_apply_eq_zero_iff (q := P₂) (Submodule.ker_projectionOntoL hC₂.symm) (hes hz).2]

/-- **A transverse intersection of embedded submanifolds is an embedded submanifold.** Let
`C^n` charts `e₁` and `e₂` (`n ≠ 0`), with inverses differentiable at the images of `y`, flatten
`S₁` and `S₂` onto linear subspaces near a common point `y`. If the tangent spaces of `S₁` and `S₂`
at `y` span the whole space, then a `C^n` chart with `C^n` inverse flattens `S₁ ∩ S₂` near `y`
onto the intersection of those tangent spaces. The model subspaces and the intersection of the
tangent spaces must be complemented. -/
theorem exists_isSliceChart_inter_of_span_tangentConeAt_sup_eq_top {n : ℕ∞ω} (hn : n ≠ 0)
    {S₁ S₂ : Set E} {L₁ L₂ : Submodule 𝕜 E} {e₁ e₂ : OpenPartialHomeomorph E E} {y : E}
    (h₁ : IsSliceChart e₁ (L₁ : Set E) S₁) (h₂ : IsSliceChart e₂ (L₂ : Set E) S₂)
    (hy₁ : y ∈ e₁.source) (hy₂ : y ∈ e₂.source)
    (hc₁ : ∀ z ∈ e₁.source, ContDiffAt 𝕜 n e₁ z) (hc₂ : ∀ z ∈ e₂.source, ContDiffAt 𝕜 n e₂ z)
    (hs₁ : DifferentiableAt 𝕜 e₁.symm (e₁ y)) (hs₂ : DifferentiableAt 𝕜 e₂.symm (e₂ y))
    (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) ⊔
      Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y) = ⊤)
    (hL₁ : L₁.ClosedComplemented) (hL₂ : L₂.ClosedComplemented)
    (hI : (Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) ⊓
      Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y)).ClosedComplemented) :
    ∃ e : OpenPartialHomeomorph E E, y ∈ e.source ∧
      (∀ z ∈ e.source, ContDiffAt 𝕜 n e z) ∧
      (∀ z ∈ e.target, ContDiffAt 𝕜 n e.symm z) ∧
      IsSliceChart e ((Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) ⊓
        Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y) : Submodule 𝕜 E) : Set E) (S₁ ∩ S₂) := by
  by_cases hyS₁ : y ∈ S₁
  swap
  · -- Near `y` the set `S₁` is empty, so the target subspace is zero.
    rw [h₁.tangentConeAt_eq_empty hL₁.isClosed hy₁ hyS₁, Submodule.span_empty, bot_inf_eq]
    exact exists_isSliceChart_inter_of_notMem (n := n) (T := S₂) h₁ hL₁.isClosed hy₁ hyS₁
  by_cases hyS₂ : y ∈ S₂
  swap
  · rw [h₂.tangentConeAt_eq_empty hL₂.isClosed hy₂ hyS₂, Submodule.span_empty, inf_bot_eq,
      inter_comm]
    exact exists_isSliceChart_inter_of_notMem (n := n) (T := S₁) h₂ hL₂.isClosed hy₂ hyS₂
  exact exists_isSliceChart_inter_of_mem hn h₁ h₂ hy₁ hy₂ hyS₁ hyS₂ hc₁ hc₂ hs₁
    hs₂ htr hL₁ hL₂ hI

/-- **Cutting by a transverse regular level set.** Let a `C^n` chart `e₁` (`n ≠ 0`), whose inverse
is differentiable at `e₁ y`, flatten `S` onto a linear subspace near `y`, and let `g` be `C^n`
on an open set around `y`, with `g y = 0` and surjective strict derivative `g'` at `y`. If the
tangent space of `S` at `y` and `ker g'` span the whole space, then a `C^n` chart with `C^n` inverse
flattens `S ∩ g⁻¹ {0}` near `y` onto the intersection of the tangent space of `S` with `ker g'`.
The model subspace, the derivative kernel, and that intersection must be complemented. -/
theorem exists_isSliceChart_inter_preimage_zero {n : ℕ∞ω} (hn : n ≠ 0) {S : Set E}
    {L : Submodule 𝕜 E} {e₁ : OpenPartialHomeomorph E E} {y : E}
    (h₁ : IsSliceChart e₁ (L : Set E) S) (hy₁ : y ∈ e₁.source)
    (hc₁ : ∀ z ∈ e₁.source, ContDiffAt 𝕜 n e₁ z) (hs₁ : DifferentiableAt 𝕜 e₁.symm (e₁ y))
    {g : E → F} {g' : E →L[𝕜] F} (hg : HasStrictFDerivAt g g' y) (hg' : g'.range = ⊤)
    (hgy : g y = 0) {U : Set E} (hU : IsOpen U) (hyU : y ∈ U) (hC : ∀ z ∈ U, ContDiffAt 𝕜 n g z)
    (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊔ g'.ker = ⊤)
    (hL : L.ClosedComplemented) (hker : g'.ker.ClosedComplemented)
    (hI : (Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊓ g'.ker).ClosedComplemented) :
    ∃ e : OpenPartialHomeomorph E E, y ∈ e.source ∧
      (∀ z ∈ e.source, ContDiffAt 𝕜 n e z) ∧
      (∀ z ∈ e.target, ContDiffAt 𝕜 n e.symm z) ∧
      IsSliceChart e ((Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊓ g'.ker : Submodule 𝕜 E) : Set E)
        (S ∩ g ⁻¹' {0}) := by
  obtain ⟨e₂, hy₂, -, hc₂, hs₂, h₂⟩ :=
    hg.exists_isSliceChart_preimage_zero hg' hker hU hyU hC
  have hlevel := hg.span_tangentConeAt_preimage_singleton hg'
  rw [hgy] at hlevel
  rw [← hlevel] at htr hI ⊢
  exact exists_isSliceChart_inter_of_span_tangentConeAt_sup_eq_top hn h₁ h₂ hy₁ hy₂ hc₁
    hc₂ hs₁ ((hs₂ _ (e₂.map_source hy₂)).differentiableAt hn) htr hL hker hI

end SliceChart

end TauCeti
