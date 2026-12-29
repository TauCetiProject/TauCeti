/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
public import TauCeti.Analysis.Calculus.TangentCone.Chart
public import TauCeti.Analysis.Calculus.TangentCone.LevelSet
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Topology.Algebra.Module.Complement

/-!
# Transverse intersections of flattened sets

Let `S₁` and `S₂` be subsets of a real or complex Banach space which are flattened, near a common
point `y`, by forward `C^n` charts (`n ≥ 1`) whose inverses are differentiable at the images of
`y`. They meet **transversally** at `y` when their tangent spaces at `y` span the whole space. The
tangent spaces are taken intrinsically, as the spans of Mathlib's tangent cones `tangentConeAt`;
by `TauCeti.IsSliceChart.span_tangentConeAt_eq_comap` this agrees with the tangent space read off
either chart. The model subspaces are assumed to be complemented; to produce a flattening chart
for `S₁ ∩ S₂`, the intersection of the tangent spaces is also assumed to be complemented (the
complemented-kernel hypothesis for the combined normal equation), while the tangent-cone
calculation itself needs no complementation hypothesis on that intersection, by Lyusternik's
theorem. All these complementation hypotheses are automatic in finite dimensions.

This file proves that a transverse intersection is again an embedded `C^n` submanifold near `y`,
whose tangent space is the intersection of the two tangent spaces: there is a `C^n` chart with
`C^n` inverse flattening `S₁ ∩ S₂` onto that intersection of subspaces, and the tangent cone of
`S₁ ∩ S₂` at `y` already equals that intersection. In finite dimensions, its dimension is
therefore `dim T₁ + dim T₂ - dim E`.

The most common second set is a regular level set `g⁻¹ {0}`, whose tangent space is `ker g'`;
cutting by it is transverse when the tangent space of the first set and `ker g'` span the whole
space. The underlying regular-level tangent-cone calculation is
`HasStrictFDerivAt.tangentConeAt_preimage_singleton`, which requires only strict differentiability
of `g` at `y` and no complementation of `ker g'` or of the intersection. The charts come from the
complemented-kernel implicit function theorem
(`HasStrictFDerivAt.exists_isSliceChart_preimage_zero`), applied to the pair of normal equations.

## Main results

* `TauCeti.exists_isSliceChart_inter_of_span_tangentConeAt_sup_eq_top`: a transverse
  intersection of two flattened sets is flattened onto the intersection of their tangent spaces.
* `TauCeti.tangentConeAt_inter_of_span_tangentConeAt_sup_eq_top` and its span form
  `TauCeti.span_tangentConeAt_inter_of_span_tangentConeAt_sup_eq_top`: the tangent cone of a
  transverse intersection is the intersection of the two tangent spaces.
* `TauCeti.exists_isSliceChart_inter_preimage_zero` and
  `TauCeti.tangentConeAt_inter_preimage_zero`, with span form
  `TauCeti.span_tangentConeAt_inter_preimage_zero`: the same statements for the cut of a flattened
  set by a transverse regular level set.

## References

* V. Guillemin and A. Pollack, *Differential Topology*, Prentice-Hall, 1974, Chapter 1, §5.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace TauCeti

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

omit [CompleteSpace E] in
/-- For a chart `e` flattening `S` onto a closed complemented subspace `L` near `y ∈ S` with
complement `C`, the normal map `P ∘ e` has surjective strict derivative at `y` whose kernel is
the tangent space of `S` at `y`, and vanishes on `e.source` precisely on `S`. -/
private theorem chartNormal_spec {n : ℕ∞ω} (hn : n ≠ 0) {S : Set E} {L C : Submodule 𝕜 E}
    {e : OpenPartialHomeomorph E E} {y : E} (h : IsSliceChart e (L : Set E) S)
    (hC : Submodule.IsTopCompl L C) (hy : y ∈ e.source) (hyS : y ∈ S)
    (hc : ContDiffAt 𝕜 n e y) (hs : DifferentiableAt 𝕜 e.symm (e y)) :
    ∃ D : E →L[𝕜] C, HasStrictFDerivAt (fun z ↦ C.projectionOntoL L hC.symm (e z)) D y ∧
      D.range = ⊤ ∧ D.ker = Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ∧
      C.projectionOntoL L hC.symm (e y) = 0 := by
  obtain ⟨A, hA⟩ := e.exists_hasFDerivAt_of_chart hy (hc.differentiableAt hn) hs
  let P : E →L[𝕜] C := C.projectionOntoL L hC.symm
  refine ⟨P.comp (A : E →L[𝕜] E),
    (P.contDiff.contDiffAt.comp y hc).hasStrictFDerivAt (P.hasFDerivAt.comp y hA) hn,
    LinearMap.range_eq_top.2 <| (Submodule.projectionOntoL_surjective hC.symm).comp A.surjective,
    ?_, ?_⟩
  · rw [h.span_tangentConeAt_eq_comap hC.isClosed hy hyS hA,
      ← ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
    exact ContinuousLinearMap.ker_projectionOntoL_comp (A : E →L[𝕜] E) hC.symm
  · exact (Submodule.projectionOntoL_apply_eq_zero_iff _).2 ((h.mem_iff hy).1 hyS)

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
  obtain ⟨D₁, hD₁, hsurj₁, hker₁, -⟩ :=
    chartNormal_spec hn h₁ hC₁ hy₁ hyS₁ (hc₁ y hy₁) hs₁
  obtain ⟨D₂, hD₂, hsurj₂, hker₂, -⟩ :=
    chartNormal_spec hn h₂ hC₂ hy₂ hyS₂ (hc₂ y hy₂) hs₂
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
  obtain ⟨e, hye, hes, hC, hCs, he⟩ := (hD₁.prodMk hD₂).exists_isSliceChart_preimage_zero hrange
    (by rwa [hker]) (e₁.open_source.inter e₂.open_source) ⟨hy₁, hy₂⟩ hgC
  refine ⟨e, hye, hC, hCs, isSliceChart_iff.2 fun z hz ↦ ?_⟩
  rw [← hker, ← he.mem_iff hz]
  simp [h₁.mem_iff (hes hz).1, h₂.mem_iff (hes hz).2]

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

/-- The tangent cone of a transverse regular-level cut of a split submanifold in a Banach space
is exactly the intersection of its tangent space with the derivative's kernel. This requires only
strict differentiability of `g` at `y` and no complementation of `ker g'` or of the
intersection. -/
theorem tangentConeAt_inter_preimage_zero {n : ℕ∞ω} (hn : n ≠ 0) {S : Set E}
    {L : Submodule 𝕜 E} {e₁ : OpenPartialHomeomorph E E} {y : E}
    (h₁ : IsSliceChart e₁ (L : Set E) S) (hy₁ : y ∈ e₁.source) (hyS : y ∈ S)
    (hc₁ : ContDiffAt 𝕜 n e₁ y) (hs₁ : DifferentiableAt 𝕜 e₁.symm (e₁ y))
    {g : E → F} {g' : E →L[𝕜] F} (hg : HasStrictFDerivAt g g' y) (hg' : g'.range = ⊤)
    (hgy : g y = 0) (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊔ g'.ker = ⊤)
    (hL : L.ClosedComplemented) :
    tangentConeAt 𝕜 (S ∩ g ⁻¹' {0}) y =
      ((Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊓ g'.ker : Submodule 𝕜 E) : Set E) := by
  obtain ⟨C, hC⟩ := hL.exists_isTopCompl
  have : CompleteSpace C := hC.isClosed'.completeSpace_coe
  let P : E →L[𝕜] C := C.projectionOntoL L hC.symm
  obtain ⟨D, hD, hsurj, hker₁, hPy⟩ := chartNormal_spec hn h₁ hC hy₁ hyS hc₁ hs₁
  let Φ : E → C × F := fun z ↦ (P (e₁ z), g z)
  have hrange : (D.prod g').range = ⊤ := by
    rw [ContinuousLinearMap.range_prod_eq (by rw [hker₁]; exact htr), hsurj, hg',
      Submodule.prod_top]
  have hker : (D.prod g').ker = Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊓ g'.ker := by
    rw [ContinuousLinearMap.ker_prod, hker₁]
  have hΦy : Φ y = 0 := Prod.ext hPy hgy
  have hsets : (S ∩ g ⁻¹' {0}) ∩ e₁.source = (Φ ⁻¹' {0}) ∩ e₁.source := by
    ext z
    by_cases hz : z ∈ e₁.source
    · simp [Φ, P, hz, Prod.ext_iff, h₁.mem_iff hz]
    · simp [hz]
  rw [← tangentConeAt_inter_nhds (e₁.open_source.mem_nhds hy₁), hsets,
    tangentConeAt_inter_nhds (e₁.open_source.mem_nhds hy₁)]
  simpa only [Φ, P, hΦy, hker] using (hD.prodMk hg).tangentConeAt_preimage_singleton hrange

/-- The tangent space of a transverse regular-level cut, expressed as the span of its tangent
cone, is the intersection of the original tangent space with the derivative's kernel. This requires
only strict differentiability of `g` at `y` and no complementation of `ker g'` or of the
intersection. -/
theorem span_tangentConeAt_inter_preimage_zero {n : ℕ∞ω} (hn : n ≠ 0) {S : Set E}
    {L : Submodule 𝕜 E} {e₁ : OpenPartialHomeomorph E E} {y : E}
    (h₁ : IsSliceChart e₁ (L : Set E) S) (hy₁ : y ∈ e₁.source)
    (hc₁ : ContDiffAt 𝕜 n e₁ y) (hs₁ : DifferentiableAt 𝕜 e₁.symm (e₁ y))
    {g : E → F} {g' : E →L[𝕜] F} (hg : HasStrictFDerivAt g g' y) (hg' : g'.range = ⊤)
    (hgy : g y = 0) (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊔ g'.ker = ⊤)
    (hL : L.ClosedComplemented) :
    Submodule.span 𝕜 (tangentConeAt 𝕜 (S ∩ g ⁻¹' {0}) y) =
      Submodule.span 𝕜 (tangentConeAt 𝕜 S y) ⊓ g'.ker := by
  by_cases hyS : y ∈ S
  · rw [tangentConeAt_inter_preimage_zero hn h₁ hy₁ hyS hc₁ hs₁ hg hg' hgy htr hL,
      Submodule.span_eq]
  have h0 := h₁.tangentConeAt_eq_empty hL.isClosed hy₁ hyS
  rw [h0, Set.eq_empty_of_subset_empty ((tangentConeAt_mono Set.inter_subset_left).trans h0.le)]
  simp

/-- The tangent cone of a transverse intersection of split submanifolds in a Banach space is
exactly the intersection of their tangent spaces, with no complementation hypothesis on that
intersection. -/
theorem tangentConeAt_inter_of_span_tangentConeAt_sup_eq_top {n : ℕ∞ω} (hn : n ≠ 0)
    {S₁ S₂ : Set E} {L₁ L₂ : Submodule 𝕜 E} {e₁ e₂ : OpenPartialHomeomorph E E} {y : E}
    (h₁ : IsSliceChart e₁ (L₁ : Set E) S₁) (h₂ : IsSliceChart e₂ (L₂ : Set E) S₂)
    (hy₁ : y ∈ e₁.source) (hy₂ : y ∈ e₂.source) (hyS₁ : y ∈ S₁) (hyS₂ : y ∈ S₂)
    (hc₁ : ContDiffAt 𝕜 n e₁ y) (hc₂ : ContDiffAt 𝕜 n e₂ y)
    (hs₁ : DifferentiableAt 𝕜 e₁.symm (e₁ y)) (hs₂ : DifferentiableAt 𝕜 e₂.symm (e₂ y))
    (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) ⊔
      Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y) = ⊤)
    (hL₁ : L₁.ClosedComplemented) (hL₂ : L₂.ClosedComplemented) :
    tangentConeAt 𝕜 (S₁ ∩ S₂) y =
      ((Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) ⊓
        Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y) : Submodule 𝕜 E) : Set E) := by
  obtain ⟨C₂, hC₂⟩ := hL₂.exists_isTopCompl
  have : CompleteSpace C₂ := hC₂.isClosed'.completeSpace_coe
  let P₂ : E →L[𝕜] C₂ := C₂.projectionOntoL L₂ hC₂.symm
  obtain ⟨D₂, hD₂, hsurj₂, hker₂, hP₂y⟩ := chartNormal_spec hn h₂ hC₂ hy₂ hyS₂ hc₂ hs₂
  have hsets : (S₁ ∩ S₂) ∩ e₂.source = (S₁ ∩ (fun z ↦ P₂ (e₂ z)) ⁻¹' {0}) ∩ e₂.source := by
    ext z
    by_cases hz : z ∈ e₂.source
    · simp [P₂, hz, h₂.mem_iff hz]
    · simp [hz]
  rw [← tangentConeAt_inter_nhds (e₂.open_source.mem_nhds hy₂), hsets,
    tangentConeAt_inter_nhds (e₂.open_source.mem_nhds hy₂), ← hker₂]
  exact tangentConeAt_inter_preimage_zero hn h₁ hy₁ hyS₁ hc₁ hs₁ hD₂ hsurj₂ hP₂y
    (by rwa [hker₂]) hL₁

/-- **The tangent space of a transverse intersection.** For two transverse split submanifolds in a
Banach space, the tangent space of `S₁ ∩ S₂` at `y`, taken intrinsically as the span of its tangent
cone, is the intersection of the tangent spaces of `S₁` and `S₂` at `y`, with no complementation
hypothesis on that intersection. -/
theorem span_tangentConeAt_inter_of_span_tangentConeAt_sup_eq_top {n : ℕ∞ω} (hn : n ≠ 0)
    {S₁ S₂ : Set E} {L₁ L₂ : Submodule 𝕜 E} {e₁ e₂ : OpenPartialHomeomorph E E} {y : E}
    (h₁ : IsSliceChart e₁ (L₁ : Set E) S₁) (h₂ : IsSliceChart e₂ (L₂ : Set E) S₂)
    (hy₁ : y ∈ e₁.source) (hy₂ : y ∈ e₂.source)
    (hc₁ : ContDiffAt 𝕜 n e₁ y) (hc₂ : ContDiffAt 𝕜 n e₂ y)
    (hs₁ : DifferentiableAt 𝕜 e₁.symm (e₁ y)) (hs₂ : DifferentiableAt 𝕜 e₂.symm (e₂ y))
    (htr : Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) ⊔
      Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y) = ⊤)
    (hL₁ : L₁.ClosedComplemented) (hL₂ : L₂.ClosedComplemented) :
    Submodule.span 𝕜 (tangentConeAt 𝕜 (S₁ ∩ S₂) y) =
      Submodule.span 𝕜 (tangentConeAt 𝕜 S₁ y) ⊓ Submodule.span 𝕜 (tangentConeAt 𝕜 S₂ y) := by
  by_cases hyS₁ : y ∈ S₁
  swap
  · have h0 := h₁.tangentConeAt_eq_empty hL₁.isClosed hy₁ hyS₁
    rw [h0, Set.eq_empty_of_subset_empty ((tangentConeAt_mono inter_subset_left).trans h0.le)]
    simp
  by_cases hyS₂ : y ∈ S₂
  swap
  · have h0 := h₂.tangentConeAt_eq_empty hL₂.isClosed hy₂ hyS₂
    rw [h0, Set.eq_empty_of_subset_empty ((tangentConeAt_mono inter_subset_right).trans h0.le)]
    simp
  rw [tangentConeAt_inter_of_span_tangentConeAt_sup_eq_top hn h₁ h₂ hy₁ hy₂ hyS₁ hyS₂ hc₁ hc₂
    hs₁ hs₂ htr hL₁ hL₂,
    Submodule.span_eq]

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

end TauCeti
