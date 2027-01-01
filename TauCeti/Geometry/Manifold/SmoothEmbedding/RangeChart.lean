/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Boundary.HalfSpaceChart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The inclusion of a domain cut out by charts is a smooth embedding

Let `s` be a subset of a manifold `M` without boundary. Suppose that `s` is a charted space for a
model with corners `J`, and that each of its charts is the restriction
`OpenPartialHomeomorph.rangeChart` of an ambient chart `e` which reads `s` in the range of `J`,
where `e` and its inverse are `C^m`. The inclusion `s → M` is then a `C^m` embedding
(`TauCeti.isSmoothEmbedding_subtypeVal_of_forall_mem_atlas_rangeChart`), also at the points of the
boundary and the corners of `s`: in the charts `e.rangeChart` and `e` it is the identity.

For the half-space model this is the statement for regular domains
(`TauCeti.isSmoothEmbedding_subtypeVal_of_forall_mem_atlas_halfSpaceChart`), such as regular
sublevels and regular bands.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 5.46 (regular domains are embedded with codimension zero).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

open _root_.Manifold

section RangeChart

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E E' H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M] [ChartedSpace H M] {m : ℕ∞ω}
  [IsManifold I m M] {s : Set M} [ChartedSpace H' s]

/-- **The inclusion of a domain with corners is a smooth embedding.** If every chart of a charted
space on a subset `s` of `M`, modelled on `J`, is a range restriction
`OpenPartialHomeomorph.rangeChart` of a `C^m` chart with `C^m` inverse, and the model space of `J`
is linearly homeomorphic to that of `M`, then the inclusion `s → M` is a `C^m` embedding. -/
theorem isSmoothEmbedding_subtypeVal_of_forall_mem_atlas_rangeChart (L : E' ≃L[𝕜] E)
    (h : ∀ e ∈ atlas H' s, ∃ (e' : OpenPartialHomeomorph M E')
      (he' : ∀ w ∈ e'.source, w ∈ s ↔ e' w ∈ range J) (hs : Nonempty s),
      ContMDiffOn I 𝓘(𝕜, E') m e' e'.source ∧ ContMDiffOn 𝓘(𝕜, E') I m e'.symm e'.target ∧
        e = e'.rangeChart J he' hs) :
    IsSmoothEmbedding J I m (Subtype.val : s → M) := by
  have := isManifold_of_forall_mem_atlas_rangeChart h
  refine ⟨IsImmersionOfComplement.isImmersion (F := PUnit.{1}) fun x ↦ ?_, .subtypeVal⟩
  obtain ⟨e, he, hs, hc, hc', heq⟩ := h _ (chart_mem_atlas H' x)
  have hx : (x : M) ∈ e.source := by
    have := mem_chart_source H' x
    rwa [heq, OpenPartialHomeomorph.rangeChart_source] at this
  -- The ambient chart `e`, with values in the model space of `M`.
  let T : E' ≃ₜ H := L.toHomeomorph.trans I.toHomeomorph.symm
  let ψ : OpenPartialHomeomorph M H := e.transHomeomorph T
  have hT (v : E') : I (T v) = L v := I.right_inv (I.range_eq_univ ▸ mem_univ (L v))
  have hψ : ψ ∈ IsManifold.maximalAtlas I m M := by
    refine (IsManifold.mem_maximalAtlas_iff_contMDiffOn ψ).2 ⟨?_, ?_⟩
    · have h₁ : ContMDiff 𝓘(𝕜, E') I m T := by
        have h := I.contMDiffOn_symm (n := m)
        rw [I.range_eq_univ, contMDiffOn_univ] at h
        exact h.comp L.contDiff.contMDiff
      exact h₁.comp_contMDiffOn hc
    · have h₁ : ContMDiff I 𝓘(𝕜, E') m T.symm := L.symm.contDiff.contMDiff.comp I.contMDiff
      exact hc'.comp h₁.contMDiffOn fun z hz ↦ hz
  refine IsImmersionAtOfComplement.mk_of_charts
    ((ContinuousLinearEquiv.prodUnique 𝕜 _ _).trans L) (chartAt H' x) ψ
    (mem_chart_source H' x) hx (IsManifold.chart_mem_maximalAtlas x) hψ ?_ fun v hv ↦ ?_
  · rw [heq, OpenPartialHomeomorph.rangeChart_source]
    exact Subset.rfl
  · -- In the two charts the inclusion is the identity of `E'`, followed by `L`.
    set w := ((chartAt H' x).extend J).symm v
    have hw : w ∈ (chartAt H' x).source := by
      rw [← (chartAt H' x).extend_source (I := J)]
      exact ((chartAt H' x).extend J).map_target hv
    have hwv : J (chartAt H' x w) = v := ((chartAt H' x).extend J).right_inv hv
    have hwe : J (chartAt H' x w) = e w := by
      rw [heq, OpenPartialHomeomorph.rangeChart_source] at hw
      rw [heq, OpenPartialHomeomorph.rangeChart_apply _ _ hw]
    -- By definition `ψ.extend I` is `e`, followed by `T` and `I`.
    calc (ψ.extend I) w = I (T (e w)) := rfl
      _ = L v := by rw [hT, ← hwe, hwv]

end RangeChart

section HalfSpaceChart

variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] {m : ℕ∞ω} [IsManifold I m M] {s : Set M}
  [ChartedSpace (EuclideanHalfSpace (n + 1)) s]

/-- **The inclusion of a regular domain is a smooth embedding.** If every chart of a charted space
on a subset `s` of an `(n + 1)`-manifold `M`, modelled on the half-space
`EuclideanHalfSpace (n + 1)`, is a half-space restriction of a chart satisfying
`OpenPartialHomeomorph.IsExtendTransChart` for `C^m`, then the inclusion `s → M` is a `C^m`
embedding, also at the boundary points of `s`. -/
theorem isSmoothEmbedding_subtypeVal_of_forall_mem_atlas_halfSpaceChart
    (hn : Module.finrank ℝ E = n + 1)
    (h : ∀ e ∈ atlas (EuclideanHalfSpace (n + 1)) s,
      ∃ (e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
        (he' : ∀ w ∈ e'.source, w ∈ s ↔ 0 ≤ e' w 0) (x : s),
        e'.IsExtendTransChart I m ∧ e = e'.halfSpaceChart he' x) :
    IsSmoothEmbedding (𝓡∂ (n + 1)) I m (Subtype.val : s → M) :=
  isSmoothEmbedding_subtypeVal_of_forall_mem_atlas_rangeChart
    (ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hn]))
    (forall_mem_atlas_rangeChart_of_halfSpaceChart h)

end HalfSpaceChart

end TauCeti
