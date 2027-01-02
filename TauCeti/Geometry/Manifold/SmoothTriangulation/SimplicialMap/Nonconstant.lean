/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.SimplicialMap.Orientation
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Manifold
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.OpenSimplex.Closure

/-!
# Non-constancy of orientation-preserving simplicial maps

An orientation-preserving simplicial map on a triangulated manifold of positive dimension
is non-constant on each nonempty open subset. Every such subset meets an open top simplex, where
the map has invertible differential. This applies in particular to the range of an open map.
-/

public section

open Set Module Filter AbstractSimplicialComplex
open TauCeti.Manifold.Orientation
open _root_.PreAbstractSimplicialComplex (SimplicialMap)
open scoped Manifold Topology

namespace TauCeti.IsOrientationPreservingSimplicialMap

variable {α β : Type*} [DecidableEq β] {A : AbstractSimplicialComplex α}
  {B : AbstractSimplicialComplex β} {s : SimplicialMap A.toPreAbstractSimplicialComplex
    B.toPreAbstractSimplicialComplex}
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {κM : Realization A ≃ₜ M}
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J 1 N] {κN : Realization B ≃ₜ N} {ι : Type*} [Fintype ι] [Nonempty ι]
  {oM : Manifold.Orientation I M ι} {oN : Manifold.Orientation J N ι}

/-- A map with nonempty open range has non-constant composite with an orientation-preserving
simplicial map out of a triangulated manifold of positive dimension. -/
theorem exists_ne_comp_of_isOpen_range
    (h : IsOrientationPreservingSimplicialMap oM oN κM κN s)
    {X : Type*} [Nonempty X]
    {q : X → M} (hq : IsOpen (range q)) :
    ∃ x y, (simplicialManifoldMap κM κN s ∘ q) x ≠ (simplicialManifoldMap κM κN s ∘ q) y := by
  let p := simplicialManifoldMap κM κN s
  obtain ⟨y, hyr⟩ := range_nonempty q
  obtain ⟨σ, hσ, hyσ⟩ := exists_card_eq_and_mem_image_range_faceInclusion I κM y
  have hy : y ∈ closure (κM '' {x : Realization A | x.val.support = σ.val}) := by
    rwa [← κM.image_closure, closure_setOf_support_eq]
  obtain ⟨z, hzr, hz⟩ := mem_closure_iff.mp hy (range q) hq hyr
  have hp : IsOrientationPreservingAt oM oN p z :=
    isOrientationPreservingSimplicialMap_iff.mp h σ hσ z hz
  have hinj := hp.isInvertible_mfderiv.injective
  have hrange := hq.mem_nhds hzr
  obtain ⟨x, _⟩ := hzr
  by_contra! hconst
  have heq : p =ᶠ[𝓝 z] fun _ ↦ p (q x) := by
    filter_upwards [hrange] with y hy
    obtain ⟨w, rfl⟩ := hy
    exact hconst w x
  have hzero : mfderiv I J p z = 0 := by
    rw [heq.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  have : Nontrivial (TangentSpace I z) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [oM.finrank_tangentSpace_eq z]
    exact Fintype.card_pos)
  obtain ⟨v, hv⟩ := _root_.exists_ne (0 : TangentSpace I z)
  exact hv (hinj (by simp [hzero]))

end TauCeti.IsOrientationPreservingSimplicialMap
