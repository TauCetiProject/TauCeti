/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import TauCeti.Analysis.Convex.SimplicialComplex.Map
public import TauCeti.Geometry.Convex.Polytope.LowerFace
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.LinearAlgebra.AffineSpace.AffineMap

/-!
# Regular simplicial complexes

A geometric simplicial complex is *regular* (or coherent) when for some heights all its faces are
lower faces (`Set.IsLowerFace`) of its lifted vertex set.

When `A` is finite and every lower face is affinely independent, the nonempty lower faces are the
faces of a regular simplicial complex, whose underlying space is the convex hull of `A`. Its
vertices are the points `a` of `A` for which `{a}` is a lower face, which need not be all of `A`.
The heights can be chosen so that every lower face is affinely independent and every singleton
`{a}` with `a ∈ A` is a lower face
(`Set.Finite.exists_forall_isLowerFace_singleton_and_forall_affineIndependent`). So every finite
set in a vector space over an ordered field is the vertex set of a regular triangulation of its
convex hull.

## Main definitions

* `Geometry.SimplicialComplex.IsRegular K`: the faces of `K` are lower faces of the vertex set of
  `K` for some heights.
* `Geometry.SimplicialComplex.ofHeights`: the complex of the nonempty lower faces of a finite set,
  for heights whose lower faces are affinely independent.

## Main statements

* `Geometry.SimplicialComplex.IsRegular.map`: the image of a regular complex under an affine map
  injective on the affine span of its vertices is regular.
* `Geometry.SimplicialComplex.ofHeights_congr`: `ofHeights` depends only on the heights of the
  points of the given set.
* `Geometry.SimplicialComplex.space_ofHeights`: the underlying space of `ofHeights` is the convex
  hull of the given set.
* `Set.Finite.exists_isRegular_vertices_eq`: every finite set is the vertex set of a regular
  triangulation of its convex hull.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, §1.1 for
  regular subdivisions and Lemma 2.1 for full regular triangulations, there obtained by pulling.
* J. A. De Loera, J. Rambau, F. Santos, *Triangulations*, Springer (2010), Chapter 2.
-/

public section

namespace Geometry.SimplicialComplex

/-- A geometric simplicial complex is regular, or coherent, when for some heights every face is a
lower face of the vertex set: an affine function equals the heights on the face and is strictly
below them at the other vertices. -/
def IsRegular {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (K : SimplicialComplex 𝕜 E) : Prop :=
  ∃ ω : E → 𝕜, ∀ s ∈ K.faces, K.vertices.IsLowerFace ω s

/-- The characterization of regular complexes by heights. -/
theorem isRegular_iff {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {K : SimplicialComplex 𝕜 E} :
    K.IsRegular ↔ ∃ ω : E → 𝕜, ∀ s ∈ K.faces, K.vertices.IsLowerFace ω s := Iff.rfl

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {A : Set E} {ω ω' : E → 𝕜}

/-- The image of a regular complex under an affine map is regular, when the map is injective on the
affine span of the vertices. An injective affine map satisfies this, so nonzero dilations and the
inclusion of a subspace preserve regularity. -/
theorem IsRegular.map {F : Type*} [AddCommGroup F] [Module 𝕜 F] {K : SimplicialComplex 𝕜 E}
    (hK : K.IsRegular) {f : E →ᵃ[𝕜] F} (hf : Set.InjOn f (affineSpan 𝕜 K.vertices))
    {hfK : Set.InjOn f K.space}
    {haff : ∀ s ∈ K.faces, ∃ g : E →ᵃ[𝕜] F, Set.EqOn f g (convexHull 𝕜 (s : Set E))} :
    (K.map f hfK haff).IsRegular := by
  classical
  obtain ⟨ω, hω⟩ := hK
  obtain ⟨r, hr⟩ := f.exists_leftInvOn_of_injOn hf
  refine ⟨ω ∘ r, fun t ht => ?_⟩
  obtain ⟨s, hs, hst⟩ := mem_map_faces.1 ht
  obtain rfl : s.image f = t := Finset.coe_injective (by rw [Finset.coe_image, hst])
  rw [vertices_map]
  exact (hω s hs).image (hr.mono (subset_affineSpan 𝕜 _))

/-- The nonempty lower faces of a finite set `A`, for heights whose lower faces are affinely
independent, form a geometric simplicial complex. -/
def ofHeights (hA : A.Finite) (ω : E → 𝕜)
    (hω : ∀ s, A.IsLowerFace ω s → AffineIndependent 𝕜 ((↑) : s → E)) :
    SimplicialComplex 𝕜 E where
  faces := {s | s.Nonempty ∧ A.IsLowerFace ω s}
  isRelLowerSet_faces _ hs := ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.of_subset hA (hω _ hs.2) hts⟩⟩
  indep hs := hω _ hs.2
  inter_subset_convexHull hs ht := (hs.2.convexHull_inter_convexHull ht.2).subset

variable {hA : A.Finite} {hω : ∀ s, A.IsLowerFace ω s → AffineIndependent 𝕜 ((↑) : s → E)}

/-- The faces of `ofHeights` are the nonempty lower faces. -/
@[simp]
theorem mem_faces_ofHeights {s : Finset E} :
    s ∈ (ofHeights hA ω hω).faces ↔ s.Nonempty ∧ A.IsLowerFace ω s := Iff.rfl

/-- The complex `ofHeights` depends only on the heights of the points of the given set. -/
theorem ofHeights_congr (h : Set.EqOn ω ω' A)
    {hω' : ∀ s, A.IsLowerFace ω' s → AffineIndependent 𝕜 ((↑) : s → E)} :
    ofHeights hA ω hω = ofHeights hA ω' hω' := by
  ext s
  simp only [mem_faces_ofHeights, h.isLowerFace_iff]

/-- The vertices of `ofHeights` are the points `x` for which `{x}` is a lower face. -/
@[simp]
theorem mem_vertices_ofHeights {x : E} :
    x ∈ (ofHeights hA ω hω).vertices ↔ A.IsLowerFace ω {x} := by
  simp [mem_vertices]

/-- The vertices of `ofHeights` are points of the given set. -/
theorem vertices_ofHeights_subset : (ofHeights hA ω hω).vertices ⊆ A := fun _ hx =>
  (mem_vertices_ofHeights.1 hx).subset (by simp)

/-- The complex `ofHeights` has finitely many faces. -/
@[simp]
theorem finite_faces_ofHeights : (ofHeights hA ω hω).faces.Finite :=
  hA.toFinset.powerset.finite_toSet.subset fun _ hs => Finset.mem_coe.2 <|
    Finset.mem_powerset.2 fun _ hx => hA.mem_toFinset.2 ((mem_faces_ofHeights.1 hs).2.subset hx)

/-- The underlying space of `ofHeights` is the convex hull of the given set. -/
@[simp]
theorem space_ofHeights : (ofHeights hA ω hω).space = convexHull 𝕜 A := by
  refine Set.Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact convexHull_mono (mem_faces_ofHeights.1 hs).2.subset hxs
  · obtain ⟨s, hs, hxs⟩ := hA.exists_isLowerFace_mem_convexHull ω hx
    exact mem_space_iff.2 ⟨s, mem_faces_ofHeights.2
      ⟨by simpa using convexHull_nonempty_iff.1 ⟨x, hxs⟩, hs⟩, hxs⟩

/-- The complex `ofHeights` is regular. -/
@[simp]
theorem isRegular_ofHeights : (ofHeights hA ω hω).IsRegular :=
  ⟨ω, fun _ hs => (mem_faces_ofHeights.1 hs).2.mono vertices_ofHeights_subset fun _ hx =>
    mem_vertices_of_mem_faces hs hx⟩

end Geometry.SimplicialComplex

namespace Set.Finite

open Geometry Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] {A : Set E}

/-- Every finite set is the vertex set of a regular triangulation of its convex hull with finitely
many faces. -/
theorem exists_isRegular_vertices_eq (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Module 𝕜 E] (hA : A.Finite) : ∃ K : SimplicialComplex 𝕜 E,
      K.faces.Finite ∧ K.vertices = A ∧ K.space = convexHull 𝕜 A ∧ K.IsRegular := by
  -- Choose heights for which the lower faces are affinely independent and every singleton `{a}`
  -- with `a ∈ A` is a lower face. The second condition makes every point of `A` a vertex.
  obtain ⟨ω, hsingle, hω⟩ :=
    hA.exists_forall_isLowerFace_singleton_and_forall_affineIndependent 𝕜
  exact ⟨ofHeights hA ω hω, finite_faces_ofHeights, vertices_ofHeights_subset.antisymm
    fun a ha => mem_vertices_ofHeights.2 (hsingle a ha), space_ofHeights, isRegular_ofHeights⟩

end Set.Finite
