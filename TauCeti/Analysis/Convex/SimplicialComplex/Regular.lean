/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import TauCeti.Analysis.Convex.SimplicialComplex.Map
public import TauCeti.Geometry.Convex.Polytope.LowerFace
import TauCeti.Algebra.Order.Field.Pi
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Geometry.Convex.LinearProgramming.ConvexCombination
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
* `Geometry.SimplicialComplex.IsRegular.of_refines`: a complex with finitely many faces whose
  faces, inside each simplex of a regular complex, are lower faces of its vertices there for one
  common choice of heights, is regular.
* `Geometry.SimplicialComplex.ofHeights_congr`: `ofHeights` depends only on the heights of the
  points of the given set.
* `Geometry.SimplicialComplex.space_ofHeights`: the underlying space of `ofHeights` is the convex
  hull of the given set.
* `Set.Finite.exists_isRegular_vertices_eq`: every finite set is the vertex set of a regular
  triangulation of its convex hull.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, §1.1 for
  regular subdivisions, Lemma 2.1 for full regular triangulations, there obtained by pulling, and
  the lemma on regular refinements quoted in the proof of Theorem 4.11.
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

/-- Let `g` be a supporting affine function of a face `σ` of `K` for heights `ω`: below `ω` at the
vertices of `K`, with equality exactly at those of `σ`. At a convex combination of the points of a
face `s` of `K`, `g` is at most the combination of the heights, with equality exactly when the point
lies in the convex hull of `σ`. -/
private theorem apply_sum_smul_le_sum_mul {K : SimplicialComplex 𝕜 E} {s σ : Finset E}
    (hs : s ∈ K.faces) (hσ : σ ∈ K.faces) {g : E →ᵃ[𝕜] 𝕜}
    (hg : ∀ v ∈ K.vertices, g v ≤ ω v ∧ (g v = ω v ↔ v ∈ σ)) {μ : E → 𝕜}
    (hμ₀ : ∀ v ∈ s, 0 ≤ μ v) (hμ₁ : ∑ v ∈ s, μ v = 1) :
    g (∑ v ∈ s, μ v • v) ≤ ∑ v ∈ s, μ v * ω v ∧
      (g (∑ v ∈ s, μ v • v) = ∑ v ∈ s, μ v * ω v ↔
        ∑ v ∈ s, μ v • v ∈ convexHull 𝕜 (σ : Set E)) := by
  have hsK (v : E) (hv : v ∈ s) : v ∈ K.vertices := mem_vertices_of_mem_faces hs hv
  have hgx : g (∑ v ∈ s, μ v • v) = ∑ v ∈ s, μ v * g v := by
    simp [g.map_sum_smul_of_sum_eq_one _ _ hμ₁]
  refine ⟨hgx ▸ Finset.sum_le_sum fun v hv =>
    mul_le_mul_of_nonneg_left (hg v (hsK v hv)).1 (hμ₀ v hv), fun heq => ?_, fun hxσ => ?_⟩
  · -- The weights vanish at the points of `s` where `g` is below `ω`, which lie outside `σ`.
    refine convexHull_mono (fun v hv => ?_) (TauCeti.sum_smul_mem_convexHull_of_sum_mul_le hμ₀ hμ₁
      (fun v hv => (hg v (hsK v hv)).1) heq.ge)
    exact (hg v (hsK v hv.1)).2.1 hv.2
  · -- The points of `s` of nonzero weight lie in `σ`, where `g` equals `ω`.
    refine hgx.trans (Finset.sum_congr rfl fun v hv => ?_)
    by_cases h0 : μ v = 0
    · simp [h0]
    · rw [(hg v (hsK v hv)).2.2 (mem_of_sum_smul_mem_convexHull hs hσ hμ₀ hμ₁ hxσ hv h0)]

/-- **Regular refinements.** Let `K` be a regular complex, and `K'` a complex with finitely many
faces. Suppose that for some heights `ω'` every face `t` of `K'` is a lower face, for `ω'`, of the
vertices of `K'` in the convex hull of some face `s` of `K`; in particular `t` lies in that convex
hull. Then `K'` is regular.

The heights `ω'` are only compared inside one simplex of `K` at a time, and `K'` need not have the
underlying space of `K`. -/
theorem IsRegular.of_refines {K K' : SimplicialComplex 𝕜 E} (hK : K.IsRegular)
    (hK' : K'.faces.Finite) {ω' : E → 𝕜}
    (h : ∀ t ∈ K'.faces, ∃ s ∈ K.faces, (K'.vertices ∩ convexHull 𝕜 (s : Set E)).IsLowerFace ω' t) :
    K'.IsRegular := by
  classical
  obtain ⟨ω, hω⟩ := hK
  -- Write every vertex `x` of `K'` as a convex combination, with weights `μ x`, of the points of a
  -- face `S x` of `K`, and let `φ x` be the corresponding combination of the heights `ω`.
  have hvert (x : E) (hx : x ∈ K'.vertices) : ∃ s ∈ K.faces, ∃ μ : E → 𝕜, (∀ v ∈ s, 0 ≤ μ v) ∧
      ∑ v ∈ s, μ v = 1 ∧ ∑ v ∈ s, μ v • v = x := by
    obtain ⟨s, hs, hxs⟩ := h {x} (mem_vertices.1 hx)
    exact ⟨s, hs, Finset.mem_convexHull'.1 (hxs.subset (by simp)).2⟩
  choose! S hS μ hμ₀ hμ₁ hμ using hvert
  -- The vertices of `K'` in a simplex of `K` form a lower face for `φ`, so each face of `K'` is a
  -- lower face for `φ + ε * ω'` once `ε > 0` is small; finitely many faces allow one `ε`.
  have hfin := finite_vertices hK'
  have := hK'.to_subtype
  obtain ⟨δ, hδ, hsmall⟩ := TauCeti.exists_pos_forall_of_forall_exists_pos (ι := K'.faces)
    (p := fun t ε => K'.vertices.IsLowerFace (fun x => ∑ v ∈ S x, μ x v * ω v + ε * ω' x) t)
    fun ⟨t, ht⟩ => by
      obtain ⟨σ, hσ, hlow⟩ := h t ht
      obtain ⟨-, g, hg⟩ := Set.isLowerFace_iff_le.1 (hω σ hσ)
      have hB := hfin.subset (Set.inter_subset_left (t := convexHull 𝕜 (σ : Set E)))
      refine Set.IsLowerFace.exists_pos_forall_isLowerFace_add_mul (B := hB.toFinset) ?_ hfin
        (by rwa [hB.coe_toFinset])
      refine Set.isLowerFace_iff_le.2 ⟨by simp, g, fun x hx => ?_⟩
      have := apply_sum_smul_le_sum_mul (hS x hx) hσ hg (hμ₀ x hx) (hμ₁ x hx)
      rw [hμ x hx] at this
      simpa [hx] using this
  obtain ⟨ε, hε, hεδ⟩ := exists_between hδ
  exact ⟨_, fun t ht => hsmall ε hε hεδ ⟨t, ht⟩⟩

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
  finite_faces_of_finite_vertices (hA.subset vertices_ofHeights_subset)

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
