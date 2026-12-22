/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Homeomorph

/-!
# Vertex stars and links of a full subcomplex

Let `P ≤ K` be a subcomplex of an abstract simplicial complex, given as a precomplex, so that it
may omit vertices of `K`. Its polyhedron is the closed set of points of the realization of `K`
whose carriers are faces of `P`. At a vertex `v` of `P` at which `P` is full in `K`
(`PreAbstractSimplicialComplex.IsFullAt`), the closed star and the link of `v` in `P` are the
parts of the closed star and the link of `v` in `K` lying in that polyhedron. The open star needs
no such statement: positivity of the coordinate at `v` is read off in `K`.

Radial projection onto the link of `v` then preserves the polyhedron of `P` in both directions, so
the radial extension `closedStarMap` of a map of link pairs is a map of closed-star pairs. These
are the local identifications through which the link pair of a vertex controls how `P` sits in
`K` near it.

Fullness cannot be dropped. Let `K` be the edge `{a, b}`, and let `P` consist of the vertices
`{a}` and `{b}` only. The vertex `b` lies in the closed star of `a` in `K` and in the polyhedron of
`P`, but not in the closed star of `a` in `P`, which is the point `a`. Likewise radial projection
from `a` carries the midpoint of the edge, which is not in `P`, to the vertex `b`, which is.

## Main results

* `AbstractSimplicialComplex.setOf_support_mem_closedStar_eq` and
  `AbstractSimplicialComplex.setOf_support_mem_link_eq`: the closed star of a face and the link of
  a vertex in a full subcomplex are cut out of those in the ambient complex.
* `AbstractSimplicialComplex.support_starLinkProjection_mem_iff`: radial projection onto the
  link preserves the polyhedron of a full subcomplex in both directions.
* `AbstractSimplicialComplex.support_closedStarMap_mem_iff`: the radial extension of a map of
  link pairs is a map of closed-star pairs.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 2 (stars, links, and pseudo-radial projection) and Chapter 3 (full subcomplexes).
-/

public section

noncomputable section

open Set TauCeti.SetLike PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
  {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
  {P : PreAbstractSimplicialComplex ι} {Q : PreAbstractSimplicialComplex κ} {v : ι} {w : κ}

/-- In a subcomplex full at a vertex `v` of its face `σ`, the realized closed star of `σ` is the
part of the realized closed star in the ambient complex lying in the subcomplex. -/
theorem setOf_support_mem_closedStar_eq {σ : Finset ι} (hPK : P ≤ K.toPreAbstractSimplicialComplex)
    (hfull : P.IsFullAt K.toPreAbstractSimplicialComplex v) (hσ : σ ∈ P) (hvσ : v ∈ σ) :
    {x : Realization K | x.val.support ∈ closedStar P σ} =
      closedStarRealization K σ ∩ {x | x.val.support ∈ P} := by
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_closedStarRealization,
    closedStar_eq_inf_of_isFullAt hPK hfull hσ hvσ, mem_inf]

/-- In a subcomplex full at its vertex `v`, the realized link of `v` is the part of the geometric
link in the ambient complex lying in the subcomplex. -/
theorem setOf_support_mem_link_eq (hPK : P ≤ K.toPreAbstractSimplicialComplex)
    (hfull : P.IsFullAt K.toPreAbstractSimplicialComplex v) (hv : ({v} : Finset ι) ∈ P) :
    {x : Realization K | x.val.support ∈ link P {v}} =
      geometricLink K v ∩ {x | x.val.support ∈ P} := by
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_geometricLink_iff,
    link_eq_inf_of_isFullAt hPK hfull hv (Finset.mem_singleton_self v), mem_inf]

/-- Radial projection onto the link of a vertex `v` of a subcomplex full at `v` preserves the
polyhedron of the subcomplex in both directions. -/
theorem support_starLinkProjection_mem_iff
    (hfull : P.IsFullAt K.toPreAbstractSimplicialComplex v) (hv : ({v} : Finset ι) ∈ P)
    (x : puncturedClosedStar K v) :
    (starLinkProjection K v x).val.val.support ∈ P ↔ x.val.val.support ∈ P := by
  have hne : (x.val.val.support.erase v).Nonempty := by
    rw [← support_starLinkProjection]
    exact K.isRelLowerSet_faces.prop_of_mem (support_mem K _)
  rw [support_starLinkProjection]
  refine ⟨fun h => ?_, fun h => P.isRelLowerSet_faces.mem_of_le h (Finset.erase_subset _ _) hne⟩
  have hx : x.val.val.support ∪ {v} ∈ K :=
    (mem_closedStarRealization_iff K).mp ((mem_puncturedClosedStar K v _).mp x.property).1
  have hK : x.val.val.support.erase v ∪ {v} ∈ K := by
    rwa [Finset.erase_union_of_mem (Finset.mem_singleton_self v)]
  refine P.isRelLowerSet_faces.mem_of_le (hfull.union_mem hv (Finset.mem_singleton_self v) h hK) ?_
    (K.isRelLowerSet_faces.prop_of_mem (support_mem K x.val))
  simpa only [Finset.union_singleton] using Finset.insert_erase_subset v x.val.val.support

/-- **Radial extension of a map of link pairs.** If a map of geometric links carries the link
points of a subcomplex `P`, and only those, to the link points of a subcomplex `Q`, its radial
extension carries the closed-star points of `P`, and only those, to the closed-star points of
`Q`. Both subcomplexes are assumed full at the apexes. -/
theorem support_closedStarMap_mem_iff
    (hP : P.IsFullAt K.toPreAbstractSimplicialComplex v) (hv : ({v} : Finset ι) ∈ P)
    (hQ : Q.IsFullAt L.toPreAbstractSimplicialComplex w) (hw : ({w} : Finset κ) ∈ Q)
    {f : geometricLink K v → geometricLink L w}
    (hf : ∀ y, (f y).val.val.support ∈ Q ↔ y.val.val.support ∈ P)
    (x : closedStarRealization K {v}) :
    (closedStarMap f x).val.val.support ∈ Q ↔ x.val.val.support ∈ P := by
  by_cases hx : x.val.val v < 1
  · rw [closedStarMap_of_lt f x hx]
    exact (support_starLinkProjection_mem_iff hQ hw _).symm.trans <| by
      rw [starLinkProjection_starRay, hf, support_starLinkProjection_mem_iff hP hv]
  · rw [eq_starApex_of_not_lt K v hx, closedStarMap_starApex]
    simp [vertex_val, hv, hw]

end AbstractSimplicialComplex
