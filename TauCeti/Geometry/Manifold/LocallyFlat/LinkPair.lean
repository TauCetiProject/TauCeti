/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Ball.Subcomplex
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic

/-!
# Standard link pairs give locally flat subcomplexes

Let `P ≤ K` be a full subcomplex of an abstract simplicial complex, given as a precomplex, and let
`F` and `F'` be real normed spaces. The *standard sphere pair* is the unit sphere of `F × F'`
(with its sup norm) together with its intersection with the slice `F × {0}`; for coordinate spaces
`F = ℝⁿ`, `F' = ℝᵏ` it is `(∂[-1, 1]ⁿ⁺ᵏ, ∂[-1, 1]ⁿ × {0})`, the pair `(Sⁿ⁺ᵏ⁻¹, Sⁿ⁻¹)`. If at
every vertex `v` of `P` the closed star of `v` in `K` is compact and the link pair
`(Lk_K v, Lk_P v)` is homeomorphic to the standard sphere pair, then the polyhedron of `P` is a
locally flat subspace of the polyhedron of `K`, with model `F × F'`.

The slice chart at a point of `P` is the ball model of the open star of a vertex of its carrier:
the radial extension of the link-pair homeomorphism identifies that open star with the open unit
ball of `F × F'`, carrying the part of `P` in the open star onto the part of the ball in
`F × {0}`. Fullness enters through `AbstractSimplicialComplex.openStarHomeomorphBall_mem_iff`.
This is the topological content of the PL criterion: no PL regularity of the charts is asserted,
and the converse is not claimed.

## Main results

* `AbstractSimplicialComplex.exists_isSliceChart_openStarRealization`: a link-pair homeomorphism
  onto a sphere pair `(S(E), S(E) ∩ W)`, at a vertex of a subcomplex full there with compact closed
  star, gives a slice chart for the subcomplex on the open star, with slice `W`.
* `AbstractSimplicialComplex.isLocallyFlat_openStar_of_linkPair`: a standard link pair at one
  vertex, where the subcomplex is full and the closed star compact, makes the part of the
  subcomplex in the open star of that vertex locally flat.
* `AbstractSimplicialComplex.isLocallyFlat_subtypeVal_of_linkPair`: standard link pairs and compact
  closed stars at every vertex make a full subcomplex locally flat.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 4 (link pairs and locally unknotted embeddings).
-/

public section

noncomputable section

open Set Metric Topology PreAbstractSimplicialComplex TauCeti

namespace AbstractSimplicialComplex

variable {ι E F F' : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {K : AbstractSimplicialComplex ι} {P : PreAbstractSimplicialComplex ι} {v : ι}

/-- **A link pair gives a slice chart.** Let `P` be full at its vertex `v`, with compact closed
star in `K`, and let a homeomorphism of the link of `v` onto the unit sphere of `E` carry the link
points of `P` exactly onto the sphere points of a linear subspace `W`. Then a chart on the open
star of `v`, onto the open unit ball and agreeing there with the open-star ball model, is a slice
chart for `P` with slice `W`. -/
theorem exists_isSliceChart_openStarRealization (hK : IsCompact (closedStarRealization K {v}))
    (hfull : P.IsFullAt K.toPreAbstractSimplicialComplex v) (hv : ({v} : Finset ι) ∈ P)
    {W : Submodule ℝ E} {e : geometricLink K v ≃ₜ sphere (0 : E) 1}
    (he : ∀ y, (e y : E) ∈ W ↔ y.val.val.support ∈ P) :
    ∃ c : OpenPartialHomeomorph (Realization K) E, c.source = openStarRealization K v ∧
      c.target = ball (0 : E) 1 ∧ (∀ x : openStarRealization K v,
        c x = openStarHomeomorphBall hK e x) ∧
      IsSliceChart c (W : Set E) {x | x.val.support ∈ P} := by
  obtain ⟨c, hs, ht, hc⟩ := OpenPartialHomeomorph.exists_source_eq_target_eq_of_homeomorph
    (K.isOpen_openStarRealization v) isOpen_ball (openStarHomeomorphBall hK e)
    ⟨vertex K v, by simp [mem_openStarRealization]⟩
  refine ⟨c, hs, ht, hc, isSliceChart_iff.mpr fun y hy => ?_⟩
  rw [hs] at hy
  rw [mem_ofPred_eq, SetLike.mem_coe, show c y = _ from hc ⟨y, hy⟩]
  exact (openStarHomeomorphBall_mem_iff hK hfull hv he ⟨y, hy⟩).symm

/-- **The PL criterion at one vertex.** Let `P` be full at its vertex `v`, with compact closed star
in `K`, and let the link pair `(Lk_K v, Lk_P v)` be homeomorphic to the standard sphere pair of
`F × F'`. Then the part of the polyhedron of `P` in the open star of `v` is locally flat in the
polyhedron of `K`, with model `F × F'`. -/
theorem isLocallyFlat_openStar_of_linkPair (hK : IsCompact (closedStarRealization K {v}))
    (hfull : P.IsFullAt K.toPreAbstractSimplicialComplex v) (hv : ({v} : Finset ι) ∈ P)
    {e : geometricLink K v ≃ₜ sphere (0 : F × F') 1}
    (he : ∀ y, (e y : F × F').2 = 0 ↔ y.val.val.support ∈ P) :
    IsLocallyFlat F F' (Subtype.val : {x : Realization K //
      x.val.support ∈ P ∧ x ∈ openStarRealization K v} → Realization K) := by
  obtain ⟨c, hs, -, -, hc⟩ := exists_isSliceChart_openStarRealization hK hfull hv
    (W := LinearMap.ker (LinearMap.snd ℝ F F')) (by simpa using he)
  rw [isLocallyFlat_iff]
  refine ⟨IsEmbedding.subtypeVal, fun x => ⟨c, by rw [hs]; exact x.property.2, fun y hy => ?_⟩⟩
  rw [hs] at hy
  rw [Subtype.range_coe_subtype, mem_ofPred_eq, and_iff_left hy]
  simpa using isSliceChart_iff.mp hc y (by rw [hs]; exact hy)

/-- **The PL criterion through link pairs.** Let `P ≤ K` be a subcomplex such that at every vertex
`v` of `P`, `P` is full in `K` at `v`, the closed star of `v` in `K` is compact, and the link pair
`(Lk_K v, Lk_P v)` is homeomorphic to the standard sphere pair of `F × F'`. Then the polyhedron of
`P` is locally flat in that of `K`, with model `F × F'`. -/
theorem isLocallyFlat_subtypeVal_of_linkPair
    (h : ∀ v, ({v} : Finset ι) ∈ P → P.IsFullAt K.toPreAbstractSimplicialComplex v ∧
      IsCompact (closedStarRealization K {v}) ∧
      ∃ e : geometricLink K v ≃ₜ sphere (0 : F × F') 1,
        ∀ y, (e y : F × F').2 = 0 ↔ y.val.val.support ∈ P) :
    IsLocallyFlat F F'
      (Subtype.val : {x : Realization K // x.val.support ∈ P} → Realization K) := by
  rw [isLocallyFlat_iff_isSliceEmbedding]
  refine ⟨IsEmbedding.subtypeVal, fun x => ?_⟩
  obtain ⟨v, hvx⟩ := (P.isRelLowerSet_faces x.property).1
  have hv : ({v} : Finset ι) ∈ P := singleton_mem_of_mem x.property hvx
  obtain ⟨hfull, hK, e, he⟩ := h v hv
  obtain ⟨c, hs, -, -, hc⟩ := exists_isSliceChart_openStarRealization hK hfull hv
    (W := LinearMap.ker (LinearMap.snd ℝ F F')) (by simpa using he)
  refine ⟨c, hs ▸ K.mem_openStarRealization_iff_mem_support.mpr hvx, ?_⟩
  rw [Subtype.range_coe_subtype]
  convert hc using 1
  ext z
  simp

end AbstractSimplicialComplex
