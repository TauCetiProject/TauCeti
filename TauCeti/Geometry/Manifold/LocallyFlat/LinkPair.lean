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
every vertex `v` of `P` the link pair `(Lk_K v, Lk_P v)` is homeomorphic to the standard sphere
pair, then the polyhedron of `P` is a locally flat subspace of the polyhedron of `K`, with model
`F × F'`.

The slice chart at a point of `P` is the ball model of the open star of a vertex of its carrier:
the radial extension of the link-pair homeomorphism identifies that open star with the open unit
ball of `F × F'`, carrying `P` onto `F × {0}`. Fullness enters through
`AbstractSimplicialComplex.openStarHomeomorphBall_mem_iff`. This is the topological content of the
PL criterion: no PL regularity of the charts is asserted, and the converse is not claimed.

## Main definitions

* `AbstractSimplicialComplex.openStarBallChart`: the chart on an open vertex star given by a
  homeomorphism of its link onto a unit sphere.

## Main results

* `AbstractSimplicialComplex.isSliceChart_openStarBallChart`: a standard link pair at a vertex of
  a subcomplex full there makes its open-star chart a slice chart for the subcomplex.
* `AbstractSimplicialComplex.isLocallyFlat_subtypeVal_of_linkPair`: standard link pairs at every
  vertex make a full subcomplex locally flat.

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

/-- The chart on the open star of `v` given by a homeomorphism of its link onto the unit sphere
of `E`: the open-star ball model, with values in `E`. -/
def openStarBallChart (hK : IsCompact (closedStarRealization K {v}))
    (e : geometricLink K v ≃ₜ sphere (0 : E) 1) : OpenPartialHomeomorph (Realization K) E := by
  letI : Nonempty (ball (0 : E) 1) := ⟨⟨0, by simp⟩⟩
  exact ((openStarHomeomorphBall hK e).toOpenPartialHomeomorph.trans
    (isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : ball (0 : E) 1 → E))).liftOpenEmbedding
    (K.isOpen_openStarRealization v).isOpenEmbedding_subtypeVal

variable (hK : IsCompact (closedStarRealization K {v}))

/-- The source of the open-star chart is the open star. -/
@[simp]
theorem openStarBallChart_source (e : geometricLink K v ≃ₜ sphere (0 : E) 1) :
    (openStarBallChart hK e).source = openStarRealization K v := by
  ext x
  simp [openStarBallChart]

/-- The target of the open-star chart is the open unit ball. -/
@[simp]
theorem openStarBallChart_target (e : geometricLink K v ≃ₜ sphere (0 : E) 1) :
    (openStarBallChart hK e).target = ball (0 : E) 1 := by
  ext x
  simp [openStarBallChart]

/-- On the open star, the chart is the open-star ball model. -/
theorem openStarBallChart_apply (e : geometricLink K v ≃ₜ sphere (0 : E) 1)
    (x : openStarRealization K v) :
    openStarBallChart hK e x.val = (openStarHomeomorphBall hK e x : E) := by
  unfold openStarBallChart
  rw [OpenPartialHomeomorph.liftOpenEmbedding_apply]
  rfl

/-- **A standard link pair gives a slice chart.** If `P` is full at its vertex `v` and a
homeomorphism of the link of `v` onto the unit sphere of `F × F'` carries the link points of `P`
exactly onto the slice `F × {0}`, the open-star chart flattens `P` onto `F × {0}`. -/
theorem isSliceChart_openStarBallChart
    (hfull : P.IsFullAt K.toPreAbstractSimplicialComplex v) (hv : ({v} : Finset ι) ∈ P)
    {e : geometricLink K v ≃ₜ sphere (0 : F × F') 1}
    (he : ∀ y, (e y : F × F').2 = 0 ↔ y.val.val.support ∈ P) :
    IsSliceChart (openStarBallChart hK e) ((univ : Set F) ×ˢ ({0} : Set F'))
      {x : Realization K | x.val.support ∈ P} := by
  rw [isSliceChart_iff]
  intro y hy
  rw [openStarBallChart_source] at hy
  have h := openStarHomeomorphBall_mem_iff hK (W := LinearMap.ker (LinearMap.snd ℝ F F'))
    hfull hv (by simpa using he) ⟨y, hy⟩
  rw [mem_ofPred_eq, openStarBallChart_apply hK e ⟨y, hy⟩]
  simpa [eq_comm] using h.symm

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
  have hv : ({v} : Finset ι) ∈ P := P.isRelLowerSet_faces.mem_of_le x.property
    (Finset.singleton_subset_iff.mpr hvx) (Finset.singleton_nonempty v)
  obtain ⟨hfull, hK, e, he⟩ := h v hv
  refine ⟨openStarBallChart hK e, ?_, ?_⟩
  · rw [openStarBallChart_source]
    exact K.mem_openStarRealization_iff_mem_support.mpr hvx
  · rw [Subtype.range_coe_subtype]
    exact isSliceChart_openStarBallChart hK hfull hv he

end AbstractSimplicialComplex
