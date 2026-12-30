/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice
import TauCeti.AlgebraicTopology.SimplicialSet.Op.Faces
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# CoCartesian edges and relative coslices

* `SSet.Edge.isCoCartesian_iff_rlp_coslice_restrictionMap` characterizes coCartesian edges
  for any map of simplicial sets by the trivial fibration condition on relative coslices.

## References

* J. Lurie, *Higher Topos Theory*, Remark 2.4.1.9.
* `SSet.Edge.isCartesian_iff` and `SSet.coslice.hasLiftingProperty_restrictionMap_iff_slice`.
-/

public section

universe u

open CategoryTheory MorphismProperty Simplicial

namespace SSet.Edge

variable {X S : SSet.{u}} {x y : X _⦋0⦌}

/-- Reversal identifies the lifting conditions for the two faces of a single edge. -/
private lemma rlp_op_edge_face_iff (p : X ⟶ S) (σ : Δ[1].op ⟶ X) :
    (monomorphisms SSet.{u}).rlp
      (slice.restrictionMap (stdSimplex.δ 0) p ((stdSimplex.opIso ⦋1⦌).inv ≫ σ)) ↔
    (monomorphisms SSet.{u}).rlp (slice.restrictionMap (opFunctor.map (stdSimplex.δ 1)) p σ) := by
  let e := stdSimplex.opIso.{u} ⦋1⦌
  let d := stdSimplex.opIso.{u} ⦋0⦌
  have h : stdSimplex.δ 0 ≫ e.inv = d.inv ≫ opFunctor.map (stdSimplex.δ 1) := by
    exact stdSimplex.δ_comp_opIso_inv 0
  constructor
  · intro H
    have H' := slice.rlp_restrictionMap_comp_left H
      (rlp_of_isIso _ (slice.restrictionMap e.inv p σ))
    rw [h] at H'
    have H'' := slice.rlp_restrictionMap_comp_left
      (rlp_of_isIso _ (slice.restrictionMap d.hom p _)) H'
    rwa [Iso.hom_inv_id_assoc] at H''
  · intro H
    have H' := slice.rlp_restrictionMap_comp_left
      (rlp_of_isIso _ (slice.restrictionMap d.inv p _)) H
    rw [← h] at H'
    have H'' := slice.rlp_restrictionMap_comp_left
      (σ := e.inv ≫ σ) (k := e.hom) (i := stdSimplex.δ 0 ≫ e.inv)
      (by rwa [Iso.hom_inv_id_assoc]) (rlp_of_isIso _ (slice.restrictionMap e.hom p _))
    have he : (stdSimplex.δ 0 ≫ e.inv) ≫ e.hom = stdSimplex.δ 0 := by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rwa [he] at H''

/-- An edge `f` is coCartesian over `p` exactly when restriction of relative coslices
along the source vertex of `f` has the right lifting property against all monomorphisms. -/
theorem isCoCartesian_iff_rlp_coslice_restrictionMap (f : Edge x y) (p : X ⟶ S) :
    f.IsCoCartesian p ↔ (monomorphisms SSet.{u}).rlp
      (coslice.restrictionMap (stdSimplex.δ 1) p (yonedaEquiv.symm f.edge)) := by
  rw [isCoCartesian_iff_isCartesian_opEquiv, isCartesian_iff, opEquiv_edge,
    ← stdSimplex.opIso_inv_comp_opFunctor_map_yonedaEquiv_symm]
  rw [rlp_op_edge_face_iff, ← rlp_monomorphisms_opFunctor_map_iff]
  exact (monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (coslice.opSliceRestrictionMapArrowIso _ _ _)

end SSet.Edge
