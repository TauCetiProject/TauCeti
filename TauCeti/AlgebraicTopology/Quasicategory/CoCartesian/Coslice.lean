/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice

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
  have rlp_slice_of_iso {L K : SSet.{u}} (i : L ⟶ K) [IsIso i]
      (p : X ⟶ S) (σ : K ⟶ X) :
      (monomorphisms SSet.{u}).rlp (slice.restrictionMap i p σ) := by
    refine slice.rlp_restrictionMap_iff.mpr fun {A B} j _ a b c _ hab _ hbc ↦ ?_
    refine ⟨join.map (𝟙 B) (inv i) ≫ b, ?_, ?_, ?_⟩
    · rw [← join.map_comp_assoc, Category.comp_id, Category.id_comp]
      rw [← Category.id_comp j, ← Category.comp_id (inv i), join.map_comp_assoc, ← hab]
      simp only [← join.map_comp_assoc, Category.id_comp, IsIso.inv_hom_id,
        join.map_id, Category.id_comp]
    · simp only [← join.map_comp_assoc, Category.id_comp, IsIso.hom_inv_id,
        join.map_id, Category.id_comp]
    · rw [Category.assoc, hbc]
      simp only [← join.map_comp_assoc, Category.id_comp, IsIso.inv_hom_id,
        join.map_id, Category.id_comp]
  let e := stdSimplex.opIso.{u} ⦋1⦌
  let d := stdSimplex.opIso.{u} ⦋0⦌
  have h : stdSimplex.δ 0 ≫ e.inv = d.inv ≫ opFunctor.map (stdSimplex.δ 1) := by
    have hδ := stdSimplex.map_comp_opIso_inv.{u} (SimplexCategory.δ (0 : Fin 2))
    rw [SimplexCategory.rev_map_δ] at hδ
    exact hδ
  constructor
  · intro H
    have H' := slice.rlp_restrictionMap_comp_left H (rlp_slice_of_iso e.inv _ σ)
    rw [h] at H'
    have H'' := slice.rlp_restrictionMap_comp_left
      (rlp_slice_of_iso d.hom _ _) H'
    rwa [Iso.hom_inv_id_assoc] at H''
  · intro H
    have H' := slice.rlp_restrictionMap_comp_left (rlp_slice_of_iso d.inv _ _) H
    rw [← h] at H'
    have H'' := slice.rlp_restrictionMap_comp_left
      (σ := e.inv ≫ σ) (k := e.hom) (i := stdSimplex.δ 0 ≫ e.inv)
      (by rwa [Iso.hom_inv_id_assoc]) (rlp_slice_of_iso e.hom _ _)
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
  rw [rlp_op_edge_face_iff]
  constructor
  · intro H A B i hi
    have : Mono i := hi
    exact (coslice.hasLiftingProperty_restrictionMap_iff_slice i _ _ _).mpr
      (H _ inferInstance)
  · intro H A B i hi
    have : Mono i := hi
    let α := opFunctorCompOpFunctorIso
    rw [← HasLiftingProperty.iff_of_arrow_iso_left
      (Arrow.isoMk (α.app A) (α.app B) (α.hom.naturality i) :
        Arrow.mk (opFunctor.map (opFunctor.map i)) ≅ Arrow.mk i)]
    exact (coslice.hasLiftingProperty_restrictionMap_iff_slice _ _ _ _).mp
      (H _ inferInstance)

end SSet.Edge
