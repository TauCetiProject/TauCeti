/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.Basic
import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# Isomorphisms of filtered objects

A filtered isomorphism identifies step subobjects, the system of quotients, and the
cone of quotient projections. It preserves exhaustiveness, separation and completeness.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.FilteredObject

variable {C I : Type*} [Category* C] [Category* I] {F G : FilteredObject C I}

private noncomputable def subobjectOrderIso (e : F ≅ G) : Subobject F.X ≃o Subobject G.X :=
  Subobject.mapIsoToOrderIso ((forget (C := C) (I := I)).mapIso e)

private theorem subobjectOrderIso_step (e : F ≅ G) (i : I) :
    subobjectOrderIso e (F.step i) = G.step i := by
  rw [subobjectOrderIso, Subobject.mapIsoToOrderIso_apply, ← F.mk_stepι, Subobject.map_mk,
    ← G.mk_stepι]
  exact Subobject.mk_eq_mk_of_comm _ _ (asIso (e.hom.natTrans.app i)) (by
      simpa only [asIso_hom, Functor.mapIso_hom, forget_map] using e.hom.natTrans_app_stepι i)

/-- Exhaustiveness is preserved by filtered isomorphisms. -/
theorem IsExhaustive.of_iso (h : F.IsExhaustive) (e : F ≅ G) : G.IsExhaustive := by
  apply G.isExhaustive_iff.2
  intro S hS
  obtain ⟨R, rfl⟩ := (subobjectOrderIso e).surjective S
  have hR : R = ⊤ := F.isExhaustive_iff.1 h R fun i ↦ by
    apply (subobjectOrderIso e).le_iff_le.1
    rw [subobjectOrderIso_step]
    exact hS i
  rw [hR, OrderIso.map_top]

/-- Separation is preserved by filtered isomorphisms. -/
theorem IsSeparated.of_iso [HasZeroObject C] (h : F.IsSeparated) (e : F ≅ G) :
    G.IsSeparated := by
  apply G.isSeparated_iff.2
  intro S hS
  obtain ⟨R, rfl⟩ := (subobjectOrderIso e).surjective S
  have hR : R = ⊥ := F.isSeparated_iff.1 h R fun i ↦ by
    apply (subobjectOrderIso e).le_iff_le.1
    rw [subobjectOrderIso_step]
    exact hS i
  rw [hR, OrderIso.map_bot]

variable [HasZeroMorphisms C] [HasCokernels C]

private noncomputable def quotientStepIso (e : F ≅ G) (i : I) :
    F.quotientDiagram.obj i ≅ G.quotientDiagram.obj i :=
  cokernel.mapIso (F.stepι i) (G.stepι i) (asIso (e.hom.natTrans.app i))
    ((forget (C := C) (I := I)).mapIso e) (e.hom.natTrans_app_stepι i).symm

@[reassoc]
private theorem π_quotientStepIso_hom (e : F ≅ G) (i : I) :
    F.quotientCone.π.app i ≫ (quotientStepIso e i).hom =
      e.hom.hom ≫ G.quotientCone.π.app i := by
  simp only [quotientCone_π_app, quotientStepIso, cokernel.mapIso_hom, cokernel.map,
    Functor.mapIso_hom, forget_map]
  exact cokernel.π_desc (F.stepι i) _ _

/-- A filtered isomorphism induces a natural isomorphism of quotient diagrams. -/
noncomputable def quotientDiagramIso (e : F ≅ G) : F.quotientDiagram ≅ G.quotientDiagram :=
  NatIso.ofComponents (quotientStepIso e) fun {i j} f ↦ by
    apply (cancel_epi (cokernel.π (F.stepι i))).1
    -- Re-express the cokernel projection at its quotient diagram object.
    change F.quotientCone.π.app i ≫ F.quotientDiagram.map f ≫ (quotientStepIso e j).hom =
      F.quotientCone.π.app i ≫ (quotientStepIso e i).hom ≫ G.quotientDiagram.map f
    rw [F.quotientCone.w_assoc, π_quotientStepIso_hom, π_quotientStepIso_hom_assoc]
    exact ((Category.assoc _ _ _).trans (congrArg (e.hom.hom ≫ ·) (G.quotientCone.w f))).symm

/-- Completeness is preserved by filtered isomorphisms. -/
theorem IsComplete.of_iso (h : F.IsComplete) (e : F ≅ G) : G.IsComplete := by
  let q := quotientDiagramIso e
  have he : (Cone.postcompose q.hom).obj F.quotientCone ≅ G.quotientCone :=
    Cone.ext ((forget (C := C) (I := I)).mapIso e) fun j ↦ by
      -- Read the components after postcomposition through the quotient diagram isomorphism.
      change F.quotientCone.π.app j ≫ (quotientStepIso e j).hom =
        e.hom.hom ≫ G.quotientCone.π.app j
      exact π_quotientStepIso_hom e j
  exact IsComplete.mk (IsLimit.equivOfNatIsoOfIso q F.quotientCone G.quotientCone he h.isLimit)

end CategoryTheory.FilteredObject
