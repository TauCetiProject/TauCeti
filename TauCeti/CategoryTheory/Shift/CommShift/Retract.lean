/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Retracts of functors that commute with shifts

Let `F` be a retract of a functor `G : C ⥤ D` that commutes with shifts, and suppose that the
idempotent endomorphism `G ⟶ F ⟶ G` of `G` commutes with the shifts. Then `F` commutes with the
shifts, through the composites `F (X⟦a⟧) ⟶ G (X⟦a⟧) ≅ (G X)⟦a⟧ ⟶ (F X)⟦a⟧`, and this is the
structure for which the section `F ⟶ G` and the retraction `G ⟶ F` commute with the shifts. A
transformation between two such retracts commutes with the shifts as soon as the transformation
that it induces between the ambient functors does.

This generalizes Mathlib's `CategoryTheory.Functor.CommShift.ofIso` from isomorphisms to retracts.

## Main declarations

* `CategoryTheory.Functor.CommShift.ofRetract`: the structure on the retract;
* `CategoryTheory.Functor.CommShift.ofRetract_compatibility_i` and
  `CategoryTheory.Functor.CommShift.ofRetract_compatibility_r`: the section and the retraction
  commute with the shifts;
* `CategoryTheory.NatTrans.CommShift.of_retract`: the criterion for transformations.
-/

public section

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddMonoid A]
  [HasShift C A] [HasShift D A] {F G : C ⥤ D}

namespace Functor.CommShift

variable (r : Retract F G) [G.CommShift A] [NatTrans.CommShift (r.r ≫ r.i) A]

/-- The idempotent of `G` that cuts out `F` commutes with the shifts, on components. -/
@[reassoc]
private lemma commShiftIso_hom_app_comp_shift_map_r_comp_i (a : A) (X : C) :
    (G.commShiftIso a).hom.app X ≫ (r.r.app X)⟦a⟧' ≫ (r.i.app X)⟦a⟧' =
      r.r.app (X⟦a⟧) ≫ r.i.app (X⟦a⟧) ≫ (G.commShiftIso a).hom.app X := by
  simpa using NatTrans.shift_app_comm (r.r ≫ r.i) a X

/-- The comparison of `G`, followed by the retraction, absorbs the idempotent. -/
@[reassoc]
private lemma r_app_comp_i_app_comp_commShiftIso_hom_app (a : A) (X : C) :
    r.r.app (X⟦a⟧) ≫ r.i.app (X⟦a⟧) ≫ (G.commShiftIso a).hom.app X ≫ (r.r.app X)⟦a⟧' =
      (G.commShiftIso a).hom.app X ≫ (r.r.app X)⟦a⟧' := by
  rw [← commShiftIso_hom_app_comp_shift_map_r_comp_i_assoc, ← Functor.map_comp, r.retract_app,
    Functor.map_id, Category.comp_id]

/-- A retract `F` of a functor `G` that commutes with shifts commutes with the shifts if the
idempotent endomorphism `G ⟶ F ⟶ G` does. The comparison isomorphisms are the composites
`F (X⟦a⟧) ⟶ G (X⟦a⟧) ≅ (G X)⟦a⟧ ⟶ (F X)⟦a⟧`. -/
@[instance_reducible]
def ofRetract : F.CommShift A where
  commShiftIso a :=
    { hom := whiskerLeft _ r.i ≫ (G.commShiftIso a).hom ≫ whiskerRight r.r _
      inv := whiskerRight r.i _ ≫ (G.commShiftIso a).inv ≫ whiskerLeft _ r.r
      hom_inv_id := by
        ext X
        simp [commShiftIso_hom_app_comp_shift_map_r_comp_i_assoc]
      inv_hom_id := by
        ext X
        simp [r_app_comp_i_app_comp_commShiftIso_hom_app, ← Functor.map_comp] }
  commShiftIso_zero := by
    ext X
    have h := (shiftFunctorZero D A).inv.naturality (r.r.app X)
    dsimp at h
    simp [G.commShiftIso_zero, ← h]
  commShiftIso_add a b := by
    ext X
    have h := (shiftFunctorAdd D a b).inv.naturality (r.r.app X)
    dsimp at h
    -- The idempotent between the two comparisons is absorbed by the section on the left.
    have k : r.i.app ((X⟦a⟧)⟦b⟧) ≫ (G.commShiftIso b).hom.app (X⟦a⟧) ≫
        (r.r.app (X⟦a⟧))⟦b⟧' ≫ (r.i.app (X⟦a⟧))⟦b⟧' =
        r.i.app ((X⟦a⟧)⟦b⟧) ≫ (G.commShiftIso b).hom.app (X⟦a⟧) := by
      rw [commShiftIso_hom_app_comp_shift_map_r_comp_i, r.retract_app_assoc]
    simp [G.commShiftIso_add, ← h, reassoc_of% k]

lemma ofRetract_commShiftIso_hom_app (a : A) (X : C) :
    letI := ofRetract r (A := A)
    (F.commShiftIso a).hom.app X =
      r.i.app (X⟦a⟧) ≫ (G.commShiftIso a).hom.app X ≫ (r.r.app X)⟦a⟧' :=
  (rfl)

lemma ofRetract_commShiftIso_inv_app (a : A) (X : C) :
    letI := ofRetract r (A := A)
    (F.commShiftIso a).inv.app X =
      (r.i.app X)⟦a⟧' ≫ (G.commShiftIso a).inv.app X ≫ r.r.app (X⟦a⟧) :=
  (rfl)

/-- The section of a retract commutes with the shifts, for the structure `ofRetract`. -/
lemma ofRetract_compatibility_i :
    letI := ofRetract r (A := A)
    NatTrans.CommShift r.i A :=
  letI := ofRetract r (A := A)
  ⟨fun a ↦ by
    ext X
    simp [ofRetract_commShiftIso_hom_app, commShiftIso_hom_app_comp_shift_map_r_comp_i]⟩

/-- The retraction of a retract commutes with the shifts, for the structure `ofRetract`. -/
lemma ofRetract_compatibility_r :
    letI := ofRetract r (A := A)
    NatTrans.CommShift r.r A :=
  letI := ofRetract r (A := A)
  ⟨fun a ↦ by
    ext X
    simp [ofRetract_commShiftIso_hom_app, r_app_comp_i_app_comp_commShiftIso_hom_app]⟩

end Functor.CommShift

/-- Let `F` and `F'` be retracts of `G` and `G'`, compatibly with shifts. A transformation
`τ : F ⟶ F'` commutes with the shifts if the composite `G ⟶ F ⟶ F' ⟶ G'` does. -/
lemma NatTrans.CommShift.of_retract {F' G' : C ⥤ D} [F.CommShift A] [G.CommShift A]
    [F'.CommShift A] [G'.CommShift A] (r : Retract F G) (r' : Retract F' G')
    [NatTrans.CommShift r.i A] [NatTrans.CommShift r'.r A] (τ : F ⟶ F')
    [NatTrans.CommShift (r.r ≫ τ ≫ r'.i) A] : NatTrans.CommShift τ A := by
  have h : τ = r.i ≫ (r.r ≫ τ ≫ r'.i) ≫ r'.r := by simp
  rw [h]
  infer_instance

end CategoryTheory
