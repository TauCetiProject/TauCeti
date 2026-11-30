/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.ShiftClosure.Evaluation
public import TauCeti.CategoryTheory.Linear.ShiftClosure.Functor

/-!
# Extending graded functors to represented shifts

A degree-preserving functor extends to formal shifts whenever its target has represented
internal shifts. On the degree-zero category the extension recovers the original functor,
up to its chosen shift-zero comparisons. The extension is linear when the original functor
is linear.

The extension has a natural comparison with the original functor after forgetting degrees.
Its component at `X{a}` has degree `-a`, and its inverse has degree `a`. Any other functor
with such a comparison is uniquely isomorphic to the extension compatibly with that
comparison. This is a relative uniqueness statement: the homogeneous comparison is part
of the data, and ordinary functors on the degree-zero category alone need not determine an
extension on nonzero-degree morphisms.
-/

public section

open TauCeti CategoryTheory

namespace CategoryTheory.Functor

universe v u v' u' w

variable {k : Type w} [CommRing k]
  {C : Type u} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [CategoryTheory.Linear k D]
  (F : C ⥤ D) (G : HomGrading k C) (H : HomGrading k D)
  (hF : ∀ {X Y : C} {p : ℤ} {f : X ⟶ Y},
    f ∈ (G.hom X Y).piece p → F.map f ∈ (H.hom (F.obj X) (F.obj Y)).piece p)
  (S : ∀ X a, H.ShiftRepresentation X a)

/-- Extend a graded functor by evaluating the shifts in its target. The object map
computes so that morphism types expose their representing objects. -/
@[expose, implicit_reducible]
def extendGradedShiftClosure : GradedShiftClosure G ⥤ H.DegreeZero :=
  F.mapGradedShiftClosure G H hF ⋙ HomGrading.ShiftRepresentation.evaluation S

@[simp] theorem extendGradedShiftClosure_obj (X : GradedShiftClosure G) :
    (F.extendGradedShiftClosure G H hF S).obj X = ⟨(S (F.obj X.obj) X.shift).obj⟩ := (rfl)

/-- Extension conjugates the image of a homogeneous map by the target shift comparisons. -/
@[simp] theorem extendGradedShiftClosure_map_val {X Y : GradedShiftClosure G} (f : X ⟶ Y) :
    ((F.extendGradedShiftClosure G H hF S).map f).val =
      (S (F.obj X.obj) X.shift).iso.hom ≫ F.map f.val ≫
        (S (F.obj Y.obj) Y.shift).iso.inv := by
  simp only [extendGradedShiftClosure, Functor.comp_map,
    HomGrading.ShiftRepresentation.evaluation_map_val, mapGradedShiftClosure]

instance [F.Additive] : (F.extendGradedShiftClosure G H hF S).Additive :=
  inferInstanceAs (F.mapGradedShiftClosure G H hF ⋙
    HomGrading.ShiftRepresentation.evaluation S).Additive

instance [F.Linear k] : (F.extendGradedShiftClosure G H hF S).Linear k :=
  inferInstanceAs ((F.mapGradedShiftClosure G H hF ⋙
    HomGrading.ShiftRepresentation.evaluation S).Linear k)

/-- On unshifted objects the extension is the original degree-zero functor. -/
def inclusionExtendGradedShiftClosureIso :
    GradedShiftClosure.inclusion G ⋙ F.extendGradedShiftClosure G H hF S ≅
      F.mapDegreeZero G H hF :=
  NatIso.ofComponents (fun X ↦
    ({ hom := ⟨(S (F.obj X.obj) 0).iso.hom, by simpa using (S (F.obj X.obj) 0).hom_mem⟩
       inv := ⟨(S (F.obj X.obj) 0).iso.inv, (S (F.obj X.obj) 0).inv_mem⟩
       hom_inv_id := Subtype.ext (S (F.obj X.obj) 0).iso.hom_inv_id
       inv_hom_id := Subtype.ext (S (F.obj X.obj) 0).iso.inv_hom_id } :
      (⟨(S (F.obj X.obj) 0).obj⟩ : H.DegreeZero) ≅ ⟨F.obj X.obj⟩))
    (fun f ↦ Subtype.ext (by simp [Category.assoc, GradedShiftClosure.inclusion]))

@[simp] theorem inclusionExtendGradedShiftClosureIso_hom_app_val (X : G.DegreeZero) :
    ((F.inclusionExtendGradedShiftClosureIso G H hF S).hom.app X).val =
      (S (F.obj X.obj) 0).iso.hom := (rfl)

@[simp] theorem inclusionExtendGradedShiftClosureIso_inv_app_val (X : G.DegreeZero) :
    ((F.inclusionExtendGradedShiftClosureIso G H hF S).inv.app X).val =
      (S (F.obj X.obj) 0).iso.inv := (rfl)

/-- The comparison from the extension to the original functor after forgetting degrees. -/
def extendGradedShiftClosureForgetIso :
    F.extendGradedShiftClosure G H hF S ⋙ H.forget ≅ GradedShiftClosure.forget G ⋙ F :=
  NatIso.ofComponents (fun X ↦ (S (F.obj X.obj) X.shift).iso)
    (fun f ↦ by simp [Category.assoc])

@[simp] theorem extendGradedShiftClosureForgetIso_hom_app (X : GradedShiftClosure G) :
    (F.extendGradedShiftClosureForgetIso G H hF S).hom.app X =
      (S (F.obj X.obj) X.shift).iso.hom := (rfl)

@[simp] theorem extendGradedShiftClosureForgetIso_inv_app (X : GradedShiftClosure G) :
    (F.extendGradedShiftClosureForgetIso G H hF S).inv.app X =
      (S (F.obj X.obj) X.shift).iso.inv := (rfl)

/-- The comparison removing the shift has degree minus the shift. -/
theorem extendGradedShiftClosureForgetIso_hom_mem (X : GradedShiftClosure G) :
    (F.extendGradedShiftClosureForgetIso G H hF S).hom.app X ∈
      (H.hom ((F.extendGradedShiftClosure G H hF S).obj X).obj (F.obj X.obj)).piece
        (-X.shift) := by
  rw [extendGradedShiftClosureForgetIso_hom_app]
  exact (S (F.obj X.obj) X.shift).hom_mem

/-- The inverse comparison inserting the shift has degree equal to the shift. -/
theorem extendGradedShiftClosureForgetIso_inv_mem (X : GradedShiftClosure G) :
    (F.extendGradedShiftClosureForgetIso G H hF S).inv.app X ∈
      (H.hom (F.obj X.obj) ((F.extendGradedShiftClosure G H hF S).obj X).obj).piece
        X.shift := by
  rw [extendGradedShiftClosureForgetIso_inv_app]
  exact (S (F.obj X.obj) X.shift).inv_mem

variable (L : GradedShiftClosure G ⥤ H.DegreeZero)
  (q : L ⋙ H.forget ≅ GradedShiftClosure.forget G ⋙ F)
  (hq : ∀ X, q.hom.app X ∈ (H.hom (L.obj X).obj (F.obj X.obj)).piece (-X.shift))
  (hq' : ∀ X, q.inv.app X ∈ (H.hom (F.obj X.obj) (L.obj X).obj).piece X.shift)

/-- A homogeneous comparison identifies any extension with the chosen one. -/
def extendGradedShiftClosureUniqueIso : L ≅ F.extendGradedShiftClosure G H hF S :=
  NatIso.ofComponents (fun X ↦
    ({ hom := ⟨q.hom.app X ≫ (S (F.obj X.obj) X.shift).iso.inv, by
         simpa using H.comp_mem (hq X) (S (F.obj X.obj) X.shift).inv_mem⟩
       inv := ⟨(S (F.obj X.obj) X.shift).iso.hom ≫ q.inv.app X, by
         simpa using H.comp_mem (S (F.obj X.obj) X.shift).hom_mem (hq' X)⟩
       hom_inv_id := Subtype.ext (by simp [Category.assoc, HomGrading.forget])
       inv_hom_id := Subtype.ext (by simp [Category.assoc]) } :
        L.obj X ≅ (⟨(S (F.obj X.obj) X.shift).obj⟩ : H.DegreeZero)))
    (fun {X Y} f ↦ Subtype.ext (by
      have hn := q.hom.naturality f
      simp only [Functor.comp_map, HomGrading.forget_map, GradedShiftClosure.forget_map] at hn
      simpa only [HomGrading.val_comp, Subtype.coe_mk, extendGradedShiftClosure_map_val,
        Category.assoc, Iso.inv_hom_id_assoc] using congrArg
          (fun g ↦ g ≫ (S (F.obj Y.obj) Y.shift).iso.inv) hn))

@[simp] theorem extendGradedShiftClosureUniqueIso_hom_app_val (X : GradedShiftClosure G) :
    ((F.extendGradedShiftClosureUniqueIso G H hF S L q hq hq').hom.app X).val =
      q.hom.app X ≫ (S (F.obj X.obj) X.shift).iso.inv := (rfl)

@[simp] theorem extendGradedShiftClosureUniqueIso_inv_app_val (X : GradedShiftClosure G) :
    ((F.extendGradedShiftClosureUniqueIso G H hF S L q hq hq').inv.app X).val =
      (S (F.obj X.obj) X.shift).iso.hom ≫ q.inv.app X := (rfl)

include hq hq' in
/-- The canonical comparison is the unique natural isomorphism respecting the given
comparison with the original functor. -/
theorem existsUnique_extendGradedShiftClosure_iso :
    ∃! α : L ≅ F.extendGradedShiftClosure G H hF S,
      ∀ X, (α.hom.app X).val ≫ (S (F.obj X.obj) X.shift).iso.hom = q.hom.app X := by
  refine ⟨F.extendGradedShiftClosureUniqueIso G H hF S L q hq hq', ?_, ?_⟩
  · intro X
    simp [Category.assoc]
  · intro α hα
    ext X
    apply Subtype.ext
    apply (cancel_mono (S (F.obj X.obj) X.shift).iso.hom).mp
    simpa [Category.assoc] using hα X

end CategoryTheory.Functor
