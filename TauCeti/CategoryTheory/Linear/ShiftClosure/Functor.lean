/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.ShiftClosure.Shift

/-!
# Functoriality of formal internal shifts

A functor preserving the degree of homogeneous morphisms extends to the formal shift closures
by `X{a} ↦ (F X){a}`. It commutes with translation, preserves identities and composition of
functors, and remains linear or faithful when the original functor is.
-/

public section

open TauCeti

namespace CategoryTheory.Functor

universe v u v' u' v'' u'' w

variable {k : Type w} [CommRing k]
  {C : Type u} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [CategoryTheory.Linear k D]
  {E : Type u''} [Category.{v''} E] [Preadditive E] [CategoryTheory.Linear k E]
  (F : C ⥤ D) (G : HomGrading k C) (H : HomGrading k D)
  (hF : ∀ {X Y : C} {p : ℤ} {f : X ⟶ Y},
    f ∈ (G.hom X Y).piece p → F.map f ∈ (H.hom (F.obj X) (F.obj Y)).piece p)

/-- Restrict a degree-preserving functor to the degree-zero categories. -/
@[expose, implicit_reducible]
def mapDegreeZero : G.DegreeZero ⥤ H.DegreeZero where
  obj X := ⟨F.obj X.obj⟩
  map f := ⟨F.map f.val, hF f.property⟩
  map_id X := Subtype.ext (F.map_id X.obj)
  map_comp f g := Subtype.ext (F.map_comp f.val g.val)

@[simp] theorem mapDegreeZero_obj (X : G.DegreeZero) :
    (F.mapDegreeZero G H hF).obj X = ⟨F.obj X.obj⟩ := (rfl)

@[simp] theorem mapDegreeZero_map_val {X Y : G.DegreeZero} (f : X ⟶ Y) :
    ((F.mapDegreeZero G H hF).map f).val = F.map f.val := (rfl)

instance [F.Additive] : (F.mapDegreeZero G H hF).Additive where
  map_add := Subtype.ext F.map_add

instance [F.Linear k] : (F.mapDegreeZero G H hF).Linear k where
  map_smul f c := Subtype.ext (F.map_smul c f.val)

/-- Extend a degree-preserving functor to formal shifts. The object map computes on shifted
objects so that its morphisms have the expected source and target. -/
@[expose, implicit_reducible]
def mapGradedShiftClosure : GradedShiftClosure G ⥤ GradedShiftClosure H where
  obj X := ⟨F.obj X.obj, X.shift⟩
  map f := ⟨F.map f.val, hF f.property⟩
  map_id X := Subtype.ext (F.map_id X.obj)
  map_comp f g := Subtype.ext (F.map_comp f.val g.val)

@[simp] theorem mapGradedShiftClosure_obj (X : GradedShiftClosure G) :
    (F.mapGradedShiftClosure G H hF).obj X = ⟨F.obj X.obj, X.shift⟩ := (rfl)

/-- The extension applies the original functor to the underlying homogeneous morphism. -/
@[simp] theorem mapGradedShiftClosure_map_val {X Y : GradedShiftClosure G} (f : X ⟶ Y) :
    ((F.mapGradedShiftClosure G H hF).map f).val = F.map f.val := (rfl)

instance [F.Additive] : (F.mapGradedShiftClosure G H hF).Additive where
  map_add := Subtype.ext F.map_add

instance [F.Linear k] : (F.mapGradedShiftClosure G H hF).Linear k where
  map_smul f c := Subtype.ext (F.map_smul c f.val)

instance [F.Faithful] : (F.mapGradedShiftClosure G H hF).Faithful where
  map_injective h := by
    apply Subtype.ext
    apply F.map_injective
    simpa [mapGradedShiftClosure] using congrArg Subtype.val h

/-- Extension commutes with translation of formal shifts. -/
theorem mapGradedShiftClosure_comp_shiftFunctor (a : ℤ) :
    F.mapGradedShiftClosure G H hF ⋙ GradedShiftClosure.shiftFunctor H a =
      GradedShiftClosure.shiftFunctor G a ⋙ F.mapGradedShiftClosure G H hF := (rfl)

/-- Extending the identity functor gives the identity of the shift closure. -/
@[simp] theorem mapGradedShiftClosure_id :
    (𝟭 C).mapGradedShiftClosure G G (fun hf ↦ hf) = 𝟭 (GradedShiftClosure G) := (rfl)

/-- Extension respects composition of degree-preserving functors. -/
theorem mapGradedShiftClosure_comp (F' : D ⥤ E) (I : HomGrading k E)
    (hF' : ∀ {X Y : D} {p : ℤ} {f : X ⟶ Y},
      f ∈ (H.hom X Y).piece p → F'.map f ∈ (I.hom (F'.obj X) (F'.obj Y)).piece p) :
    (F ⋙ F').mapGradedShiftClosure G I (fun hf ↦ hF' (hF hf)) =
      F.mapGradedShiftClosure G H hF ⋙ F'.mapGradedShiftClosure H I hF' := (rfl)

end CategoryTheory.Functor
