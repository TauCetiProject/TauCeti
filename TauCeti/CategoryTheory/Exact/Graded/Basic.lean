/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Equivalence
import TauCeti.CategoryTheory.EqToHom

/-!
# Graded exact categories

A *graded exact category* is a Quillen exact category equipped with a chosen internal grading
shift `{1}`: an autoequivalence of the underlying additive category which is an isomorphism of
exact categories, that is, whose functor and whose inverse are both conflation-exact.  The shift
is data, not a property, exactly as a pinning is: it is what gives the Grothendieck group of the
category its `ℤ`-action `[M] ↦ [M{1}]`.

Requiring the inverse to be conflation-exact is not automatic from requiring it of the functor.
An autoequivalence can enlarge the class of conflations strictly, in which case its inverse does
not induce the canonical inverse map on `K₀`.  The theorem
`TauCeti.ExactStructure.isConflationExact_inverse_iff_reflectsConflations`, proved alongside the
transport of exact structures, identifies the extra hypothesis with reflection of conflations,
which is the form in which it is usually checked.

## Main definitions

* `TauCeti.GradedExactStructure`: an exact structure together with a conflation-exact
  autoequivalence, the grading shift.
* `TauCeti.GradedExactStructure.split` and `TauCeti.GradedExactStructure.abelian`: the split
  exact structure and the canonical exact structure of an abelian category are graded by an
  arbitrary additive autoequivalence, no compatibility being needed in either case.
* `TauCeti.GradedConflationExact`: a graded conflation-exact functor, namely a conflation-exact
  functor together with a chosen commutation isomorphism with the two grading shifts.
* `TauCeti.GradedConflationExact.abelian`: an exact functor between abelian categories commuting
  with their grading shifts is graded conflation-exact.
* `TauCeti.GradedExactEquiv`: a graded exact equivalence, namely an equivalence whose functor and
  whose inverse are conflation-exact, carrying such a commutation isomorphism.

## Main results

* `TauCeti.GradedExactStructure.conflation_shift_iff`: a short complex is a conflation exactly
  when its shift is.

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1–69,
  <https://arxiv.org/abs/0811.1480>, Section 2, for the exact structures which the grading shift
  is required here to preserve and to reflect.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- A **graded exact structure** on an additive category: a Quillen exact structure together with
a chosen autoequivalence `{1}`, the *grading shift*, whose functor and whose inverse both preserve
the distinguished conflations.

The shift is data.  Conflation-exactness of both directions supplies mutually inverse maps on
Grothendieck groups induced by the shift and its inverse; see
`TauCeti.ExactStructure.isConflationExact_inverse_iff_reflectsConflations` for the reformulation
of the second hypothesis as reflection of conflations. -/
structure GradedExactStructure (C : Type u₁) [Category.{v₁} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] extends ExactStructure C where
  /-- The grading shift `{1}`, an autoequivalence of the underlying additive category. -/
  shift : C ≌ C
  /-- The grading shift is an additive functor. -/
  [shift_additive : shift.functor.Additive]
  /-- The grading shift preserves the distinguished conflations. -/
  shift_exact : toExactStructure.IsConflationExact toExactStructure shift.functor
  /-- The inverse grading shift preserves the distinguished conflations. -/
  shift_inverse_exact : toExactStructure.IsConflationExact toExactStructure shift.inverse

attribute [instance] GradedExactStructure.shift_additive

namespace GradedExactStructure

section Basic

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] (E : GradedExactStructure C)

/-- The grading shift of a graded exact structure reflects conflations. -/
theorem shift_reflectsConflations :
    E.toExactStructure.ReflectsConflations E.toExactStructure E.shift.functor :=
  ExactStructure.reflectsConflations_of_isConflationExact_inverse E.shift E.shift_inverse_exact

/-- The inverse grading shift of a graded exact structure reflects conflations. -/
theorem shift_inverse_reflectsConflations :
    E.toExactStructure.ReflectsConflations E.toExactStructure E.shift.inverse := by
  have : E.shift.symm.functor.Additive := inferInstanceAs E.shift.inverse.Additive
  exact ExactStructure.reflectsConflations_of_isConflationExact_inverse E.shift.symm E.shift_exact

/-- **A short complex is a conflation exactly when its shift is.**  This is the precise sense in
which the grading shift is an isomorphism of exact categories. -/
@[simp]
theorem conflation_shift_iff (S : ShortComplex C) :
    E.toExactStructure.Conflation (S.map E.shift.functor) ↔ E.toExactStructure.Conflation S :=
  ExactStructure.conflation_map_iff E.shift_exact E.shift_reflectsConflations S

/-- A short complex is a conflation exactly when its inverse shift is. -/
@[simp]
theorem conflation_shift_inverse_iff (S : ShortComplex C) :
    E.toExactStructure.Conflation (S.map E.shift.inverse) ↔ E.toExactStructure.Conflation S :=
  ExactStructure.conflation_map_iff E.shift_inverse_exact E.shift_inverse_reflectsConflations S

end Basic

section Construct

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C]

/-- Build a graded exact structure from a shift which both preserves and reflects conflations.
This is the form in which the hypothesis is usually available. -/
def ofReflects (E : ExactStructure C) (e : C ≌ C) [e.functor.Additive]
    (he : E.IsConflationExact E e.functor) (hr : E.ReflectsConflations E e.functor) :
    GradedExactStructure C where
  toExactStructure := E
  shift := e
  shift_exact := he
  shift_inverse_exact := ExactStructure.isConflationExact_inverse_of_reflectsConflations e hr

@[simp]
theorem ofReflects_toExactStructure (E : ExactStructure C) (e : C ≌ C) [e.functor.Additive]
    (he : E.IsConflationExact E e.functor) (hr : E.ReflectsConflations E e.functor) :
    (ofReflects E e he hr).toExactStructure = E :=
  -- `(rfl)` rather than `rfl`: a bare `rfl` proof would demand that `ofReflects` be `@[expose]`,
  -- and the projection lemmas are the supported interface instead.
  (rfl)

@[simp]
theorem ofReflects_shift (E : ExactStructure C) (e : C ≌ C) [e.functor.Additive]
    (he : E.IsConflationExact E e.functor) (hr : E.ReflectsConflations E e.functor) :
    (ofReflects E e he hr).shift = e :=
  (rfl)

variable (C) in
/-- The split exact structure, graded by an arbitrary additive autoequivalence: every additive
functor preserves split conflations, so no compatibility between the shift and the exact
structure has to be checked. -/
noncomputable def split (e : C ≌ C) [e.functor.Additive] : GradedExactStructure C where
  toExactStructure := ExactStructure.split C
  shift := e
  shift_exact := ExactStructure.isConflationExact_split e.functor
  shift_inverse_exact := ExactStructure.isConflationExact_split e.inverse

@[simp]
theorem split_toExactStructure (e : C ≌ C) [e.functor.Additive] :
    (split C e).toExactStructure = ExactStructure.split C :=
  (rfl)

@[simp]
theorem split_shift (e : C ≌ C) [e.functor.Additive] : (split C e).shift = e :=
  (rfl)

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]

variable (A) in
/-- The canonical exact structure of an abelian category, graded by an arbitrary additive
autoequivalence: an equivalence preserves all finite limits and colimits, so again no
compatibility has to be checked. -/
noncomputable def abelian (e : A ≌ A) [e.functor.Additive] : GradedExactStructure A where
  toExactStructure := ExactStructure.abelian A
  shift := e
  shift_exact := ExactStructure.isConflationExact_abelian e.functor
  shift_inverse_exact := ExactStructure.isConflationExact_abelian e.inverse

@[simp]
theorem abelian_toExactStructure (e : A ≌ A) [e.functor.Additive] :
    (abelian A e).toExactStructure = ExactStructure.abelian A :=
  (rfl)

@[simp]
theorem abelian_shift (e : A ≌ A) [e.functor.Additive] : (abelian A e).shift = e :=
  (rfl)

end Construct

end GradedExactStructure

/-- A **graded conflation-exact functor** between graded exact categories: a conflation-exact
functor together with a chosen isomorphism commuting it with the two grading shifts.

The commutation isomorphism is data rather than a property, since the induced `ℤ`-equivariance of
the map on Grothendieck groups is proved from it. -/
structure GradedConflationExact {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
    (E : GradedExactStructure C) (E' : GradedExactStructure D) (F : C ⥤ D) [F.Additive] where
  /-- The underlying functor is conflation-exact. -/
  isConflationExact : E.toExactStructure.IsConflationExact E'.toExactStructure F
  /-- The chosen isomorphism commuting the functor with the two grading shifts. -/
  commShift : E.shift.functor ⋙ F ≅ F ⋙ E'.shift.functor

namespace GradedConflationExact

variable {C : Type u₁} {D : Type u₂} {K : Type u₃}
variable [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
variable [Category.{v₃} K] [Preadditive K] [HasZeroObject K] [HasBinaryBiproducts K]
variable {E : GradedExactStructure C} {E' : GradedExactStructure D} {E'' : GradedExactStructure K}

/-- The identity functor is graded conflation-exact. -/
protected def id (E : GradedExactStructure C) : GradedConflationExact E E (𝟭 C) where
  isConflationExact := ExactStructure.IsConflationExact.id
  commShift := (Functor.rightUnitor _) ≪≫ (Functor.leftUnitor _).symm

/-- The shift-commutation isomorphism of the identity graded conflation-exact functor. -/
@[simp]
theorem id_commShift (E : GradedExactStructure C) :
    (GradedConflationExact.id E).commShift =
      (Functor.rightUnitor _) ≪≫ (Functor.leftUnitor _).symm :=
  (rfl)

/-- A composite of graded conflation-exact functors is graded conflation-exact, for the composed
commutation isomorphism. -/
protected def comp {F : C ⥤ D} {H : D ⥤ K} [F.Additive] [H.Additive]
    (h : GradedConflationExact E E' F) (h' : GradedConflationExact E' E'' H) :
    GradedConflationExact E E'' (F ⋙ H) where
  isConflationExact := h.isConflationExact.comp h'.isConflationExact
  commShift :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight h.commShift H ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F h'.commShift ≪≫
      (Functor.associator _ _ _).symm

/-- The shift-commutation isomorphism of a composite graded conflation-exact functor. -/
@[simp]
theorem comp_commShift {F : C ⥤ D} {H : D ⥤ K} [F.Additive] [H.Additive]
    (h : GradedConflationExact E E' F) (h' : GradedConflationExact E' E'' H) :
    (h.comp h').commShift =
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight h.commShift H ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F h'.commShift ≪≫
        (Functor.associator _ _ _).symm :=
  (rfl)

section Abelian

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {e : A ≌ A} [e.functor.Additive] {e' : B ≌ B} [e'.functor.Additive]

/-- An exact functor between abelian categories, together with an isomorphism commuting it with
chosen additive autoequivalences, is graded conflation-exact for the canonical exact structures
graded by those autoequivalences. -/
noncomputable def abelian (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (σ : e.functor ⋙ F ≅ F ⋙ e'.functor) :
    GradedConflationExact (GradedExactStructure.abelian A e) (GradedExactStructure.abelian B e')
      F where
  isConflationExact := ExactStructure.isConflationExact_abelian F
  commShift := σ

/-- The shift-commutation isomorphism of the graded conflation-exact functor induced by an exact
functor between abelian categories is the chosen one. The grading shifts are identified with `e`
and `e'` by `TauCeti.GradedExactStructure.abelian_shift`, which is why the components are
compared up to `eqToHom`. -/
@[simp]
theorem abelian_commShift_hom_app (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (σ : e.functor ⋙ F ≅ F ⋙ e'.functor) (X : A) :
    (abelian F σ).commShift.hom.app X =
      eqToHom (by simp) ≫ σ.hom.app X ≫ eqToHom (by simp) :=
  -- Inside this file both shifts unfold, so each `eqToHom` is definitionally an identity.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

end Abelian

end GradedConflationExact

/-- A **graded exact equivalence** between graded exact categories: an exact equivalence of the
underlying exact categories (`TauCeti.ExactEquiv`), whose functor and whose inverse are both
conflation-exact, together with a chosen isomorphism commuting the functor with the two grading
shifts.

Conflation-exactness of the inverse is again an extra hypothesis, for the reason recorded on
`TauCeti.GradedExactStructure`: it supplies the inverse map on Grothendieck groups induced by the
inverse functor. -/
structure GradedExactEquiv {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
    (E : GradedExactStructure C) (E' : GradedExactStructure D) extends
    ExactEquiv E.toExactStructure E'.toExactStructure where
  /-- The chosen isomorphism commuting the equivalence with the two grading shifts. -/
  commShift : E.shift.functor ⋙ equiv.functor ≅ equiv.functor ⋙ E'.shift.functor

namespace GradedExactEquiv

variable {C : Type u₁} {D : Type u₂} {K : Type u₃}
variable [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
variable [Category.{v₃} K] [Preadditive K] [HasZeroObject K] [HasBinaryBiproducts K]
variable {E : GradedExactStructure C} {E' : GradedExactStructure D} {E'' : GradedExactStructure K}

/-- The graded conflation-exact functor underlying a graded exact equivalence. -/
def toGradedConflationExact (h : GradedExactEquiv E E') :
    GradedConflationExact E E' h.equiv.functor where
  isConflationExact := h.isConflationExact
  commShift := h.commShift

/-- Passing to the underlying graded conflation-exact functor preserves the commutation
isomorphism. -/
@[simp]
theorem toGradedConflationExact_commShift (h : GradedExactEquiv E E') :
    h.toGradedConflationExact.commShift = h.commShift :=
  (rfl)

/-- The identity equivalence is a graded exact equivalence. -/
protected def refl (E : GradedExactStructure C) : GradedExactEquiv E E :=
  haveI : (CategoryTheory.Equivalence.refl (C := C)).functor.Additive :=
    inferInstanceAs (𝟭 C).Additive
  { equiv := CategoryTheory.Equivalence.refl
    isConflationExact := ExactStructure.IsConflationExact.id
    inverse_isConflationExact := ExactStructure.IsConflationExact.id
    commShift := Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm }

/-- The equivalence underlying the identity graded exact equivalence. -/
@[simp]
theorem refl_equiv (E : GradedExactStructure C) :
    (GradedExactEquiv.refl E).equiv = CategoryTheory.Equivalence.refl :=
  (rfl)

/-- The exact equivalence underlying the identity graded exact equivalence is the identity. -/
theorem refl_toExactEquiv (E : GradedExactStructure C) :
    (GradedExactEquiv.refl E).toExactEquiv = ExactEquiv.refl E.toExactStructure :=
  ExactEquiv.ext (by simp)

/-- The identity graded exact equivalence commutes with the shift by the canonical identity
morphism. -/
@[simp]
theorem refl_commShift_hom_app (E : GradedExactStructure C) (X : C) :
    (GradedExactEquiv.refl E).commShift.hom.app X = eqToHom (by simp) := by
  simp only [GradedExactEquiv.refl, Equivalence.refl_functor, Functor.comp_obj, Functor.id_obj,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.rightUnitor_hom_app,
    Functor.leftUnitor_inv_app, Category.comp_id]
  -- the remaining `eqToHom` is between definitionally equal objects, hence the identity
  exact (eqToHom_refl _ _).symm

/-- The inverse of a graded exact equivalence is a graded exact equivalence. -/
protected def symm (h : GradedExactEquiv E E') : GradedExactEquiv E' E :=
  haveI : h.equiv.symm.functor.Additive := inferInstanceAs h.equiv.inverse.Additive
  { equiv := h.equiv.symm
    isConflationExact := h.inverse_isConflationExact
    inverse_isConflationExact := h.isConflationExact
    commShift :=
      (Functor.leftUnitor (E'.shift.functor ⋙ h.equiv.inverse)).symm ≪≫
        Functor.isoWhiskerRight h.equiv.counitIso.symm
          (E'.shift.functor ⋙ h.equiv.inverse) ≪≫
        Functor.associator h.equiv.inverse h.equiv.functor
          (E'.shift.functor ⋙ h.equiv.inverse) ≪≫
        Functor.isoWhiskerLeft h.equiv.inverse
          (Functor.associator h.equiv.functor E'.shift.functor h.equiv.inverse).symm ≪≫
        Functor.isoWhiskerLeft h.equiv.inverse
          (Functor.isoWhiskerRight h.commShift.symm h.equiv.inverse) ≪≫
        Functor.isoWhiskerLeft h.equiv.inverse
          (Functor.associator E.shift.functor h.equiv.functor h.equiv.inverse) ≪≫
        (Functor.associator h.equiv.inverse E.shift.functor
          (h.equiv.functor ⋙ h.equiv.inverse)).symm ≪≫
        Functor.isoWhiskerLeft (h.equiv.inverse ⋙ E.shift.functor) h.equiv.unitIso.symm ≪≫
        Functor.associator h.equiv.inverse E.shift.functor (𝟭 C) ≪≫
        Functor.isoWhiskerLeft h.equiv.inverse (Functor.rightUnitor E.shift.functor) }

/-- The equivalence underlying the inverse of a graded exact equivalence. -/
@[simp]
theorem symm_equiv (h : GradedExactEquiv E E') : h.symm.equiv = h.equiv.symm :=
  (rfl)

/-- The exact equivalence underlying the inverse of a graded exact equivalence is the inverse of
its underlying exact equivalence. -/
theorem symm_toExactEquiv (h : GradedExactEquiv E E') :
    h.symm.toExactEquiv = h.toExactEquiv.symm :=
  ExactEquiv.ext (by simp)

/-- The shift commutation of the inverse equivalence is the inverse of the original commutation,
conjugated by the unit and counit of the equivalence. -/
@[simp]
theorem symm_commShift_hom_app (h : GradedExactEquiv E E') (X : D) :
    h.symm.commShift.hom.app X =
      eqToHom (by simp) ≫
        h.equiv.inverse.map (E'.shift.functor.map (h.equiv.counitIso.inv.app X)) ≫
        h.equiv.inverse.map (h.commShift.inv.app (h.equiv.inverse.obj X)) ≫
        h.equiv.unitIso.inv.app (E.shift.functor.obj (h.equiv.inverse.obj X)) ≫
        eqToHom (by simp) := by
  simp only [GradedExactEquiv.symm, Equivalence.symm_functor, Functor.comp_obj, Iso.trans_hom,
    Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
    Functor.id_obj, Functor.leftUnitor_inv_app, Functor.whiskerRight_app, Functor.comp_map,
    Functor.associator_hom_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
    Functor.rightUnitor_hom_app, Category.comp_id, Category.id_comp, eqToHom_naturality,
    eqToHom_refl]
  exact (eqToHom_self_comp _ _).symm

/-- A composite of graded exact equivalences is a graded exact equivalence, for the composed
commutation isomorphism. -/
protected def trans (h : GradedExactEquiv E E') (h' : GradedExactEquiv E' E'') :
    GradedExactEquiv E E'' :=
  haveI : (h.equiv.trans h'.equiv).functor.Additive :=
    inferInstanceAs (h.equiv.functor ⋙ h'.equiv.functor).Additive
  { equiv := h.equiv.trans h'.equiv
    isConflationExact := h.isConflationExact.comp h'.isConflationExact
    inverse_isConflationExact := h'.inverse_isConflationExact.comp h.inverse_isConflationExact
    commShift := (h.toGradedConflationExact.comp h'.toGradedConflationExact).commShift }

/-- The equivalence underlying a composite of graded exact equivalences. -/
@[simp]
theorem trans_equiv (h : GradedExactEquiv E E') (h' : GradedExactEquiv E' E'') :
    (h.trans h').equiv = h.equiv.trans h'.equiv :=
  (rfl)

/-- The exact equivalence underlying a composite of graded exact equivalences is the composite of
the underlying exact equivalences. -/
theorem trans_toExactEquiv (h : GradedExactEquiv E E') (h' : GradedExactEquiv E' E'') :
    (h.trans h').toExactEquiv = h.toExactEquiv.trans h'.toExactEquiv :=
  ExactEquiv.ext (by simp)

/-- The shift commutation of a composite equivalence composes the two shift commutations. -/
@[simp]
theorem trans_commShift_hom_app (h : GradedExactEquiv E E') (h' : GradedExactEquiv E' E'')
    (X : C) :
    (h.trans h').commShift.hom.app X =
      eqToHom (by simp) ≫ h'.equiv.functor.map (h.commShift.hom.app X) ≫
        h'.commShift.hom.app (h.equiv.functor.obj X) ≫ eqToHom (by simp) := by
  simp only [GradedExactEquiv.trans, Equivalence.trans_functor, Functor.comp_obj,
    GradedConflationExact.comp_commShift, toGradedConflationExact_commShift, Iso.trans_hom,
    Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.comp_id, Category.id_comp, eqToHom_naturality, eqToHom_refl]
  exact (eqToHom_self_comp _ _).symm

end GradedExactEquiv

end TauCeti
