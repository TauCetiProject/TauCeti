/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import TauCeti.CategoryTheory.Inserter.Small
public import TauCeti.CategoryTheory.Inserter.UniversalProperty

/-!
# Endofunctor algebras and coalgebras as inserters

An algebra for an endofunctor `T` is precisely an object of `Inserter T (𝟭 _)`, and a
coalgebra is precisely an object of `Inserter (𝟭 _) T`. This file constructs the
corresponding categorical equivalences. Both comparisons are strictly over the base category: the
forward and inverse functors compose with the inserter projection and the appropriate forgetful
functor to give equal functors.
The unit and counit components project to identity morphisms in the base. In particular the algebras
and the coalgebras of an endofunctor of an essentially small category form essentially small
categories.

## Main definitions

* `Endofunctor.Algebra.inserterEquivalence`
* `Endofunctor.Coalgebra.inserterEquivalence`

-/

public section

namespace CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C]

namespace Endofunctor.Algebra

variable (T : C ⥤ C)

/-- View an algebra for `T` as an object of the inserter of `T` and the identity functor. -/
@[expose]
def toInserter : Algebra T ⥤ Inserter T (𝟭 C) :=
  Inserter.lift T (𝟭 C) (forget T) { app A := A.str, naturality _ _ f := f.h }

/-- View an object of `Inserter T (𝟭 C)` as an algebra for `T`. -/
@[expose]
def ofInserter : Inserter T (𝟭 C) ⥤ Algebra T where
  obj X := { a := X.obj, str := X.hom }
  map f := { f := f.hom, h := f.comm }

@[simp]
lemma toInserter_obj_obj (A : Algebra T) : ((toInserter T).obj A).obj = A.a :=
  rfl

@[simp]
lemma toInserter_obj_hom (A : Algebra T) : ((toInserter T).obj A).hom = A.str :=
  rfl

@[simp]
lemma toInserter_map_hom {A B : Algebra T} (f : A ⟶ B) :
    ((toInserter T).map f).hom = f.f :=
  rfl

@[simp]
lemma ofInserter_obj_a (X : Inserter T (𝟭 C)) : ((ofInserter T).obj X).a = X.obj :=
  rfl

@[simp]
lemma ofInserter_obj_str (X : Inserter T (𝟭 C)) : ((ofInserter T).obj X).str = X.hom :=
  rfl

@[simp]
lemma ofInserter_map_f {X Y : Inserter T (𝟭 C)} (f : X ⟶ Y) :
    ((ofInserter T).map f).f = f.hom :=
  rfl

@[simp]
lemma ofInserter_toInserter_obj (A : Algebra T) :
    (ofInserter T).obj ((toInserter T).obj A) = A :=
  rfl

@[simp]
lemma toInserter_ofInserter_obj (X : Inserter T (𝟭 C)) :
    (toInserter T).obj ((ofInserter T).obj X) = X :=
  rfl

/-- The unit of the algebra/inserter equivalence. Every component is the identity on the underlying
algebra and on its carrier. -/
def inserterUnitIso : 𝟭 (Algebra T) ≅ toInserter T ⋙ ofInserter T :=
  Iso.refl _

/-- The counit of the algebra/inserter equivalence. Every component is the identity on the
underlying inserter object and on its carrier. -/
def inserterCounitIso : ofInserter T ⋙ toInserter T ≅ 𝟭 (Inserter T (𝟭 C)) :=
  Iso.refl _

@[simp]
lemma inserterUnitIso_hom_app_f (A : Algebra T) :
    ((inserterUnitIso T).hom.app A).f = 𝟙 A.a :=
  (rfl)

@[simp]
lemma inserterUnitIso_inv_app_f (A : Algebra T) :
    ((inserterUnitIso T).inv.app A).f = 𝟙 A.a :=
  (rfl)

@[simp]
lemma inserterCounitIso_hom_app_hom (X : Inserter T (𝟭 C)) :
    ((inserterCounitIso T).hom.app X).hom = 𝟙 X.obj :=
  (rfl)

@[simp]
lemma inserterCounitIso_inv_app_hom (X : Inserter T (𝟭 C)) :
    ((inserterCounitIso T).inv.app X).hom = 𝟙 X.obj :=
  (rfl)

/-- The category of algebras for `T` is equivalent to `Inserter T (𝟭 C)`. The two functors
and the unit and counit are the explicit identity-on-carriers constructions above. -/
@[expose]
def inserterEquivalence : Algebra T ≌ Inserter T (𝟭 C) where
  functor := toInserter T
  inverse := ofInserter T
  unitIso := inserterUnitIso T
  counitIso := inserterCounitIso T
  functor_unitIso_comp A := by
    apply Inserter.hom_ext
    -- At the carrier, both triangle factors reduce to identities by construction.
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp

@[simp]
lemma inserterEquivalence_functor : (inserterEquivalence T).functor = toInserter T :=
  rfl

@[simp]
lemma inserterEquivalence_inverse : (inserterEquivalence T).inverse = ofInserter T :=
  rfl

@[simp]
lemma inserterEquivalence_unitIso : (inserterEquivalence T).unitIso = inserterUnitIso T :=
  rfl

@[simp]
lemma inserterEquivalence_counitIso : (inserterEquivalence T).counitIso = inserterCounitIso T :=
  rfl

/-- The forward algebra/inserter comparison is strictly over the base category. -/
@[simp]
lemma toInserter_comp_proj : toInserter T ⋙ Inserter.proj T (𝟭 C) = forget T :=
  Inserter.lift_comp_proj ..

/-- The inverse algebra/inserter comparison is strictly over the base category. -/
@[simp]
lemma ofInserter_comp_forget : ofInserter T ⋙ forget T = Inserter.proj T (𝟭 C) :=
  rfl

/-- The algebras of an endofunctor of an essentially small category form an essentially small
category. -/
instance essentiallySmall_algebra [EssentiallySmall.{w} C] : EssentiallySmall.{w} (Algebra T) :=
  (essentiallySmall_congr (inserterEquivalence T)).2 inferInstance

end Endofunctor.Algebra

namespace Endofunctor.Coalgebra

variable (T : C ⥤ C)

/-- View a coalgebra for `T` as an object of the inserter of the identity functor and `T`. -/
@[expose]
def toInserter : Coalgebra T ⥤ Inserter (𝟭 C) T :=
  Inserter.lift (𝟭 C) T (forget T) { app X := X.str, naturality _ _ f := f.h.symm }

/-- View an object of `Inserter (𝟭 C) T` as a coalgebra for `T`. -/
@[expose]
def ofInserter : Inserter (𝟭 C) T ⥤ Coalgebra T where
  obj X := { V := X.obj, str := X.hom }
  map f := { f := f.hom, h := f.comm.symm }

@[simp]
lemma toInserter_obj_obj (X : Coalgebra T) : ((toInserter T).obj X).obj = X.V :=
  rfl

@[simp]
lemma toInserter_obj_hom (X : Coalgebra T) : ((toInserter T).obj X).hom = X.str :=
  rfl

@[simp]
lemma toInserter_map_hom {X Y : Coalgebra T} (f : X ⟶ Y) :
    ((toInserter T).map f).hom = f.f :=
  rfl

@[simp]
lemma ofInserter_obj_V (X : Inserter (𝟭 C) T) : ((ofInserter T).obj X).V = X.obj :=
  rfl

@[simp]
lemma ofInserter_obj_str (X : Inserter (𝟭 C) T) : ((ofInserter T).obj X).str = X.hom :=
  rfl

@[simp]
lemma ofInserter_map_f {X Y : Inserter (𝟭 C) T} (f : X ⟶ Y) :
    ((ofInserter T).map f).f = f.hom :=
  rfl

@[simp]
lemma ofInserter_toInserter_obj (X : Coalgebra T) :
    (ofInserter T).obj ((toInserter T).obj X) = X :=
  rfl

@[simp]
lemma toInserter_ofInserter_obj (X : Inserter (𝟭 C) T) :
    (toInserter T).obj ((ofInserter T).obj X) = X :=
  rfl

/-- The unit of the coalgebra/inserter equivalence. Every component is the identity on the
underlying coalgebra and on its carrier. -/
def inserterUnitIso : 𝟭 (Coalgebra T) ≅ toInserter T ⋙ ofInserter T :=
  Iso.refl _

/-- The counit of the coalgebra/inserter equivalence. Every component is the identity on the
underlying inserter object and on its carrier. -/
def inserterCounitIso : ofInserter T ⋙ toInserter T ≅ 𝟭 (Inserter (𝟭 C) T) :=
  Iso.refl _

@[simp]
lemma inserterUnitIso_hom_app_f (X : Coalgebra T) :
    ((inserterUnitIso T).hom.app X).f = 𝟙 X.V :=
  (rfl)

@[simp]
lemma inserterUnitIso_inv_app_f (X : Coalgebra T) :
    ((inserterUnitIso T).inv.app X).f = 𝟙 X.V :=
  (rfl)

@[simp]
lemma inserterCounitIso_hom_app_hom (X : Inserter (𝟭 C) T) :
    ((inserterCounitIso T).hom.app X).hom = 𝟙 X.obj :=
  (rfl)

@[simp]
lemma inserterCounitIso_inv_app_hom (X : Inserter (𝟭 C) T) :
    ((inserterCounitIso T).inv.app X).hom = 𝟙 X.obj :=
  (rfl)

/-- The category of coalgebras for `T` is equivalent to `Inserter (𝟭 C) T`. The two functors and
the unit and counit are the explicit identity-on-carriers constructions above. -/
@[expose]
def inserterEquivalence : Coalgebra T ≌ Inserter (𝟭 C) T where
  functor := toInserter T
  inverse := ofInserter T
  unitIso := inserterUnitIso T
  counitIso := inserterCounitIso T
  functor_unitIso_comp X := by
    apply Inserter.hom_ext
    -- At the carrier, both triangle factors reduce to identities by construction.
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp

@[simp]
lemma inserterEquivalence_functor : (inserterEquivalence T).functor = toInserter T :=
  rfl

@[simp]
lemma inserterEquivalence_inverse : (inserterEquivalence T).inverse = ofInserter T :=
  rfl

@[simp]
lemma inserterEquivalence_unitIso : (inserterEquivalence T).unitIso = inserterUnitIso T :=
  rfl

@[simp]
lemma inserterEquivalence_counitIso : (inserterEquivalence T).counitIso = inserterCounitIso T :=
  rfl

/-- The forward coalgebra/inserter comparison is strictly over the base category. -/
@[simp]
lemma toInserter_comp_proj : toInserter T ⋙ Inserter.proj (𝟭 C) T = forget T :=
  Inserter.lift_comp_proj ..

/-- The inverse coalgebra/inserter comparison is strictly over the base category. -/
@[simp]
lemma ofInserter_comp_forget : ofInserter T ⋙ forget T = Inserter.proj (𝟭 C) T :=
  rfl

/-- The coalgebras of an endofunctor of an essentially small category form an essentially small
category. -/
instance essentiallySmall_coalgebra [EssentiallySmall.{w} C] : EssentiallySmall.{w} (Coalgebra T) :=
  (essentiallySmall_congr (inserterEquivalence T)).2 inferInstance

end Endofunctor.Coalgebra

end CategoryTheory
