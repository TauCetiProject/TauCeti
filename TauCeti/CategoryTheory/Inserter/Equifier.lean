/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Endofunctor.Pointed
public import TauCeti.CategoryTheory.Inserter.UniversalProperty
public import TauCeti.CategoryTheory.ObjectProperty.Equifier.Basic
public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Algebra categories as equifiers in inserters

For an inserter object `X`, write `a` for its structure map. Algebras for a pointed endofunctor are
obtained by equifying `η_X ≫ a` with the identity; coalgebras for a copointed endofunctor are
obtained by equifying `a ≫ ε_X` with the identity.

Eilenberg–Moore algebras use a second pair, `μ_X ≫ a` and `T.map a ≫ a`, from
`T (T X)` to `X`. Eilenberg–Moore coalgebras use `a ≫ δ_X` and `a ≫ T.map a`, from `X` to
`T (T X)`. The joint equifier of the (co)unit pair and the (co)associativity pair is the category of
Eilenberg–Moore (co)algebras.

All four identifications are categorical equivalences over the base category: both the forward and
inverse functors commute strictly with the forgetful functors, and the unit and counit isomorphisms
have identity components.
-/

public section

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

namespace PointedEndofunctor.Algebra

variable (R : C ⥤ C) (η : 𝟭 C ⟶ R)

/-- At an inserter object `(X, a)`, the endomorphism whose equality with the identity is the
unit law is `η_X ≫ a`. -/
def unitEnd : Inserter.proj R (𝟭 C) ⟶ Inserter.proj R (𝟭 C) :=
  (Functor.rightUnitor _).inv ≫ Functor.whiskerLeft _ η ≫ Inserter.τ R (𝟭 C) ≫
    (Functor.rightUnitor _).hom

@[simp]
lemma unitEnd_app (X : Inserter R (𝟭 C)) :
    (unitEnd R η).app X = η.app X.obj ≫ X.hom := by
  simp [unitEnd]

/-- The property on `Inserter R (𝟭 C)` selecting pointed-endofunctor algebras. -/
def unitEquifier : ObjectProperty (Inserter R (𝟭 C)) :=
  NatTrans.equifier (unitEnd R η) (𝟙 _)

/-- The property `unitEquifier` is the equifier of `unitEnd` and the identity. -/
lemma unitEquifier_def : unitEquifier R η = NatTrans.equifier (unitEnd R η) (𝟙 _) :=
  (rfl)

/-- Membership in `unitEquifier` is precisely the defining unit equation. -/
@[simp]
lemma prop_unitEquifier_iff (X : Inserter R (𝟭 C)) :
    unitEquifier R η X ↔ η.app X.obj ≫ X.hom = 𝟙 X.obj := by
  -- Use the public equifier membership API; expose only the component of `unitEnd`.
  simp only [unitEquifier, NatTrans.prop_equifier_iff, unitEnd_app, NatTrans.id_app,
    Inserter.proj_obj]

/-- Introduce membership in the pointed-algebra equifier from its unit equation. -/
lemma prop_unitEquifier {X : Inserter R (𝟭 C)}
    (h : η.app X.obj ≫ X.hom = 𝟙 X.obj) : unitEquifier R η X :=
  (prop_unitEquifier_iff R η X).2 h

/-- Extract the unit equation from membership in the pointed-algebra equifier. -/
lemma unit_of_prop_unitEquifier {X : Inserter R (𝟭 C)} (h : unitEquifier R η X) :
    η.app X.obj ≫ X.hom = 𝟙 X.obj :=
  (prop_unitEquifier_iff R η X).1 h

/-- The forward functor from pointed-endofunctor algebras to their equifier. -/
@[expose]
def toUnitEquifier : PointedEndofunctor.Algebra R η ⥤ (unitEquifier R η).FullSubcategory :=
  (unitEquifier R η).lift
    (Inserter.lift R (𝟭 C) (forget R η) { app A := A.str, naturality _ _ f := f.comm })
    fun A ↦ prop_unitEquifier R η A.unit

/-- The inverse functor from the pointed-algebra equifier. -/
@[expose]
def ofUnitEquifier : (unitEquifier R η).FullSubcategory ⥤ PointedEndofunctor.Algebra R η where
  obj X :=
    { obj := X.obj.obj
      str := X.obj.hom
      unit := unit_of_prop_unitEquifier R η X.property }
  map f := ⟨f.hom.hom, f.hom.comm⟩

@[simp]
lemma toUnitEquifier_obj_obj_obj (A : PointedEndofunctor.Algebra R η) :
    ((toUnitEquifier R η).obj A).obj.obj = A.obj :=
  rfl

@[simp]
lemma toUnitEquifier_obj_obj_hom (A : PointedEndofunctor.Algebra R η) :
    ((toUnitEquifier R η).obj A).obj.hom = A.str :=
  rfl

@[simp]
lemma toUnitEquifier_map_hom_hom {A B : PointedEndofunctor.Algebra R η} (f : A ⟶ B) :
    ((toUnitEquifier R η).map f).hom.hom = f.f :=
  rfl

@[simp]
lemma ofUnitEquifier_obj_obj (X : (unitEquifier R η).FullSubcategory) :
    ((ofUnitEquifier R η).obj X).obj = X.obj.obj :=
  rfl

@[simp]
lemma ofUnitEquifier_obj_str (X : (unitEquifier R η).FullSubcategory) :
    ((ofUnitEquifier R η).obj X).str = X.obj.hom :=
  rfl

@[simp]
lemma ofUnitEquifier_map_f {X Y : (unitEquifier R η).FullSubcategory} (f : X ⟶ Y) :
    ((ofUnitEquifier R η).map f).f = f.hom.hom :=
  rfl

/-- The unit of the pointed-algebra/equifier equivalence, with identity components. -/
def toOfUnitEquifierIso : 𝟭 (PointedEndofunctor.Algebra R η) ≅
    toUnitEquifier R η ⋙ ofUnitEquifier R η :=
  Iso.refl _

/-- The counit of the pointed-algebra/equifier equivalence, with identity components. -/
def ofToUnitEquifierIso : ofUnitEquifier R η ⋙ toUnitEquifier R η ≅
    𝟭 (unitEquifier R η).FullSubcategory :=
  Iso.refl _

@[simp]
lemma toOfUnitEquifierIso_hom_app_f (A : PointedEndofunctor.Algebra R η) :
    ((toOfUnitEquifierIso R η).hom.app A).f = 𝟙 A.obj :=
  (rfl)

@[simp]
lemma toOfUnitEquifierIso_inv_app_f (A : PointedEndofunctor.Algebra R η) :
    ((toOfUnitEquifierIso R η).inv.app A).f = 𝟙 A.obj :=
  (rfl)

@[simp]
lemma ofToUnitEquifierIso_hom_app_hom_hom (X : (unitEquifier R η).FullSubcategory) :
    ((ofToUnitEquifierIso R η).hom.app X).hom.hom = 𝟙 X.obj.obj :=
  (rfl)

@[simp]
lemma ofToUnitEquifierIso_inv_app_hom_hom (X : (unitEquifier R η).FullSubcategory) :
    ((ofToUnitEquifierIso R η).inv.app X).hom.hom = 𝟙 X.obj.obj :=
  (rfl)

/-- Pointed-endofunctor algebras are equivalent to their equifier in the endofunctor inserter. -/
@[expose]
def unitEquifierEquivalence : PointedEndofunctor.Algebra R η ≌
    (unitEquifier R η).FullSubcategory where
  functor := toUnitEquifier R η
  inverse := ofUnitEquifier R η
  unitIso := toOfUnitEquifierIso R η
  counitIso := ofToUnitEquifierIso R η
  functor_unitIso_comp A := by
    -- Both factors have identities as underlying morphisms.
    exact ObjectProperty.hom_ext _ <| Inserter.hom_ext <| Category.comp_id (𝟙 A.obj)

/-- The forward equivalence functor is strictly compatible with both forgetful functors to `C`. -/
@[simp]
lemma toUnitEquifier_comp_ι_comp_proj : toUnitEquifier R η ⋙
    (unitEquifier R η).ι ⋙ Inserter.proj R (𝟭 C) = forget R η :=
  rfl

/-- The inverse equivalence functor is strictly compatible with both forgetful functors to `C`. -/
@[simp]
lemma ofUnitEquifier_comp_forget : ofUnitEquifier R η ⋙ forget R η =
    (unitEquifier R η).ι ⋙ Inserter.proj R (𝟭 C) :=
  rfl

@[simp]
lemma unitEquifierEquivalence_functor : (unitEquifierEquivalence R η).functor =
    toUnitEquifier R η :=
  rfl

@[simp]
lemma unitEquifierEquivalence_inverse : (unitEquifierEquivalence R η).inverse =
    ofUnitEquifier R η :=
  rfl

@[simp]
lemma unitEquifierEquivalence_unitIso : (unitEquifierEquivalence R η).unitIso =
    toOfUnitEquifierIso R η :=
  rfl

@[simp]
lemma unitEquifierEquivalence_counitIso : (unitEquifierEquivalence R η).counitIso =
    ofToUnitEquifierIso R η :=
  rfl

end PointedEndofunctor.Algebra

namespace CopointedEndofunctor.Coalgebra

variable (L : C ⥤ C) (ε : L ⟶ 𝟭 C)

/-- At an inserter object `(X, a)`, the endomorphism whose equality with the identity is the
counit law is `a ≫ ε_X`. -/
def counitEnd : Inserter.proj (𝟭 C) L ⟶ Inserter.proj (𝟭 C) L :=
  (Functor.rightUnitor _).inv ≫ Inserter.τ (𝟭 C) L ≫ Functor.whiskerLeft _ ε ≫
    (Functor.rightUnitor _).hom

@[simp]
lemma counitEnd_app (X : Inserter (𝟭 C) L) :
    (counitEnd L ε).app X = X.hom ≫ ε.app X.obj := by
  simp [counitEnd]

/-- The property on `Inserter (𝟭 C) L` selecting copointed-endofunctor coalgebras. -/
def counitEquifier : ObjectProperty (Inserter (𝟭 C) L) :=
  NatTrans.equifier (counitEnd L ε) (𝟙 _)

/-- The property `counitEquifier` is the equifier of `counitEnd` and the identity. -/
lemma counitEquifier_def : counitEquifier L ε = NatTrans.equifier (counitEnd L ε) (𝟙 _) :=
  (rfl)

/-- Membership in `counitEquifier` is precisely the defining counit equation. -/
@[simp]
lemma prop_counitEquifier_iff (X : Inserter (𝟭 C) L) :
    counitEquifier L ε X ↔ X.hom ≫ ε.app X.obj = 𝟙 X.obj := by
  -- Use the public equifier membership API; expose only the component of `counitEnd`.
  simp only [counitEquifier, NatTrans.prop_equifier_iff, counitEnd_app, NatTrans.id_app,
    Inserter.proj_obj]

/-- Introduce membership in the copointed-coalgebra equifier from its counit equation. -/
lemma prop_counitEquifier {X : Inserter (𝟭 C) L}
    (h : X.hom ≫ ε.app X.obj = 𝟙 X.obj) : counitEquifier L ε X :=
  (prop_counitEquifier_iff L ε X).2 h

/-- Extract the counit equation from membership in the copointed-coalgebra equifier. -/
lemma counit_of_prop_counitEquifier {X : Inserter (𝟭 C) L} (h : counitEquifier L ε X) :
    X.hom ≫ ε.app X.obj = 𝟙 X.obj :=
  (prop_counitEquifier_iff L ε X).1 h

/-- The forward functor from copointed-endofunctor coalgebras to their equifier. -/
@[expose]
def toCounitEquifier : CopointedEndofunctor.Coalgebra L ε ⥤
    (counitEquifier L ε).FullSubcategory :=
  -- The naturality equation is the reverse of the coalgebra morphism equation.
  (counitEquifier L ε).lift
    (Inserter.lift (𝟭 C) L (forget L ε) { app A := A.str, naturality _ _ f := f.comm.symm })
    fun A ↦ prop_counitEquifier L ε A.counit

/-- The inverse functor from the copointed-coalgebra equifier. -/
@[expose]
def ofCounitEquifier : (counitEquifier L ε).FullSubcategory ⥤
    CopointedEndofunctor.Coalgebra L ε where
  obj X :=
    { obj := X.obj.obj
      str := X.obj.hom
      counit := counit_of_prop_counitEquifier L ε X.property }
  map f :=
    { f := f.hom.hom
      comm := by
        simpa only [Functor.id_map] using f.hom.comm.symm }

@[simp]
lemma toCounitEquifier_obj_obj_obj (A : CopointedEndofunctor.Coalgebra L ε) :
    ((toCounitEquifier L ε).obj A).obj.obj = A.obj :=
  rfl

@[simp]
lemma toCounitEquifier_obj_obj_hom (A : CopointedEndofunctor.Coalgebra L ε) :
    ((toCounitEquifier L ε).obj A).obj.hom = A.str :=
  rfl

@[simp]
lemma toCounitEquifier_map_hom_hom {A B : CopointedEndofunctor.Coalgebra L ε} (f : A ⟶ B) :
    ((toCounitEquifier L ε).map f).hom.hom = f.f :=
  rfl

@[simp]
lemma ofCounitEquifier_obj_obj (X : (counitEquifier L ε).FullSubcategory) :
    ((ofCounitEquifier L ε).obj X).obj = X.obj.obj :=
  rfl

@[simp]
lemma ofCounitEquifier_obj_str (X : (counitEquifier L ε).FullSubcategory) :
    ((ofCounitEquifier L ε).obj X).str = X.obj.hom :=
  rfl

@[simp]
lemma ofCounitEquifier_map_f {X Y : (counitEquifier L ε).FullSubcategory} (f : X ⟶ Y) :
    ((ofCounitEquifier L ε).map f).f = f.hom.hom :=
  rfl

/-- The unit of the copointed-coalgebra/equifier equivalence, with identity components. -/
def toOfCounitEquifierIso : 𝟭 (CopointedEndofunctor.Coalgebra L ε) ≅
    toCounitEquifier L ε ⋙ ofCounitEquifier L ε :=
  Iso.refl _

/-- The counit of the copointed-coalgebra/equifier equivalence, with identity components. -/
def ofToCounitEquifierIso : ofCounitEquifier L ε ⋙ toCounitEquifier L ε ≅
    𝟭 (counitEquifier L ε).FullSubcategory :=
  Iso.refl _

@[simp]
lemma toOfCounitEquifierIso_hom_app_f (A : CopointedEndofunctor.Coalgebra L ε) :
    ((toOfCounitEquifierIso L ε).hom.app A).f = 𝟙 A.obj :=
  (rfl)

@[simp]
lemma toOfCounitEquifierIso_inv_app_f (A : CopointedEndofunctor.Coalgebra L ε) :
    ((toOfCounitEquifierIso L ε).inv.app A).f = 𝟙 A.obj :=
  (rfl)

@[simp]
lemma ofToCounitEquifierIso_hom_app_hom_hom (X : (counitEquifier L ε).FullSubcategory) :
    ((ofToCounitEquifierIso L ε).hom.app X).hom.hom = 𝟙 X.obj.obj :=
  (rfl)

@[simp]
lemma ofToCounitEquifierIso_inv_app_hom_hom (X : (counitEquifier L ε).FullSubcategory) :
    ((ofToCounitEquifierIso L ε).inv.app X).hom.hom = 𝟙 X.obj.obj :=
  (rfl)

/-- Copointed-endofunctor coalgebras are equivalent to their equifier in the inserter. -/
@[expose]
def counitEquifierEquivalence : CopointedEndofunctor.Coalgebra L ε ≌
    (counitEquifier L ε).FullSubcategory where
  functor := toCounitEquifier L ε
  inverse := ofCounitEquifier L ε
  unitIso := toOfCounitEquifierIso L ε
  counitIso := ofToCounitEquifierIso L ε
  functor_unitIso_comp A := by
    -- Both factors have identities as underlying morphisms.
    exact ObjectProperty.hom_ext _ <| Inserter.hom_ext <| Category.comp_id (𝟙 A.obj)

/-- The forward equivalence functor is strictly compatible with both forgetful functors to `C`. -/
@[simp]
lemma toCounitEquifier_comp_ι_comp_proj : toCounitEquifier L ε ⋙
    (counitEquifier L ε).ι ⋙ Inserter.proj (𝟭 C) L = forget L ε :=
  rfl

/-- The inverse equivalence functor is strictly compatible with both forgetful functors to `C`. -/
@[simp]
lemma ofCounitEquifier_comp_forget : ofCounitEquifier L ε ⋙ forget L ε =
    (counitEquifier L ε).ι ⋙ Inserter.proj (𝟭 C) L :=
  rfl

@[simp]
lemma counitEquifierEquivalence_functor : (counitEquifierEquivalence L ε).functor =
    toCounitEquifier L ε :=
  rfl

@[simp]
lemma counitEquifierEquivalence_inverse : (counitEquifierEquivalence L ε).inverse =
    ofCounitEquifier L ε :=
  rfl

@[simp]
lemma counitEquifierEquivalence_unitIso : (counitEquifierEquivalence L ε).unitIso =
    toOfCounitEquifierIso L ε :=
  rfl

@[simp]
lemma counitEquifierEquivalence_counitIso : (counitEquifierEquivalence L ε).counitIso =
    ofToCounitEquifierIso L ε :=
  rfl

end CopointedEndofunctor.Coalgebra

namespace Monad

variable (T : Monad C)

/-- The multiplication/structure-map composite whose equality with the other associativity path is
the Eilenberg–Moore associativity law. -/
def algebraAssocLeft : Inserter.proj (T : C ⥤ C) (𝟭 C) ⋙ (T : C ⥤ C) ⋙ (T : C ⥤ C) ⟶
    Inserter.proj (T : C ⥤ C) (𝟭 C) :=
  Functor.whiskerLeft _ T.μ ≫ Inserter.τ (T : C ⥤ C) (𝟭 C) ≫ (Functor.rightUnitor _).hom

@[simp]
lemma algebraAssocLeft_app (X : Inserter (T : C ⥤ C) (𝟭 C)) :
    (algebraAssocLeft T).app X = T.μ.app X.obj ≫ X.hom := by
  simp [algebraAssocLeft]

/-- The image of the structure map, followed by the structure map: the other associativity path. -/
def algebraAssocRight : Inserter.proj (T : C ⥤ C) (𝟭 C) ⋙ (T : C ⥤ C) ⋙ (T : C ⥤ C) ⟶
    Inserter.proj (T : C ⥤ C) (𝟭 C) :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (Inserter.τ (T : C ⥤ C) (𝟭 C) ≫ (Functor.rightUnitor _).hom) (T : C ⥤ C) ≫
      Inserter.τ (T : C ⥤ C) (𝟭 C) ≫ (Functor.rightUnitor _).hom

@[simp]
lemma algebraAssocRight_app (X : Inserter (T : C ⥤ C) (𝟭 C)) :
    (algebraAssocRight T).app X = T.map X.hom ≫ X.hom := by
  simp [algebraAssocRight]

/-- The sources of the two monad-algebra equations: the projection for `false`, and the
twice-`T`-shifted projection for `true`. -/
@[expose, simp]
def algebraEquifierSource : Bool → Inserter (T : C ⥤ C) (𝟭 C) ⥤ C
  | false => Inserter.proj (T : C ⥤ C) (𝟭 C)
  | true => Inserter.proj (T : C ⥤ C) (𝟭 C) ⋙ (T : C ⥤ C) ⋙ (T : C ⥤ C)

/-- The common target of the two monad-algebra equations is the projection to the base. -/
@[expose, simp]
def algebraEquifierTarget : Bool → Inserter (T : C ⥤ C) (𝟭 C) ⥤ C
  | _ => Inserter.proj (T : C ⥤ C) (𝟭 C)

/-- Left sides of the unit equation at `false` and associativity equation at `true`. -/
@[expose, simp]
def algebraEquifierLeft : ∀ b, algebraEquifierSource T b ⟶ algebraEquifierTarget T b
  | false => PointedEndofunctor.Algebra.unitEnd (T : C ⥤ C) T.η
  | true => algebraAssocLeft T

/-- Right sides of the unit equation at `false` and associativity equation at `true`. -/
@[expose, simp]
def algebraEquifierRight : ∀ b, algebraEquifierSource T b ⟶ algebraEquifierTarget T b
  | false => 𝟙 _
  | true => algebraAssocRight T

/-- The joint equifier of the unit and associativity pairs for monad algebras. An inserter object
belongs to it exactly when it satisfies the two laws, see `prop_algebraEquifier_iff`. -/
def algebraEquifier : ObjectProperty (Inserter (T : C ⥤ C) (𝟭 C)) :=
  jointEquifier (algebraEquifierLeft T) (algebraEquifierRight T)

/-- The property `algebraEquifier` is the joint equifier of the pairs `algebraEquifierLeft` and
`algebraEquifierRight`, indexed by `Bool`. -/
lemma algebraEquifier_def :
    algebraEquifier T = jointEquifier (algebraEquifierLeft T) (algebraEquifierRight T) :=
  (rfl)

/-- Extract the unit law from membership in the monad-algebra joint equifier. -/
lemma unit_of_prop_algebraEquifier {X : Inserter (T : C ⥤ C) (𝟭 C)}
    (h : algebraEquifier T X) : T.η.app X.obj ≫ X.hom = 𝟙 X.obj := by
  have h' := app_eq_of_prop_jointEquifier (φ := algebraEquifierLeft T)
    (ψ := algebraEquifierRight T) h false
  simpa only [algebraEquifierLeft, algebraEquifierRight, algebraEquifierSource,
    algebraEquifierTarget, PointedEndofunctor.Algebra.unitEnd_app, NatTrans.id_app,
    Inserter.proj_obj] using h'

/-- Extract the associativity law from membership in the monad-algebra joint equifier. -/
lemma assoc_of_prop_algebraEquifier {X : Inserter (T : C ⥤ C) (𝟭 C)} (h : algebraEquifier T X) :
    T.μ.app X.obj ≫ X.hom = T.map X.hom ≫ X.hom := by
  have h' := app_eq_of_prop_jointEquifier (φ := algebraEquifierLeft T)
    (ψ := algebraEquifierRight T) h true
  simpa only [algebraEquifierLeft, algebraEquifierRight, algebraEquifierSource,
    algebraEquifierTarget, algebraAssocLeft_app, algebraAssocRight_app] using h'

/-- Introduce membership in the monad-algebra joint equifier from exactly its two laws. -/
lemma prop_algebraEquifier {X : Inserter (T : C ⥤ C) (𝟭 C)}
    (unit : T.η.app X.obj ≫ X.hom = 𝟙 X.obj)
    (assoc : T.μ.app X.obj ≫ X.hom = T.map X.hom ≫ X.hom) : algebraEquifier T X := by
  apply prop_jointEquifier
  intro b
  cases b
  · simpa only [algebraEquifierLeft, algebraEquifierRight, algebraEquifierSource,
      algebraEquifierTarget, PointedEndofunctor.Algebra.unitEnd_app, NatTrans.id_app,
      Inserter.proj_obj] using unit
  · simpa only [algebraEquifierLeft, algebraEquifierRight, algebraEquifierSource,
      algebraEquifierTarget, algebraAssocLeft_app, algebraAssocRight_app] using assoc

/-- Membership in the monad-algebra joint equifier is precisely the unit and associativity laws. -/
@[simp]
lemma prop_algebraEquifier_iff (X : Inserter (T : C ⥤ C) (𝟭 C)) :
    algebraEquifier T X ↔
      (T.η.app X.obj ≫ X.hom = 𝟙 X.obj) ∧
        (T.μ.app X.obj ≫ X.hom = T.map X.hom ≫ X.hom) := by
  constructor
  · intro h
    exact ⟨unit_of_prop_algebraEquifier T h, assoc_of_prop_algebraEquifier T h⟩
  · rintro ⟨unit, assoc⟩
    exact prop_algebraEquifier T unit assoc

/-- The forward functor from Eilenberg–Moore algebras to their two-pair joint equifier. -/
@[expose]
def toAlgebraEquifier : T.Algebra ⥤ (algebraEquifier T).FullSubcategory :=
  (algebraEquifier T).lift
    (Inserter.lift (T : C ⥤ C) (𝟭 C) T.forget { app A := A.a, naturality _ _ f := f.h })
    fun A ↦ prop_algebraEquifier T A.unit A.assoc

/-- The inverse functor from the two-pair joint equifier to Eilenberg–Moore algebras. -/
@[expose]
def ofAlgebraEquifier : (algebraEquifier T).FullSubcategory ⥤ T.Algebra where
  obj X :=
    { A := X.obj.obj
      a := X.obj.hom
      unit := unit_of_prop_algebraEquifier T X.property
      assoc := assoc_of_prop_algebraEquifier T X.property }
  map f := { f := f.hom.hom, h := f.hom.comm }

@[simp]
lemma toAlgebraEquifier_obj_obj_obj (A : T.Algebra) :
    ((toAlgebraEquifier T).obj A).obj.obj = A.A :=
  rfl

@[simp]
lemma toAlgebraEquifier_obj_obj_hom (A : T.Algebra) :
    ((toAlgebraEquifier T).obj A).obj.hom = A.a :=
  rfl

@[simp]
lemma toAlgebraEquifier_map_hom_hom {A B : T.Algebra} (f : A ⟶ B) :
    ((toAlgebraEquifier T).map f).hom.hom = f.f :=
  rfl

@[simp]
lemma ofAlgebraEquifier_obj_A (X : (algebraEquifier T).FullSubcategory) :
    ((ofAlgebraEquifier T).obj X).A = X.obj.obj :=
  rfl

@[simp]
lemma ofAlgebraEquifier_obj_a (X : (algebraEquifier T).FullSubcategory) :
    ((ofAlgebraEquifier T).obj X).a = X.obj.hom :=
  rfl

@[simp]
lemma ofAlgebraEquifier_map_f {X Y : (algebraEquifier T).FullSubcategory} (f : X ⟶ Y) :
    ((ofAlgebraEquifier T).map f).f = f.hom.hom :=
  rfl

/-- The unit of the monad-algebra/joint-equifier equivalence, with identity components. -/
def toOfAlgebraEquifierIso : 𝟭 T.Algebra ≅ toAlgebraEquifier T ⋙ ofAlgebraEquifier T :=
  Iso.refl _

/-- The counit of the monad-algebra/joint-equifier equivalence, with identity components. -/
def ofToAlgebraEquifierIso : ofAlgebraEquifier T ⋙ toAlgebraEquifier T ≅
    𝟭 (algebraEquifier T).FullSubcategory :=
  Iso.refl _

@[simp]
lemma toOfAlgebraEquifierIso_hom_app_f (A : T.Algebra) :
    ((toOfAlgebraEquifierIso T).hom.app A).f = 𝟙 A.A :=
  (rfl)

@[simp]
lemma toOfAlgebraEquifierIso_inv_app_f (A : T.Algebra) :
    ((toOfAlgebraEquifierIso T).inv.app A).f = 𝟙 A.A :=
  (rfl)

@[simp]
lemma ofToAlgebraEquifierIso_hom_app_hom_hom (X : (algebraEquifier T).FullSubcategory) :
    ((ofToAlgebraEquifierIso T).hom.app X).hom.hom = 𝟙 X.obj.obj :=
  (rfl)

@[simp]
lemma ofToAlgebraEquifierIso_inv_app_hom_hom (X : (algebraEquifier T).FullSubcategory) :
    ((ofToAlgebraEquifierIso T).inv.app X).hom.hom = 𝟙 X.obj.obj :=
  (rfl)

/-- Eilenberg–Moore algebras for a monad are equivalent to the joint equifier of the unit and
associativity pairs in the monad's underlying endofunctor inserter. -/
@[expose]
def algebraEquifierEquivalence : T.Algebra ≌ (algebraEquifier T).FullSubcategory where
  functor := toAlgebraEquifier T
  inverse := ofAlgebraEquifier T
  unitIso := toOfAlgebraEquifierIso T
  counitIso := ofToAlgebraEquifierIso T
  functor_unitIso_comp A := by
    -- Both factors have identities as underlying morphisms.
    exact ObjectProperty.hom_ext _ <| Inserter.hom_ext <| Category.comp_id (𝟙 A.A)

/-- The forward monad-algebra equivalence is strictly compatible with the forgetful functors. -/
@[simp]
lemma toAlgebraEquifier_comp_ι_comp_proj : toAlgebraEquifier T ⋙
    (algebraEquifier T).ι ⋙ Inserter.proj (T : C ⥤ C) (𝟭 C) = T.forget :=
  rfl

/-- The inverse monad-algebra equivalence is strictly compatible with the forgetful functors. -/
@[simp]
lemma ofAlgebraEquifier_comp_forget : ofAlgebraEquifier T ⋙ T.forget =
    (algebraEquifier T).ι ⋙ Inserter.proj (T : C ⥤ C) (𝟭 C) :=
  rfl

@[simp]
lemma algebraEquifierEquivalence_functor : (algebraEquifierEquivalence T).functor =
    toAlgebraEquifier T :=
  rfl

@[simp]
lemma algebraEquifierEquivalence_inverse : (algebraEquifierEquivalence T).inverse =
    ofAlgebraEquifier T :=
  rfl

@[simp]
lemma algebraEquifierEquivalence_unitIso : (algebraEquifierEquivalence T).unitIso =
    toOfAlgebraEquifierIso T :=
  rfl

@[simp]
lemma algebraEquifierEquivalence_counitIso : (algebraEquifierEquivalence T).counitIso =
    ofToAlgebraEquifierIso T :=
  rfl

end Monad

namespace Comonad

variable (T : Comonad C)

/-- The structure map followed by comultiplication: the left path in the coassociativity law. -/
def coalgebraCoassocLeft : Inserter.proj (𝟭 C) (T : C ⥤ C) ⟶
    Inserter.proj (𝟭 C) (T : C ⥤ C) ⋙ (T : C ⥤ C) ⋙ (T : C ⥤ C) :=
  (Functor.rightUnitor _).inv ≫ Inserter.τ (𝟭 C) (T : C ⥤ C) ≫ Functor.whiskerLeft _ T.δ

@[simp]
lemma coalgebraCoassocLeft_app (X : Inserter (𝟭 C) (T : C ⥤ C)) :
    (coalgebraCoassocLeft T).app X = X.hom ≫ T.δ.app X.obj := by
  simp [coalgebraCoassocLeft]

/-- The structure map followed by its image under `T`: the other coassociativity path. -/
def coalgebraCoassocRight : Inserter.proj (𝟭 C) (T : C ⥤ C) ⟶
    Inserter.proj (𝟭 C) (T : C ⥤ C) ⋙ (T : C ⥤ C) ⋙ (T : C ⥤ C) :=
  (Functor.rightUnitor _).inv ≫ Inserter.τ (𝟭 C) (T : C ⥤ C) ≫
    Functor.whiskerRight ((Functor.rightUnitor _).inv ≫ Inserter.τ (𝟭 C) (T : C ⥤ C)) (T : C ⥤ C) ≫
      (Functor.associator _ _ _).hom

@[simp]
lemma coalgebraCoassocRight_app (X : Inserter (𝟭 C) (T : C ⥤ C)) :
    (coalgebraCoassocRight T).app X = X.hom ≫ T.map X.hom := by
  simp [coalgebraCoassocRight]

/-- The common source of the two comonad-coalgebra equations is projection to the base. -/
@[expose, simp]
def coalgebraEquifierSource : Bool → Inserter (𝟭 C) (T : C ⥤ C) ⥤ C
  | _ => Inserter.proj (𝟭 C) (T : C ⥤ C)

/-- The targets of the two comonad-coalgebra equations: the projection for `false`, and its
twice-`T`-shift for `true`. -/
@[expose, simp]
def coalgebraEquifierTarget : Bool → Inserter (𝟭 C) (T : C ⥤ C) ⥤ C
  | false => Inserter.proj (𝟭 C) (T : C ⥤ C)
  | true => Inserter.proj (𝟭 C) (T : C ⥤ C) ⋙ (T : C ⥤ C) ⋙ (T : C ⥤ C)

/-- Left sides of the counit equation at `false` and coassociativity equation at `true`. -/
@[expose, simp]
def coalgebraEquifierLeft : ∀ b, coalgebraEquifierSource T b ⟶ coalgebraEquifierTarget T b
  | false => CopointedEndofunctor.Coalgebra.counitEnd (T : C ⥤ C) T.ε
  | true => coalgebraCoassocLeft T

/-- Right sides of the counit equation at `false` and coassociativity equation at `true`. -/
@[expose, simp]
def coalgebraEquifierRight : ∀ b, coalgebraEquifierSource T b ⟶ coalgebraEquifierTarget T b
  | false => 𝟙 _
  | true => coalgebraCoassocRight T

/-- The joint equifier of the counit and coassociativity pairs for comonad coalgebras. An inserter
object belongs to it exactly when it satisfies the two laws, see `prop_coalgebraEquifier_iff`. -/
def coalgebraEquifier : ObjectProperty (Inserter (𝟭 C) (T : C ⥤ C)) :=
  jointEquifier (coalgebraEquifierLeft T) (coalgebraEquifierRight T)

/-- The property `coalgebraEquifier` is the joint equifier of the pairs `coalgebraEquifierLeft` and
`coalgebraEquifierRight`, indexed by `Bool`. -/
lemma coalgebraEquifier_def :
    coalgebraEquifier T = jointEquifier (coalgebraEquifierLeft T) (coalgebraEquifierRight T) :=
  (rfl)

/-- Extract the counit law from membership in the comonad-coalgebra joint equifier. -/
lemma counit_of_prop_coalgebraEquifier {X : Inserter (𝟭 C) (T : C ⥤ C)}
    (h : coalgebraEquifier T X) : X.hom ≫ T.ε.app X.obj = 𝟙 X.obj := by
  have h' := app_eq_of_prop_jointEquifier (φ := coalgebraEquifierLeft T)
    (ψ := coalgebraEquifierRight T) h false
  simpa only [coalgebraEquifierLeft, coalgebraEquifierRight, coalgebraEquifierSource,
    coalgebraEquifierTarget, CopointedEndofunctor.Coalgebra.counitEnd_app, NatTrans.id_app,
    Inserter.proj_obj] using h'

/-- Extract the coassociativity law from membership in the comonad-coalgebra joint equifier. -/
lemma coassoc_of_prop_coalgebraEquifier {X : Inserter (𝟭 C) (T : C ⥤ C)}
    (h : coalgebraEquifier T X) : X.hom ≫ T.δ.app X.obj = X.hom ≫ T.map X.hom := by
  have h' := app_eq_of_prop_jointEquifier (φ := coalgebraEquifierLeft T)
    (ψ := coalgebraEquifierRight T) h true
  simpa only [coalgebraEquifierLeft, coalgebraEquifierRight, coalgebraEquifierSource,
    coalgebraEquifierTarget, coalgebraCoassocLeft_app, coalgebraCoassocRight_app, Functor.comp_map]
    using h'

/-- Introduce membership in the comonad-coalgebra joint equifier from exactly its two laws. -/
lemma prop_coalgebraEquifier {X : Inserter (𝟭 C) (T : C ⥤ C)}
    (counit : X.hom ≫ T.ε.app X.obj = 𝟙 X.obj)
    (coassoc : X.hom ≫ T.δ.app X.obj = X.hom ≫ T.map X.hom) : coalgebraEquifier T X := by
  apply prop_jointEquifier
  intro b
  cases b
  · simpa only [coalgebraEquifierLeft, coalgebraEquifierRight, coalgebraEquifierSource,
      coalgebraEquifierTarget, CopointedEndofunctor.Coalgebra.counitEnd_app, NatTrans.id_app,
      Inserter.proj_obj] using counit
  · simpa only [coalgebraEquifierLeft, coalgebraEquifierRight, coalgebraEquifierSource,
      coalgebraEquifierTarget, coalgebraCoassocLeft_app, coalgebraCoassocRight_app,
      Functor.comp_map] using coassoc

/-- Membership in the comonad-coalgebra joint equifier is precisely its two defining laws. -/
@[simp]
lemma prop_coalgebraEquifier_iff (X : Inserter (𝟭 C) (T : C ⥤ C)) :
    coalgebraEquifier T X ↔
      (X.hom ≫ T.ε.app X.obj = 𝟙 X.obj) ∧
        (X.hom ≫ T.δ.app X.obj = X.hom ≫ T.map X.hom) := by
  constructor
  · intro h
    exact ⟨counit_of_prop_coalgebraEquifier T h, coassoc_of_prop_coalgebraEquifier T h⟩
  · rintro ⟨counit, coassoc⟩
    exact prop_coalgebraEquifier T counit coassoc

/-- The forward functor from Eilenberg–Moore coalgebras to their two-pair joint equifier. -/
@[expose]
def toCoalgebraEquifier : T.Coalgebra ⥤ (coalgebraEquifier T).FullSubcategory :=
  -- The naturality equation is the reverse of the coalgebra morphism equation.
  (coalgebraEquifier T).lift
    (Inserter.lift (𝟭 C) (T : C ⥤ C) T.forget { app A := A.a, naturality _ _ f := f.h.symm })
    fun A ↦ prop_coalgebraEquifier T A.counit A.coassoc

/-- The inverse functor from the two-pair joint equifier to Eilenberg–Moore coalgebras. -/
@[expose]
def ofCoalgebraEquifier : (coalgebraEquifier T).FullSubcategory ⥤ T.Coalgebra where
  obj X :=
    { A := X.obj.obj
      a := X.obj.hom
      counit := counit_of_prop_coalgebraEquifier T X.property
      coassoc := coassoc_of_prop_coalgebraEquifier T X.property }
  map f :=
    { f := f.hom.hom
      h := by simpa only [Functor.id_map] using f.hom.comm.symm }

@[simp]
lemma toCoalgebraEquifier_obj_obj_obj (A : T.Coalgebra) :
    ((toCoalgebraEquifier T).obj A).obj.obj = A.A :=
  rfl

@[simp]
lemma toCoalgebraEquifier_obj_obj_hom (A : T.Coalgebra) :
    ((toCoalgebraEquifier T).obj A).obj.hom = A.a :=
  rfl

@[simp]
lemma toCoalgebraEquifier_map_hom_hom {A B : T.Coalgebra} (f : A ⟶ B) :
    ((toCoalgebraEquifier T).map f).hom.hom = f.f :=
  rfl

@[simp]
lemma ofCoalgebraEquifier_obj_A (X : (coalgebraEquifier T).FullSubcategory) :
    ((ofCoalgebraEquifier T).obj X).A = X.obj.obj :=
  rfl

@[simp]
lemma ofCoalgebraEquifier_obj_a (X : (coalgebraEquifier T).FullSubcategory) :
    ((ofCoalgebraEquifier T).obj X).a = X.obj.hom :=
  rfl

@[simp]
lemma ofCoalgebraEquifier_map_f {X Y : (coalgebraEquifier T).FullSubcategory} (f : X ⟶ Y) :
    ((ofCoalgebraEquifier T).map f).f = f.hom.hom :=
  rfl

/-- The unit of the comonad-coalgebra/joint-equifier equivalence, with identity components. -/
def toOfCoalgebraEquifierIso : 𝟭 T.Coalgebra ≅
    toCoalgebraEquifier T ⋙ ofCoalgebraEquifier T :=
  Iso.refl _

/-- The counit of the comonad-coalgebra/joint-equifier equivalence, with identity components. -/
def ofToCoalgebraEquifierIso : ofCoalgebraEquifier T ⋙ toCoalgebraEquifier T ≅
    𝟭 (coalgebraEquifier T).FullSubcategory :=
  Iso.refl _

@[simp]
lemma toOfCoalgebraEquifierIso_hom_app_f (A : T.Coalgebra) :
    ((toOfCoalgebraEquifierIso T).hom.app A).f = 𝟙 A.A :=
  (rfl)

@[simp]
lemma toOfCoalgebraEquifierIso_inv_app_f (A : T.Coalgebra) :
    ((toOfCoalgebraEquifierIso T).inv.app A).f = 𝟙 A.A :=
  (rfl)

@[simp]
lemma ofToCoalgebraEquifierIso_hom_app_hom_hom (X : (coalgebraEquifier T).FullSubcategory) :
    ((ofToCoalgebraEquifierIso T).hom.app X).hom.hom = 𝟙 X.obj.obj :=
  (rfl)

@[simp]
lemma ofToCoalgebraEquifierIso_inv_app_hom_hom (X : (coalgebraEquifier T).FullSubcategory) :
    ((ofToCoalgebraEquifierIso T).inv.app X).hom.hom = 𝟙 X.obj.obj :=
  (rfl)

/-- Eilenberg–Moore coalgebras for a comonad are equivalent to the joint equifier of the counit
and coassociativity pairs in the comonad's underlying endofunctor inserter. -/
@[expose]
def coalgebraEquifierEquivalence : T.Coalgebra ≌ (coalgebraEquifier T).FullSubcategory where
  functor := toCoalgebraEquifier T
  inverse := ofCoalgebraEquifier T
  unitIso := toOfCoalgebraEquifierIso T
  counitIso := ofToCoalgebraEquifierIso T
  functor_unitIso_comp A := by
    -- Both factors have identities as underlying morphisms.
    exact ObjectProperty.hom_ext _ <| Inserter.hom_ext <| Category.comp_id (𝟙 A.A)

/-- The forward comonad-coalgebra equivalence is strictly compatible with forgetful functors. -/
@[simp]
lemma toCoalgebraEquifier_comp_ι_comp_proj : toCoalgebraEquifier T ⋙
    (coalgebraEquifier T).ι ⋙ Inserter.proj (𝟭 C) (T : C ⥤ C) = T.forget :=
  rfl

/-- The inverse comonad-coalgebra equivalence is strictly compatible with forgetful functors. -/
@[simp]
lemma ofCoalgebraEquifier_comp_forget : ofCoalgebraEquifier T ⋙ T.forget =
    (coalgebraEquifier T).ι ⋙ Inserter.proj (𝟭 C) (T : C ⥤ C) :=
  rfl

@[simp]
lemma coalgebraEquifierEquivalence_functor : (coalgebraEquifierEquivalence T).functor =
    toCoalgebraEquifier T :=
  rfl

@[simp]
lemma coalgebraEquifierEquivalence_inverse : (coalgebraEquifierEquivalence T).inverse =
    ofCoalgebraEquifier T :=
  rfl

@[simp]
lemma coalgebraEquifierEquivalence_unitIso : (coalgebraEquifierEquivalence T).unitIso =
    toOfCoalgebraEquifierIso T :=
  rfl

@[simp]
lemma coalgebraEquifierEquivalence_counitIso : (coalgebraEquifierEquivalence T).counitIso =
    ofToCoalgebraEquifierIso T :=
  rfl

end Comonad

end CategoryTheory
