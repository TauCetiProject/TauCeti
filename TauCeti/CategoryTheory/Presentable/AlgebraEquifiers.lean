/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Endofunctor.Pointed
public import TauCeti.CategoryTheory.Presentable.Equifier
public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Algebra categories as equifiers in inserters

For an inserter object `X`, write `a` for its structure map. Algebras for a pointed endofunctor are
obtained by equifying `η_X ≫ a` with the identity; coalgebras for a copointed endofunctor are
obtained by equifying `a ≫ ε_X` with the identity. Naturality follows from naturality of the
pointing or copointing and the inserter morphism equation.

Eilenberg–Moore algebras use a second pair, `μ_X ≫ a` and `T.map a ≫ a`, from
`T (T X)` to `X`. Eilenberg–Moore coalgebras use `a ≫ δ_X` and `a ≫ T.map a`, from `X` to
`T (T X)`. A `Bool` index gives an arbitrary-index `jointEquifier` with exactly these two pairs:
`false` is the (co)unit law and `true` is the (co)associativity law. No smallness or accessibility
hypothesis is used.

All four identifications are categorical equivalences over the base category: both the forward and
inverse functors commute strictly with the forgetful functors. Their unit and counit isomorphisms
have identity components; proofs of the laws disappear by proof irrelevance in the round trips.
-/

@[expose] public section

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

namespace PointedEndofunctor.Algebra

variable (R : C ⥤ C) (η : 𝟭 C ⟶ R)

/-- At an inserter object `(X, a)`, the endomorphism whose equality with the identity is the
unit law is `η_X ≫ a`. -/
def unitEnd : Inserter.proj R (𝟭 C) ⟶ Inserter.proj R (𝟭 C) where
  app X := η.app X.obj ≫ X.hom
  naturality X Y f := by
    -- Naturality of `η`, followed by the inserter square for `f`.
    dsimp
    calc
      f.hom ≫ η.app Y.obj ≫ Y.hom = η.app X.obj ≫ R.map f.hom ≫ Y.hom := by
        simpa only [Functor.id_map] using η.naturality_assoc f.hom Y.hom
      _ = η.app X.obj ≫ X.hom ≫ f.hom := by
        simp only [Inserter.comm, Functor.id_map]
      _ = (η.app X.obj ≫ X.hom) ≫ f.hom :=
        (Category.assoc (η.app X.obj) X.hom f.hom).symm

@[simp]
lemma unitEnd_app (X : Inserter R (𝟭 C)) :
    (unitEnd R η).app X = η.app X.obj ≫ X.hom :=
  rfl

/-- The property on `Inserter R (𝟭 C)` selecting pointed-endofunctor algebras. -/
def unitEquifier : ObjectProperty (Inserter R (𝟭 C)) :=
  equifier (unitEnd R η) (𝟙 _)

/-- Membership in `unitEquifier` is precisely the defining unit equation. -/
@[simp]
lemma mem_unitEquifier_iff (X : Inserter R (𝟭 C)) :
    unitEquifier R η X ↔ η.app X.obj ≫ X.hom = 𝟙 X.obj := by
  -- Use the public equifier membership API; expose only the component of `unitEnd`.
  simp only [unitEquifier, mem_equifier_iff, unitEnd_app, NatTrans.id_app,
    Inserter.proj_obj]

/-- Introduce membership in the pointed-algebra equifier from its unit equation. -/
lemma mem_unitEquifier {X : Inserter R (𝟭 C)}
    (h : η.app X.obj ≫ X.hom = 𝟙 X.obj) : unitEquifier R η X :=
  (mem_unitEquifier_iff R η X).2 h

/-- Extract the unit equation from membership in the pointed-algebra equifier. -/
lemma unit_of_mem_unitEquifier {X : Inserter R (𝟭 C)} (h : unitEquifier R η X) :
    η.app X.obj ≫ X.hom = 𝟙 X.obj :=
  (mem_unitEquifier_iff R η X).1 h

/-- The forward functor from pointed-endofunctor algebras to their equifier. -/
def toUnitEquifier : PointedEndofunctor.Algebra R η ⥤ (unitEquifier R η).FullSubcategory where
  obj A :=
    { obj := { obj := A.obj, hom := A.str }
      property := mem_unitEquifier R η A.unit }
  map f := ObjectProperty.homMk { hom := f.f, comm := f.comm }

/-- The inverse functor from the pointed-algebra equifier. -/
def ofUnitEquifier : (unitEquifier R η).FullSubcategory ⥤ PointedEndofunctor.Algebra R η where
  obj X :=
    { obj := X.obj.obj
      str := X.obj.hom
      unit := unit_of_mem_unitEquifier R η X.property }
  map f := ⟨f.hom.hom, f.hom.comm⟩

@[simp]
lemma toUnitEquifier_obj_obj (A : PointedEndofunctor.Algebra R η) :
    ((toUnitEquifier R η).obj A).obj.obj = A.obj :=
  rfl

@[simp]
lemma toUnitEquifier_obj_hom (A : PointedEndofunctor.Algebra R η) :
    ((toUnitEquifier R η).obj A).obj.hom = A.str :=
  rfl

@[simp]
lemma toUnitEquifier_map_hom {A B : PointedEndofunctor.Algebra R η} (f : A ⟶ B) :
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
  NatIso.ofComponents (fun A ↦ Iso.refl A) (fun _ ↦ by
    apply Hom.ext
    simp [toUnitEquifier, ofUnitEquifier])

/-- The counit of the pointed-algebra/equifier equivalence, with identity components. -/
def ofToUnitEquifierIso : ofUnitEquifier R η ⋙ toUnitEquifier R η ≅
    𝟭 (unitEquifier R η).FullSubcategory :=
  NatIso.ofComponents (fun X ↦ Iso.refl X) (fun _ ↦ by
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    simp [toUnitEquifier, ofUnitEquifier])

/-- Pointed-endofunctor algebras are equivalent to their equifier in the endofunctor inserter. -/
def unitEquifierEquivalence : PointedEndofunctor.Algebra R η ≌
    (unitEquifier R η).FullSubcategory where
  functor := toUnitEquifier R η
  inverse := ofUnitEquifier R η
  unitIso := toOfUnitEquifierIso R η
  counitIso := ofToUnitEquifierIso R η
  functor_unitIso_comp A := by
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    -- Reduce both isomorphisms to identity components; use the category identity laws.
    simp [toOfUnitEquifierIso, ofToUnitEquifierIso, toUnitEquifier, NatIso.ofComponents]

/-- The forward equivalence functor is strictly compatible with both forgetful functors to `C`. -/
lemma toUnitEquifier_comp_forget : toUnitEquifier R η ⋙
    (unitEquifier R η).ι ⋙ Inserter.proj R (𝟭 C) = forget R η :=
  rfl

/-- The inverse equivalence functor is strictly compatible with both forgetful functors to `C`. -/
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

@[simp]
lemma toOfUnitEquifierIso_hom_app_f (A : PointedEndofunctor.Algebra R η) :
    ((toOfUnitEquifierIso R η).hom.app A).f = 𝟙 A.obj := by
  simp [toOfUnitEquifierIso, NatIso.ofComponents]

@[simp]
lemma ofToUnitEquifierIso_hom_app_hom (X : (unitEquifier R η).FullSubcategory) :
    ((ofToUnitEquifierIso R η).hom.app X).hom.hom = 𝟙 X.obj.obj := by
  simp [ofToUnitEquifierIso, NatIso.ofComponents]

@[simp]
lemma unitEquifierEquivalence_unit_app_f (A : PointedEndofunctor.Algebra R η) :
    ((unitEquifierEquivalence R η).unit.app A).f = 𝟙 A.obj :=
  toOfUnitEquifierIso_hom_app_f R η A

@[simp]
lemma unitEquifierEquivalence_counit_app_hom (X : (unitEquifier R η).FullSubcategory) :
    ((unitEquifierEquivalence R η).counit.app X).hom.hom = 𝟙 X.obj.obj :=
  ofToUnitEquifierIso_hom_app_hom R η X

end PointedEndofunctor.Algebra

namespace CopointedEndofunctor.Coalgebra

variable (L : C ⥤ C) (ε : L ⟶ 𝟭 C)

/-- At an inserter object `(X, a)`, the endomorphism whose equality with the identity is the
counit law is `a ≫ ε_X`. -/
def counitEnd : Inserter.proj (𝟭 C) L ⟶ Inserter.proj (𝟭 C) L where
  app X := X.hom ≫ ε.app X.obj
  naturality X Y f := by
    -- The inserter square, followed by naturality of `ε`.
    dsimp
    calc
      f.hom ≫ Y.hom ≫ ε.app Y.obj = (X.hom ≫ L.map f.hom) ≫ ε.app Y.obj := by
        simpa only [Functor.id_map, Category.assoc] using
          congrArg (fun k ↦ k ≫ ε.app Y.obj) (Inserter.comm f)
      _ = X.hom ≫ (L.map f.hom ≫ ε.app Y.obj) := Category.assoc _ _ _
      _ = X.hom ≫ (ε.app X.obj ≫ f.hom) := by
        simpa only [Functor.id_map] using congrArg (fun k ↦ X.hom ≫ k) (ε.naturality f.hom)
      _ = (X.hom ≫ ε.app X.obj) ≫ f.hom :=
        (Category.assoc X.hom (ε.app X.obj) f.hom).symm

@[simp]
lemma counitEnd_app (X : Inserter (𝟭 C) L) :
    (counitEnd L ε).app X = X.hom ≫ ε.app X.obj :=
  rfl

/-- The property on `Inserter (𝟭 C) L` selecting copointed-endofunctor coalgebras. -/
def counitEquifier : ObjectProperty (Inserter (𝟭 C) L) :=
  equifier (counitEnd L ε) (𝟙 _)

/-- Membership in `counitEquifier` is precisely the defining counit equation. -/
@[simp]
lemma mem_counitEquifier_iff (X : Inserter (𝟭 C) L) :
    counitEquifier L ε X ↔ X.hom ≫ ε.app X.obj = 𝟙 X.obj := by
  -- Use the public equifier membership API; expose only the component of `counitEnd`.
  simp only [counitEquifier, mem_equifier_iff, counitEnd_app, NatTrans.id_app,
    Inserter.proj_obj]

/-- Introduce membership in the copointed-coalgebra equifier from its counit equation. -/
lemma mem_counitEquifier {X : Inserter (𝟭 C) L}
    (h : X.hom ≫ ε.app X.obj = 𝟙 X.obj) : counitEquifier L ε X :=
  (mem_counitEquifier_iff L ε X).2 h

/-- Extract the counit equation from membership in the copointed-coalgebra equifier. -/
lemma counit_of_mem_counitEquifier {X : Inserter (𝟭 C) L} (h : counitEquifier L ε X) :
    X.hom ≫ ε.app X.obj = 𝟙 X.obj :=
  (mem_counitEquifier_iff L ε X).1 h

/-- The forward functor from copointed-endofunctor coalgebras to their equifier. -/
def toCounitEquifier : CopointedEndofunctor.Coalgebra L ε ⥤
    (counitEquifier L ε).FullSubcategory where
  obj A :=
    { obj := { obj := A.obj, hom := A.str }
      property := mem_counitEquifier L ε A.counit }
  -- The inserter equation is the reverse of the coalgebra morphism equation.
  map f := ObjectProperty.homMk { hom := f.f, comm := f.comm.symm }

/-- The inverse functor from the copointed-coalgebra equifier. -/
def ofCounitEquifier : (counitEquifier L ε).FullSubcategory ⥤
    CopointedEndofunctor.Coalgebra L ε where
  obj X :=
    { obj := X.obj.obj
      str := X.obj.hom
      counit := counit_of_mem_counitEquifier L ε X.property }
  map f :=
    { f := f.hom.hom
      comm := by
        simpa only [Functor.id_map] using f.hom.comm.symm }

@[simp]
lemma toCounitEquifier_obj_obj (A : CopointedEndofunctor.Coalgebra L ε) :
    ((toCounitEquifier L ε).obj A).obj.obj = A.obj :=
  rfl

@[simp]
lemma toCounitEquifier_obj_hom (A : CopointedEndofunctor.Coalgebra L ε) :
    ((toCounitEquifier L ε).obj A).obj.hom = A.str :=
  rfl

@[simp]
lemma toCounitEquifier_map_hom {A B : CopointedEndofunctor.Coalgebra L ε} (f : A ⟶ B) :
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
  NatIso.ofComponents (fun A ↦ Iso.refl A) (fun _ ↦ by
    apply Hom.ext
    simp [toCounitEquifier, ofCounitEquifier])

/-- The counit of the copointed-coalgebra/equifier equivalence, with identity components. -/
def ofToCounitEquifierIso : ofCounitEquifier L ε ⋙ toCounitEquifier L ε ≅
    𝟭 (counitEquifier L ε).FullSubcategory :=
  NatIso.ofComponents (fun X ↦ Iso.refl X) (fun _ ↦ by
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    simp [toCounitEquifier, ofCounitEquifier])

/-- Copointed-endofunctor coalgebras are equivalent to their equifier in the inserter. -/
def counitEquifierEquivalence : CopointedEndofunctor.Coalgebra L ε ≌
    (counitEquifier L ε).FullSubcategory where
  functor := toCounitEquifier L ε
  inverse := ofCounitEquifier L ε
  unitIso := toOfCounitEquifierIso L ε
  counitIso := ofToCounitEquifierIso L ε
  functor_unitIso_comp A := by
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    -- Reduce both isomorphisms to identity components; use the category identity laws.
    simp [toOfCounitEquifierIso, ofToCounitEquifierIso, toCounitEquifier, NatIso.ofComponents]

/-- The forward equivalence functor is strictly compatible with both forgetful functors to `C`. -/
lemma toCounitEquifier_comp_forget : toCounitEquifier L ε ⋙
    (counitEquifier L ε).ι ⋙ Inserter.proj (𝟭 C) L = forget L ε :=
  rfl

/-- The inverse equivalence functor is strictly compatible with both forgetful functors to `C`. -/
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

@[simp]
lemma toOfCounitEquifierIso_hom_app_f (A : CopointedEndofunctor.Coalgebra L ε) :
    ((toOfCounitEquifierIso L ε).hom.app A).f = 𝟙 A.obj := by
  simp [toOfCounitEquifierIso, NatIso.ofComponents]

@[simp]
lemma ofToCounitEquifierIso_hom_app_hom (X : (counitEquifier L ε).FullSubcategory) :
    ((ofToCounitEquifierIso L ε).hom.app X).hom.hom = 𝟙 X.obj.obj := by
  simp [ofToCounitEquifierIso, NatIso.ofComponents]

@[simp]
lemma counitEquifierEquivalence_unit_app_f (A : CopointedEndofunctor.Coalgebra L ε) :
    ((counitEquifierEquivalence L ε).unit.app A).f = 𝟙 A.obj :=
  toOfCounitEquifierIso_hom_app_f L ε A

@[simp]
lemma counitEquifierEquivalence_counit_app_hom (X : (counitEquifier L ε).FullSubcategory) :
    ((counitEquifierEquivalence L ε).counit.app X).hom.hom = 𝟙 X.obj.obj :=
  ofToCounitEquifierIso_hom_app_hom L ε X

end CopointedEndofunctor.Coalgebra

namespace Monad

variable (T : Monad C)

/-- The multiplication/structure-map composite whose equality with the other associativity path is
the Eilenberg–Moore associativity law. -/
def algebraAssocLeft : Inserter.proj (T : C ⥤ C) (𝟭 C) ⋙ (T : C ⥤ C) ⋙ (T : C ⥤ C) ⟶
    Inserter.proj (T : C ⥤ C) (𝟭 C) where
  app X := T.μ.app X.obj ≫ X.hom
  naturality X Y f := by
    -- Naturality of `μ`, followed by the inserter square.
    dsimp
    calc
      T.map (T.map f.hom) ≫ T.μ.app Y.obj ≫ Y.hom =
          T.μ.app X.obj ≫ T.map f.hom ≫ Y.hom := by
        simpa only [Functor.comp_map] using T.μ.naturality_assoc f.hom Y.hom
      _ = T.μ.app X.obj ≫ X.hom ≫ f.hom := by
        simp only [Inserter.comm, Functor.id_map]
      _ = (T.μ.app X.obj ≫ X.hom) ≫ f.hom :=
        (Category.assoc (T.μ.app X.obj) X.hom f.hom).symm

@[simp]
lemma algebraAssocLeft_app (X : Inserter (T : C ⥤ C) (𝟭 C)) :
    (algebraAssocLeft T).app X = T.μ.app X.obj ≫ X.hom :=
  rfl

/-- The image of the structure map, followed by the structure map: the other associativity path. -/
def algebraAssocRight : Inserter.proj (T : C ⥤ C) (𝟭 C) ⋙ (T : C ⥤ C) ⋙ (T : C ⥤ C) ⟶
    Inserter.proj (T : C ⥤ C) (𝟭 C) where
  app X := T.map X.hom ≫ X.hom
  naturality X Y f := by
    -- Apply `T` to the inserter square, then use the inserter square again.
    dsimp
    calc
      T.map (T.map f.hom) ≫ T.map Y.hom ≫ Y.hom = T.map (T.map f.hom ≫ Y.hom) ≫ Y.hom :=
        (T.map_comp_assoc (T.map f.hom) Y.hom Y.hom).symm
      _ = T.map (X.hom ≫ f.hom) ≫ Y.hom := by
        simpa only [Functor.id_map] using
          congrArg (fun k ↦ T.map k ≫ Y.hom) (Inserter.comm f)
      _ = (T.map X.hom ≫ T.map f.hom) ≫ Y.hom := by rw [T.map_comp]
      _ = T.map X.hom ≫ (T.map f.hom ≫ Y.hom) := Category.assoc _ _ _
      _ = T.map X.hom ≫ X.hom ≫ f.hom := by
        simp only [Inserter.comm, Functor.id_map]
      _ = (T.map X.hom ≫ X.hom) ≫ f.hom :=
        (Category.assoc (T.map X.hom) X.hom f.hom).symm

@[simp]
lemma algebraAssocRight_app (X : Inserter (T : C ⥤ C) (𝟭 C)) :
    (algebraAssocRight T).app X = T.map X.hom ≫ X.hom :=
  rfl

/-- The sources of the two monad-algebra equations: the identity on the projection for `false`,
and the twice-`T`-shifted projection for `true`. -/
def algebraSource : Bool → Inserter (T : C ⥤ C) (𝟭 C) ⥤ C
  | false => Inserter.proj (T : C ⥤ C) (𝟭 C)
  | true => Inserter.proj (T : C ⥤ C) (𝟭 C) ⋙ (T : C ⥤ C) ⋙ (T : C ⥤ C)

/-- The common target of the two monad-algebra equations is the projection to the base. -/
def algebraTarget : Bool → Inserter (T : C ⥤ C) (𝟭 C) ⥤ C
  | _ => Inserter.proj (T : C ⥤ C) (𝟭 C)

/-- Left sides of the unit equation at `false` and associativity equation at `true`. -/
def algebraEquifierLeft : ∀ b, algebraSource T b ⟶ algebraTarget T b
  | false => PointedEndofunctor.Algebra.unitEnd (T : C ⥤ C) T.η
  | true => algebraAssocLeft T

/-- Right sides of the unit equation at `false` and associativity equation at `true`. -/
def algebraEquifierRight : ∀ b, algebraSource T b ⟶ algebraTarget T b
  | false => 𝟙 _
  | true => algebraAssocRight T

/-- The joint equifier of the unit and associativity pairs for monad algebras. The `Bool` index is
only a named two-element presentation of the existing arbitrary-index `jointEquifier`. -/
def algebraEquifier : ObjectProperty (Inserter (T : C ⥤ C) (𝟭 C)) :=
  jointEquifier (algebraEquifierLeft T) (algebraEquifierRight T)

/-- Extract the unit law from membership in the monad-algebra joint equifier. -/
lemma unit_of_mem_algebraEquifier {X : Inserter (T : C ⥤ C) (𝟭 C)}
    (h : algebraEquifier T X) : T.η.app X.obj ≫ X.hom = 𝟙 X.obj := by
  have h' := app_eq_of_mem_jointEquifier (φ := algebraEquifierLeft T)
    (ψ := algebraEquifierRight T) h false
  simpa only [algebraEquifierLeft, algebraEquifierRight, algebraSource, algebraTarget,
    PointedEndofunctor.Algebra.unitEnd_app, NatTrans.id_app, Inserter.proj_obj] using h'

/-- Extract the associativity law from membership in the monad-algebra joint equifier. -/
lemma assoc_of_mem_algebraEquifier {X : Inserter (T : C ⥤ C) (𝟭 C)} (h : algebraEquifier T X) :
    T.μ.app X.obj ≫ X.hom = T.map X.hom ≫ X.hom := by
  have h' := app_eq_of_mem_jointEquifier (φ := algebraEquifierLeft T)
    (ψ := algebraEquifierRight T) h true
  simpa only [algebraEquifierLeft, algebraEquifierRight, algebraSource, algebraTarget,
    algebraAssocLeft_app, algebraAssocRight_app] using h'

/-- Introduce membership in the monad-algebra joint equifier from exactly its two laws. -/
lemma mem_algebraEquifier {X : Inserter (T : C ⥤ C) (𝟭 C)}
    (unit : T.η.app X.obj ≫ X.hom = 𝟙 X.obj)
    (assoc : T.μ.app X.obj ≫ X.hom = T.map X.hom ≫ X.hom) : algebraEquifier T X := by
  apply mem_jointEquifier
  intro b
  cases b
  · simpa only [algebraEquifierLeft, algebraEquifierRight, algebraSource, algebraTarget,
      PointedEndofunctor.Algebra.unitEnd_app, NatTrans.id_app, Inserter.proj_obj] using unit
  · simpa only [algebraEquifierLeft, algebraEquifierRight, algebraSource, algebraTarget,
      algebraAssocLeft_app, algebraAssocRight_app] using assoc

/-- Membership in the monad-algebra joint equifier is precisely the unit and associativity laws. -/
@[simp]
lemma mem_algebraEquifier_iff (X : Inserter (T : C ⥤ C) (𝟭 C)) :
    algebraEquifier T X ↔
      (T.η.app X.obj ≫ X.hom = 𝟙 X.obj) ∧
        (T.μ.app X.obj ≫ X.hom = T.map X.hom ≫ X.hom) := by
  constructor
  · intro h
    exact ⟨unit_of_mem_algebraEquifier T h, assoc_of_mem_algebraEquifier T h⟩
  · rintro ⟨unit, assoc⟩
    exact mem_algebraEquifier T unit assoc

/-- The forward functor from Eilenberg–Moore algebras to their two-pair joint equifier. -/
def toAlgebraEquifier : T.Algebra ⥤ (algebraEquifier T).FullSubcategory where
  obj A :=
    { obj := { obj := A.A, hom := A.a }
      property := mem_algebraEquifier T A.unit A.assoc }
  map f := ObjectProperty.homMk { hom := f.f, comm := f.h }

/-- The inverse functor from the two-pair joint equifier to Eilenberg–Moore algebras. -/
def ofAlgebraEquifier : (algebraEquifier T).FullSubcategory ⥤ T.Algebra where
  obj X :=
    { A := X.obj.obj
      a := X.obj.hom
      unit := unit_of_mem_algebraEquifier T X.property
      assoc := assoc_of_mem_algebraEquifier T X.property }
  map f := { f := f.hom.hom, h := f.hom.comm }

@[simp]
lemma toAlgebraEquifier_obj_A (A : T.Algebra) :
    ((toAlgebraEquifier T).obj A).obj.obj = A.A :=
  rfl

@[simp]
lemma toAlgebraEquifier_obj_a (A : T.Algebra) :
    ((toAlgebraEquifier T).obj A).obj.hom = A.a :=
  rfl

@[simp]
lemma toAlgebraEquifier_map_hom {A B : T.Algebra} (f : A ⟶ B) :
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
  NatIso.ofComponents (fun A ↦ Iso.refl A) (fun _ ↦ by
    apply Algebra.Hom.ext
    simp [toAlgebraEquifier, ofAlgebraEquifier])

/-- The counit of the monad-algebra/joint-equifier equivalence, with identity components. -/
def ofToAlgebraEquifierIso : ofAlgebraEquifier T ⋙ toAlgebraEquifier T ≅
    𝟭 (algebraEquifier T).FullSubcategory :=
  NatIso.ofComponents (fun X ↦ Iso.refl X) (fun _ ↦ by
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    simp [toAlgebraEquifier, ofAlgebraEquifier])

/-- Eilenberg–Moore algebras for a monad are equivalent to the joint equifier of the unit and
associativity pairs in the monad's underlying endofunctor inserter. -/
def algebraEquifierEquivalence : T.Algebra ≌ (algebraEquifier T).FullSubcategory where
  functor := toAlgebraEquifier T
  inverse := ofAlgebraEquifier T
  unitIso := toOfAlgebraEquifierIso T
  counitIso := ofToAlgebraEquifierIso T
  functor_unitIso_comp A := by
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    -- Reduce both natural isomorphisms to identity components.
    simp [toOfAlgebraEquifierIso, ofToAlgebraEquifierIso, toAlgebraEquifier, NatIso.ofComponents]

/-- The forward monad-algebra equivalence is strictly compatible with the forgetful functors. -/
lemma toAlgebraEquifier_comp_forget : toAlgebraEquifier T ⋙
    (algebraEquifier T).ι ⋙ Inserter.proj (T : C ⥤ C) (𝟭 C) = T.forget :=
  rfl

/-- The inverse monad-algebra equivalence is strictly compatible with the forgetful functors. -/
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

@[simp]
lemma toOfAlgebraEquifierIso_hom_app_f (A : T.Algebra) :
    ((toOfAlgebraEquifierIso T).hom.app A).f = 𝟙 A.A := by
  simp [toOfAlgebraEquifierIso, NatIso.ofComponents]

@[simp]
lemma ofToAlgebraEquifierIso_hom_app_hom (X : (algebraEquifier T).FullSubcategory) :
    ((ofToAlgebraEquifierIso T).hom.app X).hom.hom = 𝟙 X.obj.obj := by
  simp [ofToAlgebraEquifierIso, NatIso.ofComponents]

@[simp]
lemma algebraEquifierEquivalence_unit_app_f (A : T.Algebra) :
    ((algebraEquifierEquivalence T).unit.app A).f = 𝟙 A.A :=
  toOfAlgebraEquifierIso_hom_app_f T A

@[simp]
lemma algebraEquifierEquivalence_counit_app_hom (X : (algebraEquifier T).FullSubcategory) :
    ((algebraEquifierEquivalence T).counit.app X).hom.hom = 𝟙 X.obj.obj :=
  ofToAlgebraEquifierIso_hom_app_hom T X

end Monad

namespace Comonad

variable (T : Comonad C)

/-- The structure map followed by comultiplication: the left path in the coassociativity law. -/
def coalgebraCoassocLeft : Inserter.proj (𝟭 C) (T : C ⥤ C) ⟶
    Inserter.proj (𝟭 C) (T : C ⥤ C) ⋙ (T : C ⥤ C) ⋙ (T : C ⥤ C) where
  app X := X.hom ≫ T.δ.app X.obj
  naturality X Y f := by
    -- The inserter square, followed by naturality of `δ`.
    dsimp
    calc
      f.hom ≫ Y.hom ≫ T.δ.app Y.obj = (X.hom ≫ T.map f.hom) ≫ T.δ.app Y.obj := by
        simpa only [Functor.id_map, Category.assoc] using
          congrArg (fun k ↦ k ≫ T.δ.app Y.obj) (Inserter.comm f)
      _ = X.hom ≫ (T.map f.hom ≫ T.δ.app Y.obj) := Category.assoc _ _ _
      _ = X.hom ≫ (T.δ.app X.obj ≫ T.map (T.map f.hom)) := by
        simpa only [Functor.comp_map] using
          congrArg (fun k ↦ X.hom ≫ k) (T.δ.naturality f.hom)
      _ = (X.hom ≫ T.δ.app X.obj) ≫ T.map (T.map f.hom) :=
        (Category.assoc X.hom (T.δ.app X.obj) (T.map (T.map f.hom))).symm

@[simp]
lemma coalgebraCoassocLeft_app (X : Inserter (𝟭 C) (T : C ⥤ C)) :
    (coalgebraCoassocLeft T).app X = X.hom ≫ T.δ.app X.obj :=
  rfl

/-- The structure map followed by its image under `T`: the other coassociativity path. -/
def coalgebraCoassocRight : Inserter.proj (𝟭 C) (T : C ⥤ C) ⟶
    Inserter.proj (𝟭 C) (T : C ⥤ C) ⋙ (T : C ⥤ C) ⋙ (T : C ⥤ C) where
  app X := X.hom ≫ T.map X.hom
  naturality X Y f := by
    -- Use the inserter square before and after applying `T` to it.
    dsimp
    calc
      f.hom ≫ Y.hom ≫ T.map Y.hom = (X.hom ≫ T.map f.hom) ≫ T.map Y.hom := by
        simpa only [Functor.id_map, Category.assoc] using
          congrArg (fun k ↦ k ≫ T.map Y.hom) (Inserter.comm f)
      _ = X.hom ≫ (T.map f.hom ≫ T.map Y.hom) := Category.assoc _ _ _
      _ = X.hom ≫ T.map (f.hom ≫ Y.hom) := by rw [T.map_comp]
      _ = X.hom ≫ T.map (X.hom ≫ T.map f.hom) := by
        simpa only [Functor.id_map] using
          congrArg (fun k ↦ X.hom ≫ T.map k) (Inserter.comm f)
      _ = X.hom ≫ (T.map X.hom ≫ T.map (T.map f.hom)) := by rw [T.map_comp]
      _ = (X.hom ≫ T.map X.hom) ≫ T.map (T.map f.hom) :=
        (Category.assoc X.hom (T.map X.hom) (T.map (T.map f.hom))).symm

@[simp]
lemma coalgebraCoassocRight_app (X : Inserter (𝟭 C) (T : C ⥤ C)) :
    (coalgebraCoassocRight T).app X = X.hom ≫ T.map X.hom :=
  rfl

/-- The common source of the two comonad-coalgebra equations is projection to the base. -/
def coalgebraSource : Bool → Inserter (𝟭 C) (T : C ⥤ C) ⥤ C
  | _ => Inserter.proj (𝟭 C) (T : C ⥤ C)

/-- The targets of the two comonad-coalgebra equations: the projection for `false`, and its
twice-`T`-shift for `true`. -/
def coalgebraTarget : Bool → Inserter (𝟭 C) (T : C ⥤ C) ⥤ C
  | false => Inserter.proj (𝟭 C) (T : C ⥤ C)
  | true => Inserter.proj (𝟭 C) (T : C ⥤ C) ⋙ (T : C ⥤ C) ⋙ (T : C ⥤ C)

/-- Left sides of the counit equation at `false` and coassociativity equation at `true`. -/
def coalgebraEquifierLeft : ∀ b, coalgebraSource T b ⟶ coalgebraTarget T b
  | false => CopointedEndofunctor.Coalgebra.counitEnd (T : C ⥤ C) T.ε
  | true => coalgebraCoassocLeft T

/-- Right sides of the counit equation at `false` and coassociativity equation at `true`. -/
def coalgebraEquifierRight : ∀ b, coalgebraSource T b ⟶ coalgebraTarget T b
  | false => 𝟙 _
  | true => coalgebraCoassocRight T

/-- The joint equifier of the counit and coassociativity pairs for comonad coalgebras. -/
def coalgebraEquifier : ObjectProperty (Inserter (𝟭 C) (T : C ⥤ C)) :=
  jointEquifier (coalgebraEquifierLeft T) (coalgebraEquifierRight T)

/-- Extract the counit law from membership in the comonad-coalgebra joint equifier. -/
lemma counit_of_mem_coalgebraEquifier {X : Inserter (𝟭 C) (T : C ⥤ C)}
    (h : coalgebraEquifier T X) : X.hom ≫ T.ε.app X.obj = 𝟙 X.obj := by
  have h' := app_eq_of_mem_jointEquifier (φ := coalgebraEquifierLeft T)
    (ψ := coalgebraEquifierRight T) h false
  simpa only [coalgebraEquifierLeft, coalgebraEquifierRight, coalgebraSource, coalgebraTarget,
    CopointedEndofunctor.Coalgebra.counitEnd_app, NatTrans.id_app, Inserter.proj_obj] using h'

/-- Extract the coassociativity law from membership in the comonad-coalgebra joint equifier. -/
lemma coassoc_of_mem_coalgebraEquifier {X : Inserter (𝟭 C) (T : C ⥤ C)}
    (h : coalgebraEquifier T X) : X.hom ≫ T.δ.app X.obj = X.hom ≫ T.map X.hom := by
  have h' := app_eq_of_mem_jointEquifier (φ := coalgebraEquifierLeft T)
    (ψ := coalgebraEquifierRight T) h true
  simpa only [coalgebraEquifierLeft, coalgebraEquifierRight, coalgebraSource, coalgebraTarget,
    coalgebraCoassocLeft_app, coalgebraCoassocRight_app, Functor.comp_map] using h'

/-- Introduce membership in the comonad-coalgebra joint equifier from exactly its two laws. -/
lemma mem_coalgebraEquifier {X : Inserter (𝟭 C) (T : C ⥤ C)}
    (counit : X.hom ≫ T.ε.app X.obj = 𝟙 X.obj)
    (coassoc : X.hom ≫ T.δ.app X.obj = X.hom ≫ T.map X.hom) : coalgebraEquifier T X := by
  apply mem_jointEquifier
  intro b
  cases b
  · simpa only [coalgebraEquifierLeft, coalgebraEquifierRight, coalgebraSource, coalgebraTarget,
      CopointedEndofunctor.Coalgebra.counitEnd_app, NatTrans.id_app, Inserter.proj_obj] using counit
  · simpa only [coalgebraEquifierLeft, coalgebraEquifierRight, coalgebraSource, coalgebraTarget,
      coalgebraCoassocLeft_app, coalgebraCoassocRight_app, Functor.comp_map] using coassoc

/-- Membership in the comonad-coalgebra joint equifier is precisely its two defining laws. -/
@[simp]
lemma mem_coalgebraEquifier_iff (X : Inserter (𝟭 C) (T : C ⥤ C)) :
    coalgebraEquifier T X ↔
      (X.hom ≫ T.ε.app X.obj = 𝟙 X.obj) ∧
        (X.hom ≫ T.δ.app X.obj = X.hom ≫ T.map X.hom) := by
  constructor
  · intro h
    exact ⟨counit_of_mem_coalgebraEquifier T h, coassoc_of_mem_coalgebraEquifier T h⟩
  · rintro ⟨counit, coassoc⟩
    exact mem_coalgebraEquifier T counit coassoc

/-- The forward functor from Eilenberg–Moore coalgebras to their two-pair joint equifier. -/
def toCoalgebraEquifier : T.Coalgebra ⥤ (coalgebraEquifier T).FullSubcategory where
  obj A :=
    { obj := { obj := A.A, hom := A.a }
      property := mem_coalgebraEquifier T A.counit A.coassoc }
  -- The inserter equation is the reverse of the coalgebra morphism equation.
  map f := ObjectProperty.homMk { hom := f.f, comm := f.h.symm }

/-- The inverse functor from the two-pair joint equifier to Eilenberg–Moore coalgebras. -/
def ofCoalgebraEquifier : (coalgebraEquifier T).FullSubcategory ⥤ T.Coalgebra where
  obj X :=
    { A := X.obj.obj
      a := X.obj.hom
      counit := counit_of_mem_coalgebraEquifier T X.property
      coassoc := coassoc_of_mem_coalgebraEquifier T X.property }
  map f :=
    { f := f.hom.hom
      h := by simpa only [Functor.id_map] using f.hom.comm.symm }

@[simp]
lemma toCoalgebraEquifier_obj_A (A : T.Coalgebra) :
    ((toCoalgebraEquifier T).obj A).obj.obj = A.A :=
  rfl

@[simp]
lemma toCoalgebraEquifier_obj_a (A : T.Coalgebra) :
    ((toCoalgebraEquifier T).obj A).obj.hom = A.a :=
  rfl

@[simp]
lemma toCoalgebraEquifier_map_hom {A B : T.Coalgebra} (f : A ⟶ B) :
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
  NatIso.ofComponents (fun A ↦ Iso.refl A) (fun _ ↦ by
    apply Coalgebra.Hom.ext
    simp [toCoalgebraEquifier, ofCoalgebraEquifier])

/-- The counit of the comonad-coalgebra/joint-equifier equivalence, with identity components. -/
def ofToCoalgebraEquifierIso : ofCoalgebraEquifier T ⋙ toCoalgebraEquifier T ≅
    𝟭 (coalgebraEquifier T).FullSubcategory :=
  NatIso.ofComponents (fun X ↦ Iso.refl X) (fun _ ↦ by
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    simp [toCoalgebraEquifier, ofCoalgebraEquifier])

/-- Eilenberg–Moore coalgebras for a comonad are equivalent to the joint equifier of the counit
and coassociativity pairs in the comonad's underlying endofunctor inserter. -/
def coalgebraEquifierEquivalence : T.Coalgebra ≌ (coalgebraEquifier T).FullSubcategory where
  functor := toCoalgebraEquifier T
  inverse := ofCoalgebraEquifier T
  unitIso := toOfCoalgebraEquifierIso T
  counitIso := ofToCoalgebraEquifierIso T
  functor_unitIso_comp A := by
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    -- Reduce both natural isomorphisms to identity components.
    simp [toOfCoalgebraEquifierIso, ofToCoalgebraEquifierIso, toCoalgebraEquifier,
      NatIso.ofComponents]

/-- The forward comonad-coalgebra equivalence is strictly compatible with forgetful functors. -/
lemma toCoalgebraEquifier_comp_forget : toCoalgebraEquifier T ⋙
    (coalgebraEquifier T).ι ⋙ Inserter.proj (𝟭 C) (T : C ⥤ C) = T.forget :=
  rfl

/-- The inverse comonad-coalgebra equivalence is strictly compatible with forgetful functors. -/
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

@[simp]
lemma toOfCoalgebraEquifierIso_hom_app_f (A : T.Coalgebra) :
    ((toOfCoalgebraEquifierIso T).hom.app A).f = 𝟙 A.A := by
  simp [toOfCoalgebraEquifierIso, NatIso.ofComponents]

@[simp]
lemma ofToCoalgebraEquifierIso_hom_app_hom (X : (coalgebraEquifier T).FullSubcategory) :
    ((ofToCoalgebraEquifierIso T).hom.app X).hom.hom = 𝟙 X.obj.obj := by
  simp [ofToCoalgebraEquifierIso, NatIso.ofComponents]

@[simp]
lemma coalgebraEquifierEquivalence_unit_app_f (A : T.Coalgebra) :
    ((coalgebraEquifierEquivalence T).unit.app A).f = 𝟙 A.A :=
  toOfCoalgebraEquifierIso_hom_app_f T A

@[simp]
lemma coalgebraEquifierEquivalence_counit_app_hom (X : (coalgebraEquifier T).FullSubcategory) :
    ((coalgebraEquifierEquivalence T).counit.app X).hom.hom = 𝟙 X.obj.obj :=
  ofToCoalgebraEquifierIso_hom_app_hom T X

end Comonad

end CategoryTheory
