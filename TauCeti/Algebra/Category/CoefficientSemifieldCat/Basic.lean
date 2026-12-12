/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import TauCeti.Algebra.Cluster.CoefficientSemifield.Hom
import Mathlib.CategoryTheory.Elementwise

/-!
# The category of coefficient semifields

`TauCeti.CoefficientSemifieldCat` bundles coefficient semifields in the sense of Fomin and
Zelevinsky, with homomorphisms of coefficient semifields as morphisms.

## Main definitions and results

* `TauCeti.CoefficientSemifieldCat`: the bundled category, with object constructor `of`.
* `TauCeti.CoefficientSemifieldCat.Hom.hom` and `TauCeti.CoefficientSemifieldCat.ofHom`:
  conversions between categorical morphisms and homomorphisms of coefficient semifields.
* `TauCeti.CoefficientSemifieldCat.hom_ext`: equality of morphisms from their underlying
  homomorphisms.
* The forgetful functor to `CommGrpCat`, forgetting the auxiliary addition.
* `RingEquiv.toCoefficientSemifieldCatIso` and
  `CategoryTheory.Iso.coefficientSemifieldCatIsoToRingEquiv`: conversion between isomorphisms
  of coefficient semifields, preserving multiplication and auxiliary addition, and categorical
  isomorphisms.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  §2.
* Mathlib's `Mathlib.Algebra.Category.Ring.Basic`, for the concrete-category construction.
-/

@[expose] public section

open CategoryTheory

universe u

namespace TauCeti

/-- The category of coefficient semifields. -/
structure CoefficientSemifieldCat : Type (u + 1) where
  /-- Construct a bundled coefficient semifield from its underlying type and instance. -/
  of ::
  /-- The underlying type. -/
  carrier : Type u
  /-- The coefficient-semifield structure. -/
  [str : CoefficientSemifield carrier]

attribute [instance] CoefficientSemifieldCat.str

initialize_simps_projections CoefficientSemifieldCat (-str)

namespace CoefficientSemifieldCat

instance : CoeSort CoefficientSemifieldCat.{u} (Type u) :=
  ⟨CoefficientSemifieldCat.carrier⟩

attribute [coe] CoefficientSemifieldCat.carrier

/-- A homomorphism between bundled coefficient semifields. -/
@[ext]
structure Hom (P Q : CoefficientSemifieldCat.{u}) where
  /-- The underlying homomorphism. Use `Hom.hom` to access it. -/
  hom' : CoefficientSemifieldHom P Q

instance : Category CoefficientSemifieldCat.{u} where
  Hom P Q := Hom P Q
  id P := ⟨CoefficientSemifieldHom.id P⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory CoefficientSemifieldCat.{u}
    (fun P Q ↦ CoefficientSemifieldHom P Q) where
  hom := Hom.hom'
  ofHom := Hom.mk
  id_apply _ := CoefficientSemifieldHom.id_apply _
  comp_apply f g x := CoefficientSemifieldHom.comp_apply g.hom' f.hom' x

variable {P Q R : CoefficientSemifieldCat.{u}}

/-- The homomorphism of coefficient semifields underlying a categorical morphism. -/
abbrev Hom.hom (f : P ⟶ Q) : CoefficientSemifieldHom P Q :=
  ConcreteCategory.hom (C := CoefficientSemifieldCat) f

/-- Regard a homomorphism of coefficient semifields as a categorical morphism. -/
abbrev ofHom {P Q : Type u} [CoefficientSemifield P] [CoefficientSemifield Q]
    (f : CoefficientSemifieldHom P Q) : of P ⟶ of Q :=
  ConcreteCategory.ofHom (C := CoefficientSemifieldCat) f

/-- Use the `ConcreteCategory.hom` projection for `@[simps]` lemmas. -/
def Hom.Simps.hom (P Q : CoefficientSemifieldCat.{u}) (f : Hom P Q) :
    CoefficientSemifieldHom P Q :=
  f.hom

initialize_simps_projections Hom (hom' → hom)

/-- The carrier of a bundled coefficient semifield is the type it bundles. -/
@[simp]
theorem coe_of (P : Type u) [CoefficientSemifield P] : (of P : Type u) = P :=
  rfl

/-- The underlying homomorphism of the identity is the identity homomorphism. -/
@[simp]
theorem hom_id : (𝟙 P : P ⟶ P).hom = CoefficientSemifieldHom.id P :=
  rfl

/-- The underlying homomorphism of a composite is the composite of the underlying maps. -/
@[simp]
theorem hom_comp (f : P ⟶ Q) (g : Q ⟶ R) : (f ≫ g).hom = g.hom.comp f.hom :=
  rfl

/-- Constructing a categorical morphism preserves its underlying homomorphism. -/
@[simp]
theorem hom_ofHom {P Q : Type u} [CoefficientSemifield P] [CoefficientSemifield Q]
    (f : CoefficientSemifieldHom P Q) : (ofHom f).hom = f :=
  rfl

/-- A categorical morphism is recovered from its underlying homomorphism. -/
@[simp]
theorem ofHom_hom (f : P ⟶ Q) : ofHom f.hom = f :=
  rfl

/-- Converting the identity homomorphism gives the identity morphism. -/
@[simp]
theorem ofHom_id {P : Type u} [CoefficientSemifield P] :
    ofHom (CoefficientSemifieldHom.id P) = 𝟙 (of P) :=
  rfl

/-- Converting a composite homomorphism gives the composite morphism. -/
@[simp]
theorem ofHom_comp {P Q R : Type u} [CoefficientSemifield P] [CoefficientSemifield Q]
    [CoefficientSemifield R] (f : CoefficientSemifieldHom P Q)
    (g : CoefficientSemifieldHom Q R) : ofHom (g.comp f) = ofHom f ≫ ofHom g :=
  rfl

/-- Categorical morphisms are equal if their underlying homomorphisms agree. -/
@[ext]
theorem hom_ext {f g : P ⟶ Q} (h : f.hom = g.hom) : f = g :=
  ConcreteCategory.ext h

/-- The forgetful functor to commutative groups, forgetting the auxiliary addition. -/
instance hasForgetToCommGrpCat : HasForget₂ CoefficientSemifieldCat.{u} CommGrpCat.{u} where
  forget₂ :=
    { obj P := CommGrpCat.of P
      map f := CommGrpCat.ofHom f.hom.toMonoidHom }

end CoefficientSemifieldCat

end TauCeti

open TauCeti

/-- An isomorphism of coefficient semifields, preserving multiplication and auxiliary addition,
gives an isomorphism of the associated objects. -/
@[simps]
def RingEquiv.toCoefficientSemifieldCatIso {P Q : Type u} [CoefficientSemifield P]
    [CoefficientSemifield Q] (e : P ≃+* Q) :
    CoefficientSemifieldCat.of P ≅ CoefficientSemifieldCat.of Q where
  hom := CoefficientSemifieldCat.ofHom e.toCoefficientSemifieldHom
  inv := CoefficientSemifieldCat.ofHom e.symm.toCoefficientSemifieldHom

/-- An isomorphism of bundled coefficient semifields gives an equivalence of their carriers
preserving multiplication and auxiliary addition. -/
def CategoryTheory.Iso.coefficientSemifieldCatIsoToRingEquiv
    {P Q : CoefficientSemifieldCat.{u}} (e : P ≅ Q) : P ≃+* Q :=
  { e.hom.hom.toMonoidHom, e.hom.hom.toAddHom with
    invFun := e.inv.hom
    left_inv := e.hom_inv_id_apply
    right_inv := e.inv_hom_id_apply }

/-- The equivalence associated to a categorical isomorphism applies its forward map. -/
@[simp]
theorem CategoryTheory.Iso.coefficientSemifieldCatIsoToRingEquiv_apply
    {P Q : CoefficientSemifieldCat.{u}} (e : P ≅ Q) (x : P) :
    e.coefficientSemifieldCatIsoToRingEquiv x = e.hom.hom x :=
  rfl

/-- The inverse equivalence associated to a categorical isomorphism applies its inverse map. -/
@[simp]
theorem CategoryTheory.Iso.coefficientSemifieldCatIsoToRingEquiv_symm_apply
    {P Q : CoefficientSemifieldCat.{u}} (e : P ≅ Q) (x : Q) :
    e.coefficientSemifieldCatIsoToRingEquiv.symm x = e.inv.hom x :=
  rfl

/-- Converting an isomorphism of coefficient semifields to a categorical isomorphism and back
recovers it. -/
@[simp]
theorem RingEquiv.toCoefficientSemifieldCatIso_coefficientSemifieldCatIsoToRingEquiv
    {P Q : Type u} [CoefficientSemifield P] [CoefficientSemifield Q] (e : P ≃+* Q) :
    e.toCoefficientSemifieldCatIso.coefficientSemifieldCatIsoToRingEquiv = e := by
  ext x
  exact congrFun (RingEquiv.coe_toCoefficientSemifieldHom e) x

/-- Converting a categorical isomorphism to an isomorphism of coefficient semifields and back
recovers it. -/
@[simp]
theorem CategoryTheory.Iso.coefficientSemifieldCatIsoToRingEquiv_toCoefficientSemifieldCatIso
    {P Q : CoefficientSemifieldCat.{u}} (e : P ≅ Q) :
    e.coefficientSemifieldCatIsoToRingEquiv.toCoefficientSemifieldCatIso = e := by
  ext x
  exact congrFun (RingEquiv.coe_toCoefficientSemifieldHom _) x
