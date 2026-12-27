/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.RingTheory.LambdaRing.Arithmetic.PerfectlyCovered
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# The category of arithmetic `Λ`-rings

`TauCeti.ArithmeticLambdaRingCat` is the category of commutative rings with an arithmetic
`Λ`-structure (`TauCeti.ArithmeticLambdaStructure`), with `Λ`-maps as morphisms. Its forgetful
functor to `CommRingCat` is faithful and reflects isomorphisms. It is not full: the translation
`X ↦ X + 1` of the toric `Λ`-ring `ℤ[X]` is not a `Λ`-map.

The Adams operations are natural: `ψ_n` is an endomorphism of the identity functor
(`TauCeti.ArithmeticLambdaRingCat.adamsNatTrans`).

The perfectly covered `Λ`-rings, those whose Adams operations are faithfully flat, form the full
subcategory `TauCeti.PerfectlyCoveredLambdaRingCat`.

## Main declarations

* `TauCeti.ArithmeticLambdaRingCat`: the category, with object constructor `of`.
* `TauCeti.ArithmeticLambdaRingCat.Hom.hom`, `TauCeti.ArithmeticLambdaRingCat.ofHom`: conversions
  between morphisms and `Λ`-maps.
* The forgetful functor `forget₂ ArithmeticLambdaRingCat CommRingCat`.
* `TauCeti.ArithmeticLambdaRingCat.isoOfRingEquiv`: the isomorphism given by a bijective `Λ`-map.
* `TauCeti.ArithmeticLambdaRingCat.adams`, `TauCeti.ArithmeticLambdaRingCat.adamsNatTrans`: the
  Adams operations as morphisms and as natural transformations.
* `TauCeti.PerfectlyCoveredLambdaRingCat`: the full subcategory of perfectly covered `Λ`-rings.

## References

* L. Hesselholt, *The big de Rham–Witt complex*, Acta Math. 214 (2015), §1.
* Mathlib's `Mathlib.Algebra.Category.Ring.Basic`, for the concrete-category construction.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti

/-- The category of commutative rings with an arithmetic `Λ`-structure. -/
structure ArithmeticLambdaRingCat : Type (u + 1) where
  /-- Bundle a commutative ring with an arithmetic `Λ`-structure. -/
  of ::
  /-- The underlying type. -/
  {carrier : Type u}
  /-- The ring structure. -/
  [commRing : CommRing carrier]
  /-- The `Λ`-structure. -/
  lambda : ArithmeticLambdaStructure carrier

attribute [instance] ArithmeticLambdaRingCat.commRing

initialize_simps_projections ArithmeticLambdaRingCat (-commRing)

namespace ArithmeticLambdaRingCat

instance instCoeSort : CoeSort ArithmeticLambdaRingCat.{u} (Type u) :=
  ⟨carrier⟩

attribute [coe] carrier

theorem coe_of {A : Type u} [CommRing A] (Λ : ArithmeticLambdaStructure A) : (of Λ : Type u) = A :=
  rfl

theorem of_lambda (A : ArithmeticLambdaRingCat.{u}) : of A.lambda = A :=
  rfl

/-- A morphism of bundled `Λ`-rings. -/
@[ext]
structure Hom (A B : ArithmeticLambdaRingCat.{u}) where
  _mkInternal ::
  /-- The underlying `Λ`-map. Use `Hom.hom` instead. -/
  hom' : ArithmeticLambdaHom A.lambda B.lambda

instance instCategory : Category ArithmeticLambdaRingCat.{u} where
  Hom A B := Hom A B
  id A := ⟨ArithmeticLambdaHom.id A.lambda⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance instConcreteCategory : ConcreteCategory ArithmeticLambdaRingCat.{u}
    (fun A B ↦ ArithmeticLambdaHom A.lambda B.lambda) where
  hom := Hom.hom'
  ofHom f := ⟨f⟩
  id_apply {A} a := congrFun (ArithmeticLambdaHom.coe_id (Λ := A.lambda)) a
  comp_apply f g a := ArithmeticLambdaHom.comp_apply g.hom' f.hom' a

/-- The `Λ`-map underlying a morphism of `Λ`-rings. -/
abbrev Hom.hom {A B : ArithmeticLambdaRingCat.{u}} (f : Hom A B) :
    ArithmeticLambdaHom A.lambda B.lambda :=
  ConcreteCategory.hom (C := ArithmeticLambdaRingCat) f

/-- Use the `ConcreteCategory.hom` projection for `@[simps]` lemmas. -/
def Hom.Simps.hom (A B : ArithmeticLambdaRingCat.{u}) (f : Hom A B) :
    ArithmeticLambdaHom A.lambda B.lambda :=
  f.hom

initialize_simps_projections Hom (hom' → hom)

section OfHom

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] {Λ : ArithmeticLambdaStructure A}
  {Λ' : ArithmeticLambdaStructure B} {Λ'' : ArithmeticLambdaStructure C}

/-- The morphism of bundled `Λ`-rings given by a `Λ`-map. -/
abbrev ofHom (f : ArithmeticLambdaHom Λ Λ') : of Λ ⟶ of Λ' :=
  ConcreteCategory.ofHom (C := ArithmeticLambdaRingCat) f

@[simp]
theorem hom_ofHom (f : ArithmeticLambdaHom Λ Λ') : (ofHom f).hom = f :=
  rfl

@[simp]
theorem ofHom_id : ofHom (ArithmeticLambdaHom.id Λ) = 𝟙 (of Λ) :=
  rfl

@[simp]
theorem ofHom_comp (f : ArithmeticLambdaHom Λ Λ') (g : ArithmeticLambdaHom Λ' Λ'') :
    ofHom (g.comp f) = ofHom f ≫ ofHom g :=
  rfl

end OfHom

variable {A B C : ArithmeticLambdaRingCat.{u}}

@[simp]
theorem ofHom_hom (f : A ⟶ B) : ofHom f.hom = f :=
  rfl

@[simp]
theorem hom_id : (𝟙 A : A ⟶ A).hom = ArithmeticLambdaHom.id A.lambda :=
  rfl

@[simp]
theorem hom_comp (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).hom = g.hom.comp f.hom :=
  rfl

/-- Morphisms of `Λ`-rings are equal if their underlying `Λ`-maps are. -/
@[ext]
theorem hom_ext {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- The forgetful functor from `Λ`-rings to commutative rings. -/
instance hasForgetToCommRingCat : HasForget₂ ArithmeticLambdaRingCat.{u} CommRingCat.{u} where
  forget₂ :=
    { obj A := CommRingCat.of A
      map f := CommRingCat.ofHom f.hom }

@[simp]
theorem forget₂_commRingCat_obj (A : ArithmeticLambdaRingCat.{u}) :
    (forget₂ ArithmeticLambdaRingCat CommRingCat).obj A = CommRingCat.of A :=
  rfl

@[simp]
theorem forget₂_commRingCat_map (f : A ⟶ B) :
    (forget₂ ArithmeticLambdaRingCat CommRingCat).map f = CommRingCat.ofHom f.hom :=
  rfl

/-- The isomorphism of bundled `Λ`-rings given by a `Λ`-map `f` and a ring isomorphism with the same
underlying map. -/
@[no_expose]
def isoOfRingEquiv (f : ArithmeticLambdaHom A.lambda B.lambda) (e : A ≃+* B)
    (he : ∀ a, e a = f a) : A ≅ B where
  hom := ofHom f
  inv := ofHom (f.inverse e he)
  hom_inv_id := by ext1; simp
  inv_hom_id := by ext1; simp

@[simp]
theorem isoOfRingEquiv_hom (f : ArithmeticLambdaHom A.lambda B.lambda) (e : A ≃+* B)
    (he : ∀ a, e a = f a) : (isoOfRingEquiv f e he).hom = ofHom f :=
  (rfl)

@[simp]
theorem isoOfRingEquiv_inv (f : ArithmeticLambdaHom A.lambda B.lambda) (e : A ≃+* B)
    (he : ∀ a, e a = f a) : (isoOfRingEquiv f e he).inv = ofHom (f.inverse e he) :=
  (rfl)

/-- A `Λ`-map which is an isomorphism of rings is an isomorphism of `Λ`-rings. -/
instance reflectsIsomorphisms_forget₂ :
    (forget₂ ArithmeticLambdaRingCat.{u} CommRingCat.{u}).ReflectsIsomorphisms where
  reflects f _ := by
    have hf : Function.Bijective f.hom := by
      simpa using ConcreteCategory.bijective_of_isIso
        ((forget₂ ArithmeticLambdaRingCat CommRingCat).map f)
    exact (isoOfRingEquiv f.hom (RingEquiv.ofBijective f.hom hf) (by simp)).isIso_hom

-- Reducible in implicit arguments, so that `simp` lemmas about objects which depend on
-- `(A.adams n).hom` still apply after `hom_adams`.
/-- The Adams operation `ψ_n` of a `Λ`-ring as an endomorphism in the category of `Λ`-rings. -/
@[implicit_reducible]
def adams (A : ArithmeticLambdaRingCat.{u}) (n : ℕ+) : A ⟶ A :=
  ofHom (A.lambda.adamsHom n)

@[simp]
theorem hom_adams (A : ArithmeticLambdaRingCat.{u}) (n : ℕ+) :
    (A.adams n).hom = A.lambda.adamsHom n :=
  rfl

@[simp]
theorem adams_one (A : ArithmeticLambdaRingCat.{u}) : A.adams 1 = 𝟙 A := by
  ext
  simp

@[reassoc (attr := simp)]
theorem adams_comp_adams (A : ArithmeticLambdaRingCat.{u}) (m n : ℕ+) :
    A.adams m ≫ A.adams n = A.adams (m * n) := by
  ext
  simp [mul_comm]

/-- The Adams operations are natural. -/
@[reassoc]
theorem adams_naturality (f : A ⟶ B) (n : ℕ+) : A.adams n ≫ f = f ≫ B.adams n := by
  ext
  simp

/-- The Adams operation `ψ_n` as an endomorphism of the identity functor of the category of
`Λ`-rings. -/
@[no_expose]
def adamsNatTrans (n : ℕ+) : 𝟭 ArithmeticLambdaRingCat.{u} ⟶ 𝟭 ArithmeticLambdaRingCat.{u} where
  app A := A.adams n
  naturality _ _ f := (adams_naturality f n).symm

@[simp]
theorem adamsNatTrans_app (n : ℕ+) (A : ArithmeticLambdaRingCat.{u}) :
    (adamsNatTrans n).app A = A.adams n :=
  (rfl)

end ArithmeticLambdaRingCat

/-- The property of `Λ`-rings of being perfectly covered: all Adams operations are faithfully
flat. -/
def ArithmeticLambdaRingCat.isPerfectlyCovered : ObjectProperty ArithmeticLambdaRingCat.{u} :=
  fun A ↦ A.lambda.IsPerfectlyCovered

@[simp]
theorem ArithmeticLambdaRingCat.isPerfectlyCovered_iff (A : ArithmeticLambdaRingCat.{u}) :
    isPerfectlyCovered A ↔ A.lambda.IsPerfectlyCovered :=
  Iff.rfl

/-- The category of perfectly covered `Λ`-rings, with all `Λ`-maps as morphisms. -/
abbrev PerfectlyCoveredLambdaRingCat : Type (u + 1) :=
  ArithmeticLambdaRingCat.isPerfectlyCovered.{u}.FullSubcategory

end TauCeti
