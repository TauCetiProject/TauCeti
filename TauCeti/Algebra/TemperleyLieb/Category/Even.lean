/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Sign
public import TauCeti.CategoryTheory.Monoidal.Subcategory
import TauCeti.CategoryTheory.Monoidal.Functor
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The even part of the Temperley–Lieb category

The objects `of n` with `n` even contain the unit and are closed under tensor products, so they
form a monoidal full subcategory `TauCeti.TLCat.EvenPart R δ` of `TLCat R δ`.

Let `δ + δ' = 0`. The sign functor `TauCeti.TLCat.signFunctorOfAddEqZero` is an equivalence from
`TLCat R δ` to `TLCat R δ'` which preserves tensor products of morphisms only up to signs. On the
even parts these signs are `1`, so it restricts to a monoidal equivalence
`TauCeti.TLCat.evenSignEquivalenceOfAddEqZero`, which is the identity on objects and has identity
structure morphisms. The even parts at `δ` and at `δ'` are therefore isomorphic as monoidal
categories. No hypothesis on `R` is needed.

## Main definitions

* `TauCeti.TLCat.EvenPart`: the even part.
* `TauCeti.TLCat.evenSignFunctorOfAddEqZero`: the restriction of the sign functor, with its linear
  and monoidal structure.
* `TauCeti.TLCat.evenSignEquivalenceOfAddEqZero`: the monoidal equivalence it gives.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

variable (R : Type u) [CommRing R] (δ : R)

/-- The objects of the Temperley–Lieb category with an even number of points. -/
def isEven : ObjectProperty (TLCat R δ) := fun X => Even X.as

variable {R δ}

@[simp]
theorem isEven_iff (X : TLCat R δ) : isEven R δ X ↔ Even X.as := Iff.rfl

instance : (isEven R δ).IsMonoidal where
  prop_unit := by simp
  prop_tensor X Y hX hY := by
    rw [isEven_iff] at hX hY ⊢
    simpa using hX.add hY

variable (R δ) in
/-- The **even part** of the Temperley–Lieb category: the monoidal full subcategory on the objects
with an even number of points. -/
abbrev EvenPart : Type := (isEven R δ).FullSubcategory

variable {δ' : R} (h : δ + δ' = 0)

/-- **The sign functor on even parts**, for `δ + δ' = 0`: the identity on objects, and
multiplication by the sign on diagrams.

The definition is exposed because the statements about its structure morphisms use that it is the
identity on objects. -/
@[expose]
noncomputable def evenSignFunctorOfAddEqZero : EvenPart R δ ⥤ EvenPart R δ' :=
  (isEven R δ').lift ((isEven R δ).ι ⋙ signFunctorOfAddEqZero h) fun X => by simpa using X.property

@[simp]
theorem evenSignFunctorOfAddEqZero_obj_obj (X : EvenPart R δ) :
    ((evenSignFunctorOfAddEqZero h).obj X).obj = (signFunctorOfAddEqZero h).obj X.obj := (rfl)

/-- The sign functor on even parts preserves the unit object. -/
@[simp]
theorem evenSignFunctorOfAddEqZero_obj_tensorUnit :
    (evenSignFunctorOfAddEqZero h).obj (𝟙_ (EvenPart R δ)) = 𝟙_ (EvenPart R δ') := rfl

/-- The sign functor on even parts preserves tensor products of objects. -/
@[simp]
theorem evenSignFunctorOfAddEqZero_obj_tensorObj (X Y : EvenPart R δ) :
    (evenSignFunctorOfAddEqZero h).obj (X ⊗ Y) =
      (evenSignFunctorOfAddEqZero h).obj X ⊗ (evenSignFunctorOfAddEqZero h).obj Y := rfl

/-- The sign functors on even parts at `δ` and at `δ'` are inverse to each other on objects. -/
@[simp]
theorem evenSignFunctorOfAddEqZero_obj_evenSignFunctorOfAddEqZero_obj (X : EvenPart R δ) :
    (evenSignFunctorOfAddEqZero ((add_comm δ' δ).trans h)).obj
      ((evenSignFunctorOfAddEqZero h).obj X) = X := rfl

@[simp]
theorem evenSignFunctorOfAddEqZero_map_hom {X Y : EvenPart R δ} (f : X ⟶ Y) :
    ((evenSignFunctorOfAddEqZero h).map f).hom = (signFunctorOfAddEqZero h).map f.hom := (rfl)

instance : (evenSignFunctorOfAddEqZero h).Additive :=
  inferInstanceAs
    ((isEven R δ').lift ((isEven R δ).ι ⋙ signFunctorOfAddEqZero h) _).Additive

instance : (evenSignFunctorOfAddEqZero h).Linear R :=
  inferInstanceAs
    (((isEven R δ').lift ((isEven R δ).ι ⋙ signFunctorOfAddEqZero h) _).Linear R)

/-- The monoidal structure of the sign functor restricted to the even part. Its structure morphisms
are identities, because the functor is the identity on objects. -/
private noncomputable def ιCompSignCoreMonoidal :
    ((isEven R δ).ι ⋙ signFunctorOfAddEqZero h).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f Z := by simp
  μIso_hom_natural_right Z f := by
    simp [signFunctorOfAddEqZero_map_whiskerLeft_of_even h ((isEven_iff _).mp Z.property)]
  associativity X Y Z := by simp
  left_unitality X := by simp
  right_unitality X := by simp

/-- **On even parts the sign functor is monoidal**, with identity structure morphisms:
`evenSignFunctorOfAddEqZero_ε`, `evenSignFunctorOfAddEqZero_μ`, and
`evenSignFunctorOfAddEqZero_η`, `evenSignFunctorOfAddEqZero_δ` for their inverses. -/
@[no_expose]
noncomputable instance : (evenSignFunctorOfAddEqZero h).Monoidal :=
  letI := (ιCompSignCoreMonoidal h).toMonoidal
  (isEven R δ').monoidalLift ((isEven R δ).ι ⋙ signFunctorOfAddEqZero h) _

@[simp]
theorem evenSignFunctorOfAddEqZero_ε :
    ε (evenSignFunctorOfAddEqZero h) = 𝟙 (𝟙_ (EvenPart R δ')) := (rfl)

@[simp]
theorem evenSignFunctorOfAddEqZero_η :
    η (evenSignFunctorOfAddEqZero h) = 𝟙 (𝟙_ (EvenPart R δ')) := (rfl)

@[simp]
theorem evenSignFunctorOfAddEqZero_μ (X Y : EvenPart R δ) :
    μ (evenSignFunctorOfAddEqZero h) X Y =
      𝟙 ((evenSignFunctorOfAddEqZero h).obj X ⊗ (evenSignFunctorOfAddEqZero h).obj Y) := (rfl)

@[simp]
theorem evenSignFunctorOfAddEqZero_δ (X Y : EvenPart R δ) :
    Functor.OplaxMonoidal.δ (evenSignFunctorOfAddEqZero h) X Y =
      𝟙 ((evenSignFunctorOfAddEqZero h).obj X ⊗ (evenSignFunctorOfAddEqZero h).obj Y) := (rfl)

/-- **The even parts of the Temperley–Lieb categories at opposite loop values are equivalent**, by
the functor that is the identity on objects and multiplies each diagram by its sign. The equivalence
is monoidal.

The definition is exposed because the statements about the components of the unit and the counit use
that both functors are the identity on objects. -/
@[expose, simps functor inverse]
noncomputable def evenSignEquivalenceOfAddEqZero : EvenPart R δ ≌ EvenPart R δ' where
  functor := evenSignFunctorOfAddEqZero h
  inverse := evenSignFunctorOfAddEqZero ((add_comm δ' δ).trans h)
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) fun f =>
    ObjectProperty.hom_ext _ ((signEquivalenceOfAddEqZero h).unitIso.hom.naturality f.hom)
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) fun f =>
    ObjectProperty.hom_ext _ ((signEquivalenceOfAddEqZero h).counitIso.hom.naturality f.hom)
  functor_unitIso_comp X :=
    ObjectProperty.hom_ext _ ((signEquivalenceOfAddEqZero h).functor_unitIso_comp X.obj)

@[simp]
theorem evenSignEquivalenceOfAddEqZero_unitIso_hom_app (X : EvenPart R δ) :
    (evenSignEquivalenceOfAddEqZero h).unitIso.hom.app X = 𝟙 X := (rfl)

@[simp]
theorem evenSignEquivalenceOfAddEqZero_unitIso_inv_app (X : EvenPart R δ) :
    (evenSignEquivalenceOfAddEqZero h).unitIso.inv.app X = 𝟙 X := (rfl)

@[simp]
theorem evenSignEquivalenceOfAddEqZero_counitIso_hom_app (X : EvenPart R δ') :
    (evenSignEquivalenceOfAddEqZero h).counitIso.hom.app X = 𝟙 X := (rfl)

@[simp]
theorem evenSignEquivalenceOfAddEqZero_counitIso_inv_app (X : EvenPart R δ') :
    (evenSignEquivalenceOfAddEqZero h).counitIso.inv.app X = 𝟙 X := (rfl)

noncomputable instance : (evenSignEquivalenceOfAddEqZero h).functor.Monoidal :=
  inferInstanceAs (evenSignFunctorOfAddEqZero h).Monoidal

noncomputable instance : (evenSignEquivalenceOfAddEqZero h).inverse.Monoidal :=
  inferInstanceAs (evenSignFunctorOfAddEqZero ((add_comm δ' δ).trans h)).Monoidal

/-- The unit of the equivalence is monoidal: its components and all structure morphisms are
identities. -/
private theorem isMonoidal_unit :
    NatTrans.IsMonoidal (F₁ := 𝟭 (EvenPart R δ))
      (F₂ := evenSignFunctorOfAddEqZero h ⋙ evenSignFunctorOfAddEqZero ((add_comm δ' δ).trans h))
      (evenSignEquivalenceOfAddEqZero h).unitIso.hom where
  unit := by simp
  tensor X Y := by simp

/-- The equivalence of the even parts is monoidal. -/
instance : (evenSignEquivalenceOfAddEqZero h).IsMonoidal :=
  have : NatTrans.IsMonoidal (evenSignEquivalenceOfAddEqZero h).unit := isMonoidal_unit h
  Equivalence.isMonoidal_of_isMonoidal_unit _

instance : (evenSignFunctorOfAddEqZero h).IsEquivalence :=
  (evenSignEquivalenceOfAddEqZero h).isEquivalence_functor

end TauCeti.TLCat
