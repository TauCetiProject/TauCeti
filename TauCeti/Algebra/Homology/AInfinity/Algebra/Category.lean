/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Hom.Iso

/-!
# The category of `A∞` algebras

`TauCeti.AInfinityAlgCat R` bundles uncurved nonunital `A∞` algebras over `R`, with the morphisms
`TauCeti.AInfinityHom`.  An `A∞` morphism is not a function on the underlying modules but a
morphism of bar constructions, so the category is not concrete over the carriers; instead it
comes with the **linear-part functor** `TauCeti.AInfinityAlgCat.linearPart` to `ModuleCat R`,
sending a morphism to its arity-one component `f₁`.

The hand-rolled isomorphism predicate `TauCeti.AInfinityHom.IsIso` is the categorical one
(`TauCeti.AInfinityAlgCat.isIso_ofHom_iff`), and the criterion
`TauCeti.AInfinityHom.isIso_iff_linearPart_bijective` says exactly that the linear-part functor
reflects isomorphisms (`TauCeti.AInfinityAlgCat.reflectsIsomorphisms_linearPart`).  The predicate
`AInfinityHom.IsIso` stays, since it compares algebras whose carriers lie in different universes.

## Main definitions

* `TauCeti.AInfinityAlgCat`: the category of `A∞` algebras, with object constructor
  `TauCeti.AInfinityAlgCat.of`.
* `TauCeti.AInfinityAlgCat.Hom.hom` and `TauCeti.AInfinityAlgCat.ofHom`: conversions between
  categorical morphisms and `TauCeti.AInfinityHom`.
* `TauCeti.AInfinityAlgCat.linearPart`: the linear-part functor to `ModuleCat R`.

## Main results

* `TauCeti.AInfinityAlgCat.hom_id`, `TauCeti.AInfinityAlgCat.hom_comp`,
  `TauCeti.AInfinityAlgCat.hom_ofHom`, `TauCeti.AInfinityAlgCat.ofHom_hom`: identities,
  composition and the conversion laws.
* `TauCeti.AInfinityAlgCat.isIso_ofHom_iff`: a morphism is a categorical isomorphism exactly when
  it is an `A∞` isomorphism.
* `TauCeti.AInfinityAlgCat.reflectsIsomorphisms_linearPart`: the linear-part functor reflects
  isomorphisms.

## References

* B. Keller, *Introduction to A-infinity algebras and modules*, Sections 3.4 and 3.6.
* K. Lefèvre-Hasegawa, *Sur les A∞-catégories*, Chapter 1.
-/

public section

open CategoryTheory

universe u r

namespace TauCeti

/-- Uncurved nonunital `A∞` algebras over a commutative ring `R`. -/
structure AInfinityAlgCat (R : Type r) [CommRing R] where
  /-- The underlying type. -/
  carrier : Type u
  /-- The additive group structure. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The module structure over `R`. -/
  [module : Module R carrier]
  /-- The `A∞` structure. -/
  str : AInfinityAlgebra R carrier

attribute [instance] AInfinityAlgCat.addCommGroup AInfinityAlgCat.module

namespace AInfinityAlgCat

variable {R : Type r} [CommRing R]

instance : CoeSort (AInfinityAlgCat.{u} R) (Type u) := ⟨carrier⟩

/-- Bundle an `A∞` algebra. -/
abbrev of (R : Type r) [CommRing R] {A : Type u} [AddCommGroup A] [Module R A]
    (𝒜 : AInfinityAlgebra R A) : AInfinityAlgCat.{u} R :=
  ⟨A, 𝒜⟩

/-- A morphism of bundled `A∞` algebras. -/
@[ext]
structure Hom (X Y : AInfinityAlgCat.{u} R) where
  /-- The underlying `A∞` morphism. Use `Hom.hom` to access it. -/
  hom : AInfinityHom X.str Y.str

instance : Category (AInfinityAlgCat.{u} R) where
  Hom X Y := Hom X Y
  id X := ⟨AInfinityHom.id X.str⟩
  comp f g := ⟨g.hom.comp f.hom⟩
  id_comp f := Hom.ext (AInfinityHom.comp_id f.hom)
  comp_id f := Hom.ext (AInfinityHom.id_comp f.hom)
  assoc f g h := Hom.ext (AInfinityHom.comp_assoc h.hom g.hom f.hom).symm

variable {X Y Z : AInfinityAlgCat.{u} R}

/-- Regard an `A∞` morphism as a categorical morphism. -/
abbrev ofHom {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {𝒜 : AInfinityAlgebra R A} {ℬ : AInfinityAlgebra R B} (f : AInfinityHom 𝒜 ℬ) :
    of R 𝒜 ⟶ of R ℬ :=
  ⟨f⟩

/-- The underlying morphism of the identity is the identity `A∞` morphism. -/
@[simp]
theorem hom_id : (𝟙 X : X ⟶ X).hom = AInfinityHom.id X.str := rfl

/-- The underlying morphism of a composite is the composite of the underlying morphisms. -/
@[simp]
theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Constructing a categorical morphism preserves its underlying `A∞` morphism. -/
@[simp]
theorem hom_ofHom {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {𝒜 : AInfinityAlgebra R A} {ℬ : AInfinityAlgebra R B} (f : AInfinityHom 𝒜 ℬ) :
    (ofHom f).hom = f := rfl

/-- A categorical morphism is recovered from its underlying `A∞` morphism. -/
@[simp]
theorem ofHom_hom (f : X ⟶ Y) : ofHom f.hom = f := rfl

/-- Converting the identity `A∞` morphism gives the identity categorical morphism. -/
@[simp]
theorem ofHom_id {A : Type u} [AddCommGroup A] [Module R A] (𝒜 : AInfinityAlgebra R A) :
    ofHom (AInfinityHom.id 𝒜) = 𝟙 (of R 𝒜) := rfl

/-- Converting a composite `A∞` morphism gives the composite categorical morphism. -/
@[simp]
theorem ofHom_comp {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {𝒜 : AInfinityAlgebra R A} {ℬ : AInfinityAlgebra R B}
    {𝒞 : AInfinityAlgebra R C} (f : AInfinityHom 𝒜 ℬ) (g : AInfinityHom ℬ 𝒞) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

/-- Categorical morphisms are equal if their underlying `A∞` morphisms agree. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

/-! ### Isomorphisms -/

/-- A categorical morphism is an isomorphism exactly when its underlying `A∞` morphism is an
`A∞` isomorphism. -/
theorem isIso_iff_isIso_hom (f : X ⟶ Y) : IsIso f ↔ f.hom.IsIso := by
  rw [AInfinityHom.isIso_def]
  refine ⟨fun _ ↦ ⟨(inv f).hom, congrArg Hom.hom (IsIso.hom_inv_id f),
    congrArg Hom.hom (IsIso.inv_hom_id f)⟩, fun ⟨g, hg₁, hg₂⟩ ↦ ⟨⟨⟨g⟩, ?_, ?_⟩⟩⟩
  · exact hom_ext hg₁
  · exact hom_ext hg₂

/-- An `A∞` morphism is an isomorphism exactly when it is one in `AInfinityAlgCat`. -/
theorem isIso_ofHom_iff {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] {𝒜 : AInfinityAlgebra R A} {ℬ : AInfinityAlgebra R B} (f : AInfinityHom 𝒜 ℬ) :
    IsIso (ofHom f) ↔ f.IsIso :=
  isIso_iff_isIso_hom (ofHom f)

/-- The underlying `A∞` morphism of the categorical inverse is `AInfinityHom.inverse`. -/
@[simp]
theorem hom_inv (f : X ⟶ Y) [IsIso f] :
    (inv f).hom = f.hom.inverse ((isIso_iff_isIso_hom f).1 ‹_›).linearPart_bijective :=
  AInfinityHom.eq_inverse_of_comp_eq_id_left _ (congrArg Hom.hom (IsIso.hom_inv_id f))

/-- The categorical inverse of an `A∞` isomorphism is `AInfinityHom.inverse`. -/
@[simp]
theorem inv_ofHom {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {𝒜 : AInfinityAlgebra R A} {ℬ : AInfinityAlgebra R B} (f : AInfinityHom 𝒜 ℬ)
    [IsIso (ofHom f)] :
    inv (ofHom f) = ofHom (f.inverse ((isIso_ofHom_iff f).1 ‹_›).linearPart_bijective) :=
  hom_ext (hom_inv (ofHom f))

/-! ### The linear-part functor -/

/-- The **linear-part functor** to `R`-modules, sending an `A∞` morphism to its arity-one
component `f₁`. -/
@[expose, simps obj]
noncomputable def linearPart : AInfinityAlgCat.{u} R ⥤ ModuleCat.{u} R where
  obj X := ModuleCat.of R X
  map f := ModuleCat.ofHom f.hom.linearPart
  map_id X := by
    ext
    simp
  map_comp f g := by
    ext
    simp

/-- The linear-part functor sends a morphism to its arity-one component. -/
@[simp]
theorem linearPart_map_hom (f : X ⟶ Y) : (linearPart.map f).hom = f.hom.linearPart := rfl

/-- The linear-part functor reflects isomorphisms: an `A∞` morphism whose linear part is
bijective is an isomorphism (`TauCeti.AInfinityHom.isIso_iff_linearPart_bijective`). -/
instance reflectsIsomorphisms_linearPart : (linearPart (R := R)).ReflectsIsomorphisms where
  reflects f _ := by
    rw [isIso_iff_isIso_hom, AInfinityHom.isIso_iff_linearPart_bijective]
    have h : Function.Bijective (linearPart.map f).hom :=
      (ConcreteCategory.isIso_iff_bijective (linearPart.map f)).1 inferInstance
    rwa [linearPart_map_hom] at h

end AInfinityAlgCat

end TauCeti
