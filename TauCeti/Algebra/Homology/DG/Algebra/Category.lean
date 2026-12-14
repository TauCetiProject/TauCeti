/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.AlgCat.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic

/-!
# The category of differential graded algebras

`TauCeti.DGAlgCat R` bundles unital differential graded algebras over `R`, `ℤ`-graded
internally, with the morphisms `TauCeti.DGAlgHom`.  Every DG algebra in Tau Ceti is stated
unbundled, through `TauCeti.IsDGAlgebra 𝒜 d`; the object constructor `DGAlgCat.of` bundles such a
structure, and `DGAlgCat.ofHom` regards a `DGAlgHom` between two of them as a categorical
morphism.

## Main definitions

* `TauCeti.DGAlgCat`: the category of differential graded algebras, with object constructor
  `TauCeti.DGAlgCat.of`.
* `TauCeti.DGAlgCat.Hom.hom` and `TauCeti.DGAlgCat.ofHom`: conversions between categorical
  morphisms and `TauCeti.DGAlgHom`.
* The forgetful functor `forget₂ (DGAlgCat R) (AlgCat R)` to the underlying algebras.

## Main results

* `TauCeti.DGAlgCat.hom_id`, `TauCeti.DGAlgCat.hom_comp`, `TauCeti.DGAlgCat.hom_ofHom`,
  `TauCeti.DGAlgCat.ofHom_hom`: identities, composition and the conversion laws.
* `TauCeti.DGAlgCat.hom_ext`: equality of morphisms from their underlying DG algebra maps.

## References

* B. Keller, *Deriving DG categories*, Section 1.
* Mathlib's `Mathlib.Algebra.Category.AlgCat.Basic`, for the concrete-category construction.
-/

public section

open CategoryTheory

universe u r

namespace TauCeti

/-- Differential graded algebras over a commutative ring `R`: an `R`-algebra with a `ℤ`-grading
and a differential making it a DG algebra. -/
structure DGAlgCat (R : Type r) [CommRing R] where
  /-- The underlying type. -/
  carrier : Type u
  /-- The ring structure. -/
  [ring : Ring carrier]
  /-- The algebra structure over `R`. -/
  [algebra : Algebra R carrier]
  /-- The internal grading. -/
  grading : ℤ → Submodule R carrier
  /-- The grading is an algebra grading. -/
  [gradedAlgebra : GradedAlgebra grading]
  /-- The differential. -/
  differential : carrier →ₗ[R] carrier
  /-- The grading and differential satisfy the DG algebra laws. -/
  isDGAlgebra : IsDGAlgebra grading differential

attribute [instance] DGAlgCat.ring DGAlgCat.algebra DGAlgCat.gradedAlgebra

namespace DGAlgCat

variable {R : Type r} [CommRing R]

instance : CoeSort (DGAlgCat.{u} R) (Type u) := ⟨carrier⟩

/-- Bundle a differential graded algebra. -/
abbrev of (R : Type r) [CommRing R] {A : Type u} [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
    [GradedAlgebra 𝒜] {d : A →ₗ[R] A} (h : IsDGAlgebra 𝒜 d) : DGAlgCat.{u} R where
  carrier := A
  grading := 𝒜
  differential := d
  isDGAlgebra := h

/-- A morphism of bundled differential graded algebras. -/
@[ext]
structure Hom (X Y : DGAlgCat.{u} R) where
  /-- The underlying DG algebra morphism. Use `Hom.hom` to access it. -/
  hom' : DGAlgHom X.isDGAlgebra Y.isDGAlgebra

instance : Category (DGAlgCat.{u} R) where
  Hom X Y := Hom X Y
  id X := ⟨DGAlgHom.id X.isDGAlgebra⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory (DGAlgCat.{u} R)
    (fun X Y ↦ DGAlgHom X.isDGAlgebra Y.isDGAlgebra) where
  hom := Hom.hom'
  ofHom := Hom.mk
  id_apply {X} _ := DGAlgHom.id_apply X.isDGAlgebra _
  comp_apply f g _ := DGAlgHom.comp_apply g.hom' f.hom' _

variable {X Y Z : DGAlgCat.{u} R}

/-- The DG algebra morphism underlying a categorical morphism. -/
abbrev Hom.hom (f : X ⟶ Y) : DGAlgHom X.isDGAlgebra Y.isDGAlgebra := ConcreteCategory.hom f

/-- Regard a DG algebra morphism as a categorical morphism. -/
abbrev ofHom {A B : Type u} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (f : DGAlgHom hA hB) : of R hA ⟶ of R hB :=
  ConcreteCategory.ofHom (C := DGAlgCat.{u} R) f

/-- The underlying morphism of the identity is the identity DG algebra morphism. -/
@[simp]
theorem hom_id : (𝟙 X : X ⟶ X).hom = DGAlgHom.id X.isDGAlgebra := rfl

/-- The underlying morphism of a composite is the composite of the underlying morphisms. -/
@[simp]
theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Constructing a categorical morphism preserves its underlying DG algebra morphism. -/
@[simp]
theorem hom_ofHom {A B : Type u} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (f : DGAlgHom hA hB) : (ofHom f).hom = f := rfl

/-- A categorical morphism is recovered from its underlying DG algebra morphism. -/
@[simp]
theorem ofHom_hom (f : X ⟶ Y) : ofHom f.hom = f := rfl

/-- Converting the identity DG algebra morphism gives the identity categorical morphism. -/
@[simp]
theorem ofHom_id {A : Type u} [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} (h : IsDGAlgebra 𝒜 d) : ofHom (DGAlgHom.id h) = 𝟙 (of R h) := rfl

/-- Converting a composite DG algebra morphism gives the composite categorical morphism. -/
@[simp]
theorem ofHom_comp {A B C : Type u} [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C]
    [Algebra R C] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {𝒞 : ℤ → Submodule R C}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {dC : C →ₗ[R] C} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {hC : IsDGAlgebra 𝒞 dC}
    (f : DGAlgHom hA hB) (g : DGAlgHom hB hC) : ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

/-- Categorical morphisms are equal if their underlying DG algebra morphisms agree. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := ConcreteCategory.ext h

/-- Forgetting the grading and differential of a DG algebra. -/
instance hasForgetToAlgCat : HasForget₂ (DGAlgCat.{u} R) (AlgCat.{u} R) where
  forget₂.obj X := AlgCat.of R X
  forget₂.map f := AlgCat.ofHom f.hom.toGradedAlgHom.toAlgHom

/-- The underlying algebra of a DG algebra. -/
@[simp]
theorem forget₂_obj (X : DGAlgCat.{u} R) : (forget₂ (DGAlgCat.{u} R) (AlgCat.{u} R)).obj X =
    AlgCat.of R X := rfl

/-- The underlying algebra map of a DG algebra morphism. -/
@[simp]
theorem forget₂_map (f : X ⟶ Y) : (forget₂ (DGAlgCat.{u} R) (AlgCat.{u} R)).map f =
    AlgCat.ofHom f.hom.toGradedAlgHom.toAlgHom := rfl

end DGAlgCat

end TauCeti
