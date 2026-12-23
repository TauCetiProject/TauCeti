/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Algebra.SheafAlgebra.Spec
public import TauCeti.CategoryTheory.Monoidal.Internal.Opposite
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Tensor products and opposites of sheaves of algebras

Quasi-coherent sheaves of algebras on a scheme `X` form a braided monoidal category under `⊗`, and
each has an opposite. Both operations commute with pullback, and on `Spec R` they are the tensor
product and the opposite of `R`-algebras.

## Main declarations

* `TauCeti.AlgebraicGeometry.SheafAlgebra.monoidalCategory`: the tensor product `A ⊗ B`.
* `TauCeti.AlgebraicGeometry.SheafAlgebra.opposite`: the opposite sheaf of algebras.
* `TauCeti.AlgebraicGeometry.SheafAlgebra.pullbackTensorIso`,
  `TauCeti.AlgebraicGeometry.SheafAlgebra.pullbackOppositeIso`: compatibility with pullback.
* `TauCeti.AlgebraicGeometry.SheafAlgebra.ofAlgebraSelfIso`,
  `TauCeti.AlgebraicGeometry.SheafAlgebra.ofAlgebraTensorIso`,
  `TauCeti.AlgebraicGeometry.SheafAlgebra.ofAlgebraOppositeIso`: the affine case.

## References

* The Stacks Project, Section 59.62 (Tag 0A2J), for sheaves of algebras on a scheme.
-/

public section

open CategoryTheory MonoidalCategory
open ModuleCat.MonModuleEquivalenceAlgebra (inverse)
open scoped MonObj TensorProduct

namespace TauCeti.AlgebraicGeometry.SheafAlgebra

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}}

section Tensor

/-- Monoid objects with quasi-coherent carrier contain the unit and are closed under tensor
products. -/
instance isMonoidal_isQuasicoherent_X :
    (show ObjectProperty (Mon X.Modules) from fun A ↦ A.X.IsQuasicoherent).IsMonoidal where
  prop_unit := inferInstanceAs (𝟙_ X.Modules).IsQuasicoherent
  prop_tensor A B (_ : A.X.IsQuasicoherent) (_ : B.X.IsQuasicoherent) :=
    inferInstanceAs (A.X ⊗ B.X).IsQuasicoherent

/-- The tensor product of quasi-coherent sheaves of algebras. The underlying monoid object is the
tensor product of monoid objects. -/
instance monoidalCategory : MonoidalCategory (SheafAlgebra X) :=
  ObjectProperty.fullMonoidalSubcategory _

/-- The braiding of quasi-coherent sheaves of algebras is that of the underlying modules. -/
instance braidedCategory : BraidedCategory (SheafAlgebra X) :=
  ObjectProperty.fullBraidedSubcategory _

/-- The monoid object underlying a tensor product of sheaves of algebras. -/
@[simp]
theorem tensorObj_obj (A B : SheafAlgebra X) : (A ⊗ B).obj = A.obj ⊗ B.obj :=
  (rfl)

/-- The monoid object underlying the tensor unit of sheaves of algebras. -/
@[simp]
theorem tensorUnit_obj : (𝟙_ (SheafAlgebra X)).obj = 𝟙_ (Mon X.Modules) :=
  (rfl)

/-- The scalar algebra `𝒪_X` is the tensor unit of sheaves of algebras. -/
def unitIsoTensorUnit : unit X ≅ 𝟙_ (SheafAlgebra X) :=
  eqToIso (ObjectProperty.FullSubcategory.ext (unit_obj X))

/-- Pullback of sheaves of algebras preserves the scalar algebra. -/
def pullbackTensorUnitIso (f : Y ⟶ X) :
    (pullback f).obj (𝟙_ (SheafAlgebra X)) ≅ 𝟙_ (SheafAlgebra Y) :=
  ObjectProperty.isoMk _ <|
    (pullbackCompιIso f).app (𝟙_ (SheafAlgebra X)) ≪≫
      (Functor.Monoidal.εIso (Scheme.Modules.pullback f).mapMon).symm

/-- Pullback of sheaves of algebras commutes with tensor products. -/
def pullbackTensorIso (f : Y ⟶ X) (A B : SheafAlgebra X) :
    (pullback f).obj (A ⊗ B) ≅ (pullback f).obj A ⊗ (pullback f).obj B :=
  ObjectProperty.isoMk _ <|
    (pullbackCompιIso f).app (A ⊗ B) ≪≫
      (Functor.Monoidal.μIso (Scheme.Modules.pullback f).mapMon A.obj B.obj).symm ≪≫
      ((pullbackCompιIso f).app A ⊗ᵢ (pullbackCompιIso f).app B).symm

end Tensor

section Opposite

/-- The opposite of a quasi-coherent sheaf of algebras: the same module and unit, with the
multiplication precomposed with the symmetry of `⊗`. -/
def opposite (A : SheafAlgebra X) : SheafAlgebra X :=
  ⟨A.obj.opposite, A.property⟩

/-- The monoid object underlying the opposite of a sheaf of algebras. -/
@[simp]
theorem opposite_obj (A : SheafAlgebra X) : A.opposite.obj = A.obj.opposite :=
  (rfl)

/-- Isomorphic sheaves of algebras have isomorphic opposites. -/
def oppositeIso {A B : SheafAlgebra X} (e : A ≅ B) : A.opposite ≅ B.opposite :=
  ObjectProperty.isoMk _ (Mon.oppositeFunctor.mapIso ((ObjectProperty.ι _).mapIso e))

/-- Pullback of sheaves of algebras commutes with opposites. -/
def pullbackOppositeIso (f : Y ⟶ X) (A : SheafAlgebra X) :
    (pullback f).obj A.opposite ≅ ((pullback f).obj A).opposite :=
  ObjectProperty.isoMk _ <|
    (pullbackCompιIso f).app A.opposite ≪≫
      Mon.mapMonOppositeIso (Scheme.Modules.pullback f) A.obj ≪≫
      (Mon.oppositeFunctor.mapIso ((pullbackCompιIso f).app A)).symm

end Opposite

section Affine

/-- Tensor products of sheaves of algebras on `Spec R`, for a bundled ring `R`. If the monoid
object of the `R`-algebra `C` is identified with the tensor product of those of `A` and `B`, then
`A~ ⊗ B~` is `C~`. -/
def tildeFunctorTensorIso {R : CommRingCat.{u}} (A B C : AlgCat.{u} R)
    (e : inverse.obj A ⊗ inverse.obj B ≅ inverse.obj C) :
    (tildeFunctor R).obj A ⊗ (tildeFunctor R).obj B ≅ (tildeFunctor R).obj C :=
  ObjectProperty.isoMk _ <|
    ((tildeFunctorCompιIso R).app A ⊗ᵢ (tildeFunctorCompιIso R).app B) ≪≫
      Functor.Monoidal.μIso (tilde.functor R).mapMon (inverse.obj A) (inverse.obj B) ≪≫
      (tilde.functor R).mapMon.mapIso e ≪≫ ((tildeFunctorCompιIso R).app C).symm

/-- The scalar algebra on `Spec R`, for a bundled ring `R`. If the monoid object of the `R`-algebra
`A` is identified with the tensor unit, then `A~` is the scalar algebra. -/
def tildeFunctorTensorUnitIso {R : CommRingCat.{u}} (A : AlgCat.{u} R)
    (e : inverse.obj A ≅ 𝟙_ (Mon (ModuleCat.{u} R))) :
    (tildeFunctor R).obj A ≅ 𝟙_ (SheafAlgebra (Spec R)) :=
  ObjectProperty.isoMk _ <|
    (tildeFunctorCompιIso R).app A ≪≫ (tilde.functor R).mapMon.mapIso e ≪≫
      (Functor.Monoidal.εIso (tilde.functor R).mapMon).symm

/-- Opposites of sheaves of algebras on `Spec R`, for a bundled ring `R`. If the monoid object of
the `R`-algebra `B` is identified with the opposite of that of `A`, then the opposite of `A~` is
`B~`. -/
def tildeFunctorOppositeIso {R : CommRingCat.{u}} (A B : AlgCat.{u} R)
    (e : (inverse.obj A).opposite ≅ inverse.obj B) :
    ((tildeFunctor R).obj A).opposite ≅ (tildeFunctor R).obj B :=
  ObjectProperty.isoMk _ <|
    Mon.oppositeFunctor.mapIso ((tildeFunctorCompιIso R).app A) ≪≫
      (Mon.mapMonOppositeIso (tilde.functor R) (inverse.obj A)).symm ≪≫
      (tilde.functor R).mapMon.mapIso e ≪≫ ((tildeFunctorCompιIso R).app B).symm

variable (R : Type u) [CommRing R] (A B : Type u) [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- On `Spec R` the sheaf of algebras of `R` itself is the scalar algebra. -/
def ofAlgebraSelfIso : ofAlgebra R R ≅ 𝟙_ (SheafAlgebra (Spec (.of R))) :=
  ofAlgebraIsoTildeFunctorObj R R ≪≫
    tildeFunctorTensorUnitIso (R := .of R) (.of R R) (AlgCat.selfIso R)

/-- On `Spec R` the tensor product of the sheaves of algebras of `A` and `B` is the sheaf of
algebras of `A ⊗[R] B`. -/
def ofAlgebraTensorIso : ofAlgebra R A ⊗ ofAlgebra R B ≅ ofAlgebra R (A ⊗[R] B) :=
  (ofAlgebraIsoTildeFunctorObj R A ⊗ᵢ ofAlgebraIsoTildeFunctorObj R B) ≪≫
    tildeFunctorTensorIso (R := .of R) (.of R A) (.of R B) (.of R (A ⊗[R] B))
      (AlgCat.tensorObjIso R A B) ≪≫ (ofAlgebraIsoTildeFunctorObj R _).symm

/-- On `Spec R` the opposite of the sheaf of algebras of `A` is the sheaf of algebras of `Aᵐᵒᵖ`. -/
def ofAlgebraOppositeIso : (ofAlgebra R A).opposite ≅ ofAlgebra R Aᵐᵒᵖ :=
  oppositeIso (ofAlgebraIsoTildeFunctorObj R A) ≪≫
    tildeFunctorOppositeIso (R := .of R) (.of R A) (.of R Aᵐᵒᵖ) (AlgCat.oppositeIso R A) ≪≫
      (ofAlgebraIsoTildeFunctorObj R _).symm

end Affine

end

end TauCeti.AlgebraicGeometry.SheafAlgebra
