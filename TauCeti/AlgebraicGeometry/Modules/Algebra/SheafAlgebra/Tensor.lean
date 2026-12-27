/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Algebra.SheafAlgebra.Spec
public import TauCeti.CategoryTheory.Monoidal.Mon.Opposite
public import Mathlib.CategoryTheory.Monoidal.Subcategory
import TauCeti.CategoryTheory.Monoidal.EqToHom
import TauCeti.CategoryTheory.Monoidal.Mon.MapMon

/-!
# Tensor products and opposites of sheaves of algebras

Quasi-coherent sheaves of algebras on a scheme `X` form a symmetric monoidal category under `⊗`, and
each has an opposite. Both operations commute with pullback, and on `Spec R` they are the tensor
product and the opposite of `R`-algebras.

## Main declarations

* `TauCeti.AlgebraicGeometry.SheafAlgebra.monoidalCategory`: the tensor product `A ⊗ B`, whose unit
  `𝟙_ (SheafAlgebra X)` is the scalar algebra `𝒪_X`, with symmetry
  `TauCeti.AlgebraicGeometry.SheafAlgebra.symmetricCategory`.
* `TauCeti.AlgebraicGeometry.SheafAlgebra.opposite`: the opposite sheaf of algebras, functorial by
  `TauCeti.AlgebraicGeometry.SheafAlgebra.oppositeMap`, with
  `TauCeti.AlgebraicGeometry.SheafAlgebra.oppositeOppositeIso` and
  `TauCeti.AlgebraicGeometry.SheafAlgebra.oppositeTensorIso`.
* `TauCeti.AlgebraicGeometry.SheafAlgebra.pullbackTensorIso`,
  `TauCeti.AlgebraicGeometry.SheafAlgebra.pullbackOppositeIso`: compatibility with pullback.
* `TauCeti.AlgebraicGeometry.SheafAlgebra.ofAlgebraSelfIso`,
  `TauCeti.AlgebraicGeometry.SheafAlgebra.ofAlgebraTensorIso`,
  `TauCeti.AlgebraicGeometry.SheafAlgebra.ofAlgebraOppositeIso`: the affine case. The last two are
  natural in the algebras (`ofAlgebraTensorIso_hom_naturality`,
  `ofAlgebraOppositeIso_hom_naturality`).

## References

* The Stacks Project, Section 59.62 (Tag 0A2J), for sheaves of algebras on a scheme.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory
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

/-- The tensor product of quasi-coherent sheaves of algebras is symmetric, with the braiding of the
underlying modules. -/
instance symmetricCategory : SymmetricCategory (SheafAlgebra X) :=
  ObjectProperty.fullSymmetricSubcategory _

/-- The monoid object underlying a tensor product of sheaves of algebras. -/
@[simp]
theorem tensorObj_obj (A B : SheafAlgebra X) : (A ⊗ B).obj = A.obj ⊗ B.obj :=
  (rfl)

/-- The monoid object underlying the tensor unit of sheaves of algebras. -/
@[simp]
theorem tensorUnit_obj : (𝟙_ (SheafAlgebra X)).obj = 𝟙_ (Mon X.Modules) :=
  (rfl)

/-- The underlying module of the scalar algebra is the structure sheaf. -/
theorem tensorUnit_obj_X : (𝟙_ (SheafAlgebra X)).obj.X = 𝟙_ X.Modules :=
  (rfl)

/-- The unit of the scalar algebra `𝒪_X` is the identity, transported along `tensorUnit_obj_X`. -/
theorem tensorUnit_obj_one :
    η[(𝟙_ (SheafAlgebra X)).obj.X] = eqToHom (tensorUnit_obj_X (X := X)).symm :=
  (rfl)

/-- The multiplication of the scalar algebra `𝒪_X` is the left unitor, transported along
`tensorUnit_obj_X`. -/
theorem tensorUnit_obj_mul : μ[(𝟙_ (SheafAlgebra X)).obj.X] =
    (eqToHom tensorUnit_obj_X ⊗ₘ eqToHom tensorUnit_obj_X) ≫ (λ_ (𝟙_ X.Modules)).hom ≫
      eqToHom (tensorUnit_obj_X (X := X)).symm := by
  simp

/-- The morphism of monoid objects underlying a tensor product of morphisms. -/
@[simp]
theorem tensorHom_hom {A A' B B' : SheafAlgebra X} (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom :=
  (rfl)

/-- The braiding of sheaves of algebras is that of the underlying monoid objects. -/
@[simp]
theorem braiding_hom_hom (A B : SheafAlgebra X) : (β_ A B).hom.hom = (β_ A.obj B.obj).hom :=
  (rfl)

@[simp]
theorem braiding_inv_hom (A B : SheafAlgebra X) : (β_ A B).inv.hom = (β_ A.obj B.obj).inv :=
  (rfl)

/-- Pullback of sheaves of algebras preserves the scalar algebra. -/
def pullbackTensorUnitIso (f : Y ⟶ X) :
    (pullback f).obj (𝟙_ (SheafAlgebra X)) ≅ 𝟙_ (SheafAlgebra Y) :=
  ObjectProperty.isoMk _ <|
    (pullbackCompιIso f).app (𝟙_ (SheafAlgebra X)) ≪≫
      (Functor.Monoidal.εIso (Scheme.Modules.pullback f).mapMon).symm

/-- On underlying modules `pullbackTensorUnitIso` is the identification of the pullback of the
structure sheaf with the structure sheaf. -/
@[simp]
theorem pullbackTensorUnitIso_hom_hom_hom (f : Y ⟶ X) :
    (pullbackTensorUnitIso f).hom.hom.hom =
      eqToHom (pullback_obj_X f (𝟙_ (SheafAlgebra X))) ≫
        (Scheme.Modules.pullbackObjUnitIso f).hom := by
  simp only [pullbackTensorUnitIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Mon.comp_hom', Functor.Monoidal.εIso_inv,
    pullbackCompιIso_hom_app_hom, Functor.mapMon_η_hom, Scheme.Modules.pullback_η]
  -- The two sides differ only in how the intermediate modules of the composite are written.
  rfl

/-- Pullback of sheaves of algebras commutes with tensor products. -/
def pullbackTensorIso (f : Y ⟶ X) (A B : SheafAlgebra X) :
    (pullback f).obj (A ⊗ B) ≅ (pullback f).obj A ⊗ (pullback f).obj B :=
  ObjectProperty.isoMk _ <|
    (pullbackCompιIso f).app (A ⊗ B) ≪≫
      (Functor.Monoidal.μIso (Scheme.Modules.pullback f).mapMon A.obj B.obj).symm ≪≫
      ((pullbackCompιIso f).app A ⊗ᵢ (pullbackCompιIso f).app B).symm

/-- On underlying modules `pullbackTensorIso` is the tensor comparison of module pullback. -/
@[simp]
theorem pullbackTensorIso_hom_hom_hom (f : Y ⟶ X) (A B : SheafAlgebra X) :
    (pullbackTensorIso f A B).hom.hom.hom =
      eqToHom (pullback_obj_X f (A ⊗ B)) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) A.obj.X B.obj.X ≫
          (eqToHom (pullback_obj_X f A).symm ⊗ₘ eqToHom (pullback_obj_X f B).symm) := by
  simp only [pullbackTensorIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, tensorIso_inv, Mon.comp_hom',
    Functor.Monoidal.μIso_inv, Mon.monMonoidalStruct_tensorHom_hom, pullbackCompιIso_hom_app_hom,
    pullbackCompιIso_inv_app_hom, Functor.mapMon_δ_hom]
  -- The two sides differ only in how the intermediate modules of the composite are written.
  rfl

/-- `pullbackTensorIso` is natural in both algebras. -/
@[reassoc]
theorem pullbackTensorIso_hom_naturality (f : Y ⟶ X) {A A' B B' : SheafAlgebra X} (g : A ⟶ A')
    (h : B ⟶ B') :
    (pullback f).map (g ⊗ₘ h) ≫ (pullbackTensorIso f A' B').hom =
      (pullbackTensorIso f A B).hom ≫ ((pullback f).map g ⊗ₘ (pullback f).map h) := by
  refine hom_ext_of_hom ?_
  have hδ := Functor.OplaxMonoidal.δ_natural (Scheme.Modules.pullback f) g.hom.hom h.hom.hom
  simp [← tensorHom_comp_tensorHom, reassoc_of% hδ]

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

/-- The underlying module of the opposite is that of the algebra. -/
theorem opposite_obj_X (A : SheafAlgebra X) : A.opposite.obj.X = A.obj.X :=
  (rfl)

/-- The unit of the opposite is that of the algebra, transported along `opposite_obj_X`. -/
@[simp]
theorem opposite_obj_one (A : SheafAlgebra X) :
    η[A.opposite.obj.X] = η[A.obj.X] ≫ eqToHom (opposite_obj_X A).symm :=
  -- The transport is an identity here, where `opposite` unfolds.
  (Category.comp_id (obj := X.Modules) _).symm

/-- The multiplication of the opposite is that of the algebra after the symmetry of `⊗`,
transported along `opposite_obj_X`. -/
@[simp]
theorem opposite_obj_mul (A : SheafAlgebra X) :
    μ[A.opposite.obj.X] = (eqToHom (opposite_obj_X A) ⊗ₘ eqToHom (opposite_obj_X A)) ≫
      (β_ A.obj.X A.obj.X).hom ≫ μ[A.obj.X] ≫ eqToHom (opposite_obj_X A).symm :=
  -- The transports are identities here, where `opposite` unfolds.
  (by simp : (𝟙 A.obj.X ⊗ₘ 𝟙 A.obj.X) ≫ (β_ A.obj.X A.obj.X).hom ≫ μ[A.obj.X] ≫ 𝟙 A.obj.X =
    (β_ A.obj.X A.obj.X).hom ≫ μ[A.obj.X]).symm

/-- A morphism of sheaves of algebras is also a morphism between the opposites. -/
def oppositeMap {A B : SheafAlgebra X} (g : A ⟶ B) : A.opposite ⟶ B.opposite :=
  ObjectProperty.homMk (Mon.oppositeFunctor.map g.hom)

/-- `oppositeMap g` has the same underlying morphism of modules as `g`, transported along
`opposite_obj_X`. -/
@[simp]
theorem oppositeMap_hom_hom {A B : SheafAlgebra X} (g : A ⟶ B) :
    (oppositeMap g).hom.hom =
      eqToHom (opposite_obj_X A) ≫ g.hom.hom ≫ eqToHom (opposite_obj_X B).symm :=
  -- The transports are identities here, where `opposite` unfolds.
  ((Category.id_comp (obj := X.Modules) _).trans (Category.comp_id (obj := X.Modules) _)).symm

@[simp]
theorem oppositeMap_id (A : SheafAlgebra X) : oppositeMap (𝟙 A) = 𝟙 A.opposite :=
  hom_ext_of_hom (by simp)

@[simp, reassoc]
theorem oppositeMap_comp {A B C : SheafAlgebra X} (g : A ⟶ B) (h : B ⟶ C) :
    oppositeMap (g ≫ h) = oppositeMap g ≫ oppositeMap h :=
  hom_ext_of_hom (by simp)

/-- Isomorphic sheaves of algebras have isomorphic opposites. -/
def oppositeIso {A B : SheafAlgebra X} (e : A ≅ B) : A.opposite ≅ B.opposite where
  hom := oppositeMap e.hom
  inv := oppositeMap e.inv
  hom_inv_id := by rw [← oppositeMap_comp, e.hom_inv_id, oppositeMap_id]
  inv_hom_id := by rw [← oppositeMap_comp, e.inv_hom_id, oppositeMap_id]

@[simp]
theorem oppositeIso_hom {A B : SheafAlgebra X} (e : A ≅ B) :
    (oppositeIso e).hom = oppositeMap e.hom :=
  (rfl)

@[simp]
theorem oppositeIso_inv {A B : SheafAlgebra X} (e : A ≅ B) :
    (oppositeIso e).inv = oppositeMap e.inv :=
  (rfl)

/-- The opposite of the opposite of a sheaf of algebras is the original one. -/
def oppositeOppositeIso (A : SheafAlgebra X) : A.opposite.opposite ≅ A :=
  ObjectProperty.isoMk _ (Mon.oppositeOppositeIso A.obj)

/-- On underlying modules `oppositeOppositeIso` is the identity, transported along
`opposite_obj_X`. -/
@[simp]
theorem oppositeOppositeIso_hom_hom_hom (A : SheafAlgebra X) :
    (oppositeOppositeIso A).hom.hom.hom =
      eqToHom ((opposite_obj_X A.opposite).trans (opposite_obj_X A)) :=
  -- The transport is an identity here, where `opposite` unfolds.
  (Mon.oppositeOppositeIso_hom_hom A.obj).trans (eqToHom_refl _ _).symm

/-- The opposite of a tensor product of sheaves of algebras is the tensor product of the
opposites. -/
def oppositeTensorIso (A B : SheafAlgebra X) : (A ⊗ B).opposite ≅ A.opposite ⊗ B.opposite :=
  ObjectProperty.isoMk _ (Mon.oppositeTensorIso A.obj B.obj)

/-- On underlying modules `oppositeTensorIso` is the identity, transported along
`opposite_obj_X`. -/
@[simp]
theorem oppositeTensorIso_hom_hom_hom (A B : SheafAlgebra X) :
    (oppositeTensorIso A B).hom.hom.hom =
      eqToHom ((opposite_obj_X (A ⊗ B)).trans
        (congrArg₂ (· ⊗ ·) (opposite_obj_X A) (opposite_obj_X B)).symm) :=
  -- The transport is an identity here, where `opposite` unfolds.
  (Mon.oppositeTensorIso_hom_hom A.obj B.obj).trans (eqToHom_refl _ _).symm

/-- Pullback of sheaves of algebras commutes with opposites. -/
def pullbackOppositeIso (f : Y ⟶ X) (A : SheafAlgebra X) :
    (pullback f).obj A.opposite ≅ ((pullback f).obj A).opposite :=
  ObjectProperty.isoMk _ <|
    (pullbackCompιIso f).app A.opposite ≪≫
      Functor.mapMonOppositeIso (Scheme.Modules.pullback f) A.obj ≪≫
      (Mon.oppositeFunctor.mapIso ((pullbackCompιIso f).app A)).symm

-- The carrier of an opposite is recognized as that of the algebra, to compute composites.
attribute [local implicit_reducible] opposite Mon.oppositeFunctor in
/-- On underlying modules `pullbackOppositeIso` is the identity, transported along `pullback_obj_X`
and `opposite_obj_X`. -/
@[simp]
theorem pullbackOppositeIso_hom_hom_hom (f : Y ⟶ X) (A : SheafAlgebra X) :
    (pullbackOppositeIso f A).hom.hom.hom =
      eqToHom ((pullback_obj_X f A.opposite).trans ((congrArg _ (opposite_obj_X A)).trans
        ((opposite_obj_X _).trans (pullback_obj_X f A)).symm)) := by
  simp only [pullbackOppositeIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Mon.comp_hom', Functor.mapIso_inv,
    Mon.oppositeFunctor_map_hom, Functor.mapMonOppositeIso_hom_hom, pullbackCompιIso_hom_app_hom,
    pullbackCompιIso_inv_app_hom]
  -- The component of `Functor.mapMonOppositeIso` remains. It is the identity of `F.obj A.obj.X`,
  -- for `F` the pullback of modules, while the composite is formed at the carriers of
  -- `F.mapMon.obj A.opposite.obj` and `(F.mapMon.obj A.obj).opposite`. These agree by definition
  -- but not syntactically, so `simp` and `rw` cannot apply `Category.id_comp` and `eqToHom_trans`.
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)

/-- `pullbackOppositeIso` is natural in the algebra. -/
@[reassoc]
theorem pullbackOppositeIso_hom_naturality (f : Y ⟶ X) {A B : SheafAlgebra X} (g : A ⟶ B) :
    (pullback f).map (oppositeMap g) ≫ (pullbackOppositeIso f B).hom =
      (pullbackOppositeIso f A).hom ≫ oppositeMap ((pullback f).map g) :=
  hom_ext_of_hom <| by
    simp only [ObjectProperty.FullSubcategory.comp_hom, Mon.comp_hom', pullback_map_hom_hom,
      oppositeMap_hom_hom, pullbackOppositeIso_hom_hom_hom, Functor.map_comp, eqToHom_map,
      Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end Opposite

section Affine

/-- Tensor products of sheaves of algebras on `Spec R`, for a bundled ring `R`. If the monoid
object of the `R`-algebra `C` is identified with the tensor product of those of `A` and `B`, then
`A~ ⊗ B~` is `C~`. -/
private def tildeFunctorTensorIso {R : CommRingCat.{u}} (A B C : AlgCat.{u} R)
    (e : inverse.obj A ⊗ inverse.obj B ≅ inverse.obj C) :
    (tildeFunctor R).obj A ⊗ (tildeFunctor R).obj B ≅ (tildeFunctor R).obj C :=
  ObjectProperty.isoMk _ <|
    ((tildeFunctorCompιIso R).app A ⊗ᵢ (tildeFunctorCompιIso R).app B) ≪≫
      Functor.Monoidal.μIso (tilde.functor R).mapMon (inverse.obj A) (inverse.obj B) ≪≫
      (tilde.functor R).mapMon.mapIso e ≪≫ ((tildeFunctorCompιIso R).app C).symm

/-- The scalar algebra on `Spec R`, for a bundled ring `R`. If the monoid object of the `R`-algebra
`A` is identified with the tensor unit, then `A~` is the scalar algebra. -/
private def tildeFunctorTensorUnitIso {R : CommRingCat.{u}} (A : AlgCat.{u} R)
    (e : inverse.obj A ≅ 𝟙_ (Mon (ModuleCat.{u} R))) :
    (tildeFunctor R).obj A ≅ 𝟙_ (SheafAlgebra (Spec R)) :=
  ObjectProperty.isoMk _ <|
    (tildeFunctorCompιIso R).app A ≪≫ (tilde.functor R).mapMon.mapIso e ≪≫
      (Functor.Monoidal.εIso (tilde.functor R).mapMon).symm

/-- Opposites of sheaves of algebras on `Spec R`, for a bundled ring `R`. If the monoid object of
the `R`-algebra `B` is identified with the opposite of that of `A`, then the opposite of `A~` is
`B~`. -/
private def tildeFunctorOppositeIso {R : CommRingCat.{u}} (A B : AlgCat.{u} R)
    (e : (inverse.obj A).opposite ≅ inverse.obj B) :
    ((tildeFunctor R).obj A).opposite ≅ (tildeFunctor R).obj B :=
  ObjectProperty.isoMk _ <|
    Mon.oppositeFunctor.mapIso ((tildeFunctorCompιIso R).app A) ≪≫
      (Functor.mapMonOppositeIso (tilde.functor R) (inverse.obj A)).symm ≪≫
      (tilde.functor R).mapMon.mapIso e ≪≫ ((tildeFunctorCompιIso R).app B).symm

/-- The underlying morphism of modules of `tildeFunctorTensorIso`. -/
private theorem tildeFunctorTensorIso_hom_hom_hom {R : CommRingCat.{u}} (A B C : AlgCat.{u} R)
    (e : inverse.obj A ⊗ inverse.obj B ≅ inverse.obj C) :
    (tildeFunctorTensorIso A B C e).hom.hom.hom =
      (eqToHom (tildeFunctor_obj_obj_X R A) ⊗ₘ eqToHom (tildeFunctor_obj_obj_X R B)) ≫
        Functor.LaxMonoidal.μ (tilde.functor R) (ModuleCat.of R A) (ModuleCat.of R B) ≫
          (tilde.functor R).map e.hom.hom ≫ eqToHom (tildeFunctor_obj_obj_X R C).symm := by
  simp only [tildeFunctorTensorIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, tensorIso_hom, Mon.comp_hom',
    Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Functor.mapMon_map_hom,
    Mon.monMonoidalStruct_tensorHom_hom, tildeFunctorCompιIso_hom_app_hom,
    tildeFunctorCompιIso_inv_app_hom, Functor.mapMon_μ_hom]
  -- The two sides differ only in how the intermediate modules of the composite are written.
  rfl

/-- The underlying morphism of modules of `tildeFunctorTensorUnitIso`. -/
private theorem tildeFunctorTensorUnitIso_hom_hom_hom {R : CommRingCat.{u}} (A : AlgCat.{u} R)
    (e : inverse.obj A ≅ 𝟙_ (Mon (ModuleCat.{u} R))) :
    (tildeFunctorTensorUnitIso A e).hom.hom.hom =
      eqToHom (tildeFunctor_obj_obj_X R A) ≫ (tilde.functor R).map e.hom.hom ≫
        (tildeSelf (R := R)).hom := by
  simp only [tildeFunctorTensorUnitIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Mon.comp_hom', Functor.mapIso_hom,
    Functor.mapMon_map_hom, Functor.Monoidal.εIso_inv, tildeFunctorCompιIso_hom_app_hom,
    Functor.mapMon_η_hom, tilde_η]
  -- The two sides differ only in how the intermediate modules of the composite are written.
  rfl

-- The carrier of an opposite is recognized as that of the algebra, to compute composites.
attribute [local implicit_reducible] opposite Mon.oppositeFunctor in
/-- The underlying morphism of modules of `tildeFunctorOppositeIso`. -/
private theorem tildeFunctorOppositeIso_hom_hom_hom {R : CommRingCat.{u}} (A B : AlgCat.{u} R)
    (e : (inverse.obj A).opposite ≅ inverse.obj B) :
    (tildeFunctorOppositeIso A B e).hom.hom.hom =
      eqToHom ((opposite_obj_X _).trans (tildeFunctor_obj_obj_X R A)) ≫
        (tilde.functor R).map e.hom.hom ≫ eqToHom (tildeFunctor_obj_obj_X R B).symm := by
  simp only [tildeFunctorOppositeIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Mon.comp_hom', Functor.mapIso_hom,
    Functor.mapMon_map_hom, Mon.oppositeFunctor_map_hom, Functor.mapMonOppositeIso_inv_hom,
    tildeFunctorCompιIso_hom_app_hom, tildeFunctorCompιIso_inv_app_hom]
  -- The component of `Functor.mapMonOppositeIso` remains. It is the identity of `F.obj M.X`, for
  -- `F = tilde.functor R` and `M = inverse.obj A`, while the composite is formed at the carriers of
  -- `(F.mapMon.obj M).opposite` and `F.mapMon.obj M.opposite`. These agree by definition but not
  -- syntactically, so `simp` and `rw` cannot apply `Category.id_comp`.
  exact congrArg (_ ≫ ·) (Category.id_comp _)

variable (R : Type u) [CommRing R] (A B : Type u) [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- On `Spec R` the sheaf of algebras of `R` itself is the scalar algebra. -/
def ofAlgebraSelfIso : ofAlgebra R R ≅ 𝟙_ (SheafAlgebra (Spec (.of R))) :=
  ofAlgebraIsoTildeFunctorObj R R ≪≫
    tildeFunctorTensorUnitIso (R := .of R) (.of R R) (AlgCat.monTensorUnitIso R)

/-- On underlying modules `ofAlgebraSelfIso` is the identification of `R~` with the structure
sheaf. -/
@[simp]
theorem ofAlgebraSelfIso_hom_hom_hom :
    (ofAlgebraSelfIso R).hom.hom.hom = eqToHom (ofAlgebra_obj_X R R) ≫
      (tildeSelf (R := .of R)).hom := by
  simp only [ofAlgebraSelfIso, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    Mon.comp_hom', ofAlgebraIsoTildeFunctorObj_hom_hom_hom, tildeFunctorTensorUnitIso_hom_hom_hom,
    AlgCat.monTensorUnitIso_hom_hom, eqToHom_trans_assoc]
  -- The image of the identity of `R` remains, between two forms of its source.
  exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.id_comp _))

/-- On `Spec R` the tensor product of the sheaves of algebras of `A` and `B` is the sheaf of
algebras of `A ⊗[R] B`. -/
def ofAlgebraTensorIso : ofAlgebra R A ⊗ ofAlgebra R B ≅ ofAlgebra R (A ⊗[R] B) :=
  (ofAlgebraIsoTildeFunctorObj R A ⊗ᵢ ofAlgebraIsoTildeFunctorObj R B) ≪≫
    tildeFunctorTensorIso (R := .of R) (.of R A) (.of R B) (.of R (A ⊗[R] B))
      (AlgCat.monTensorObjIso R A B) ≪≫ (ofAlgebraIsoTildeFunctorObj R _).symm

/-- On underlying modules `ofAlgebraTensorIso` is the tensor comparison `A~ ⊗ B~ ⟶ (A ⊗ B)~` of the
monoidal functor `M ↦ M~`. -/
@[simp]
theorem ofAlgebraTensorIso_hom_hom_hom :
    letI : (tilde.functor (.of R)).Braided := tildeBraided
    (ofAlgebraTensorIso R A B).hom.hom.hom =
      (eqToHom (ofAlgebra_obj_X R A) ⊗ₘ eqToHom (ofAlgebra_obj_X R B)) ≫
        Functor.LaxMonoidal.μ (tilde.functor (.of R)) (ModuleCat.of R A) (ModuleCat.of R B) ≫
          eqToHom (ofAlgebra_obj_X R (A ⊗[R] B)).symm := by
  simp only [ofAlgebraTensorIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, tensorHom_hom,
    Mon.monMonoidalStruct_tensorHom_hom, ObjectProperty.FullSubcategory.comp_hom, Mon.comp_hom',
    ofAlgebraIsoTildeFunctorObj_hom_hom_hom, ofAlgebraIsoTildeFunctorObj_inv_hom_hom,
    tildeFunctorTensorIso_hom_hom_hom, AlgCat.monTensorObjIso_hom_hom,
    tensorHom_comp_tensorHom_assoc, Category.assoc, eqToHom_trans]
  -- The image of the identity of `A ⊗[R] B` remains, between two forms of its source.
  exact congrArg (_ ≫ _ ≫ ·) ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
    ((Category.id_comp _).trans (eqToHom_trans _ _)))

variable {R A B} {A' B' : Type u} [Ring A'] [Algebra R A'] [Ring B'] [Algebra R B']

/-- `ofAlgebraTensorIso` is natural in both algebras. -/
@[reassoc]
theorem ofAlgebraTensorIso_hom_naturality (f : A →ₐ[R] A') (g : B →ₐ[R] B') :
    (ofAlgebraHom f ⊗ₘ ofAlgebraHom g) ≫ (ofAlgebraTensorIso R A' B').hom =
      (ofAlgebraTensorIso R A B).hom ≫ ofAlgebraHom (Algebra.TensorProduct.map f g) := by
  let : (tilde.functor (.of R)).Braided := tildeBraided
  have h := Functor.LaxMonoidal.μ_natural (tilde.functor (.of R))
    (ModuleCat.ofHom f.toLinearMap) (ModuleCat.ofHom g.toLinearMap)
  refine hom_ext_of_hom ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, Mon.comp_hom', tensorHom_hom,
    Mon.monMonoidalStruct_tensorHom_hom, ofAlgebraHom_hom_hom, ofAlgebraTensorIso_hom_hom_hom,
    tensorHom_comp_tensorHom_assoc, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.comp_id, Category.id_comp]
  rw [← tensorHom_comp_tensorHom_assoc, reassoc_of% h]
  -- Both linear maps are `a ⊗ₜ b ↦ f a ⊗ₜ g b`.
  have h' : ModuleCat.ofHom f.toLinearMap ⊗ₘ ModuleCat.ofHom g.toLinearMap =
      ModuleCat.ofHom (Algebra.TensorProduct.map f g).toLinearMap :=
    ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
  rw [h']

variable (R A)

/-- On `Spec R` the opposite of the sheaf of algebras of `A` is the sheaf of algebras of `Aᵐᵒᵖ`. -/
def ofAlgebraOppositeIso : (ofAlgebra R A).opposite ≅ ofAlgebra R Aᵐᵒᵖ :=
  oppositeIso (ofAlgebraIsoTildeFunctorObj R A) ≪≫
    tildeFunctorOppositeIso (R := .of R) (.of R A) (.of R Aᵐᵒᵖ) (AlgCat.monOppositeIso R A) ≪≫
      (ofAlgebraIsoTildeFunctorObj R _).symm

-- The carrier of `inverse.obj A` is recognized as `ModuleCat.of R A`, to compose transports.
attribute [local implicit_reducible] inverse in
/-- On underlying modules `ofAlgebraOppositeIso` is the image of `a ↦ op a` under `M ↦ M~`. -/
@[simp]
theorem ofAlgebraOppositeIso_hom_hom_hom :
    (ofAlgebraOppositeIso R A).hom.hom.hom =
      eqToHom ((opposite_obj_X _).trans (ofAlgebra_obj_X R A)) ≫
        (tilde.functor (.of R)).map (MulOpposite.opLinearEquiv R : A ≃ₗ[R] Aᵐᵒᵖ).toModuleIso.hom ≫
          eqToHom (ofAlgebra_obj_X R Aᵐᵒᵖ).symm := by
  simp only [ofAlgebraOppositeIso, Iso.trans_hom, Iso.symm_hom, oppositeIso_hom,
    oppositeMap_hom_hom, ObjectProperty.FullSubcategory.comp_hom, Mon.comp_hom',
    ofAlgebraIsoTildeFunctorObj_hom_hom_hom, ofAlgebraIsoTildeFunctorObj_inv_hom_hom,
    tildeFunctorOppositeIso_hom_hom_hom, AlgCat.monOppositeIso_hom_hom, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]

variable {R A}

/-- `ofAlgebraOppositeIso` is natural in the algebra. -/
@[reassoc]
theorem ofAlgebraOppositeIso_hom_naturality (f : A →ₐ[R] A') :
    oppositeMap (ofAlgebraHom f) ≫ (ofAlgebraOppositeIso R A').hom =
      (ofAlgebraOppositeIso R A).hom ≫ ofAlgebraHom (AlgHom.op f) := by
  refine hom_ext_of_hom ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, Mon.comp_hom', oppositeMap_hom_hom,
    ofAlgebraHom_hom_hom, ofAlgebraOppositeIso_hom_hom_hom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  -- Both composites of linear maps are `a ↦ op (f a)`.
  have h : ModuleCat.ofHom f.toLinearMap ≫
      (MulOpposite.opLinearEquiv R : A' ≃ₗ[R] A'ᵐᵒᵖ).toModuleIso.hom =
      (MulOpposite.opLinearEquiv R : A ≃ₗ[R] Aᵐᵒᵖ).toModuleIso.hom ≫
        ModuleCat.ofHom (AlgHom.op f).toLinearMap :=
    ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  rw [← Functor.map_comp_assoc, h, Functor.map_comp_assoc]

end Affine

end

end TauCeti.AlgebraicGeometry.SheafAlgebra
