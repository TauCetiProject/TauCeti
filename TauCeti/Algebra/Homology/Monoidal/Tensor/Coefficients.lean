/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.Algebra.Homology.Functor.AsFunctor
public import TauCeti.Algebra.Homology.Linear

/-!
# Tensoring a complex with an object of coefficients

Let `P` be a complex, of any shape, in a monoidal preadditive category `C`. For an object `N` of
`C`, the complex `N ⊗ P` has terms `N ⊗ Pᵢ`. It is an additive functor of `N`, and a linear one if
`C` is a linear monoidal category. Its homology is the *homology of `P` with coefficients in `N`*,
which for `N = 𝟙_ C` is the homology of `P`. For `P` a projective resolution of an object `M`, the
homology of `N ⊗ P` is `Tor(N, M)`.

## Main definitions

* `HomologicalComplex.tensorCoefficients P`: the functor `N ↦ N ⊗ P`.
* `HomologicalComplex.tensorCoefficientsMap φ`: the natural map `N ⊗ P ⟶ N ⊗ P'` induced by a
  morphism of complexes `φ : P ⟶ P'`.
* `HomologicalComplex.tensorCoefficientsUnitIso P`: the complex `𝟙_ C ⊗ P` is `P`.
* `HomologicalComplex.unitAction P`: the map `𝟙_ C ⊗ P ⟶ P` of `tensorCoefficientsUnitIso`, on the
  image of `P` under the functor `𝟙_ C ⊗ -`.
* `HomologicalComplex.tensorRightIsoTensorCoefficients P N`: the complex with terms `Pᵢ ⊗ N` is
  `N ⊗ P`, if `C` is braided.
* `HomologicalComplex.homologyCoefficients P i`: the functor `N ↦ Hᵢ(N ⊗ P)`.
* `HomologicalComplex.homologyCoefficientsUnitIso P i`: `Hᵢ(𝟙_ C ⊗ P) ≅ Hᵢ(P)`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {ι : Type*} {c : ComplexShape ι} (P : HomologicalComplex C c)

/-- The functor sending an object `N` to the complex `N ⊗ P` with terms `N ⊗ Pᵢ`. It is the complex
of functors `- ⊗ Pᵢ`, regarded as a functor to complexes. -/
@[expose]
def tensorCoefficients : C ⥤ HomologicalComplex C c :=
  (((tensoringRight C).mapHomologicalComplex c).obj P).asFunctor

/-- The terms of `N ⊗ P`. This is not a `simp` lemma, since it would rewrite the types of elements
and of morphisms in the other lemmas. -/
theorem tensorCoefficients_obj_X (N : C) (i : ι) : (P.tensorCoefficients.obj N).X i = N ⊗ P.X i :=
  rfl

/-- The differentials of `N ⊗ P` are those of `P`, tensored with `N`. -/
@[simp]
theorem tensorCoefficients_obj_d (N : C) (i j : ι) :
    (P.tensorCoefficients.obj N).d i j = N ◁ P.d i j :=
  rfl

/-- A map of coefficients acts on each term of `N ⊗ P` through its action on `N`. -/
@[simp]
theorem tensorCoefficients_map_f {N N' : C} (f : N ⟶ N') (i : ι) :
    (P.tensorCoefficients.map f).f i = f ▷ P.X i :=
  rfl

instance additive_tensorCoefficients : P.tensorCoefficients.Additive :=
  inferInstanceAs (((tensoringRight C).mapHomologicalComplex c).obj P).asFunctor.Additive

instance linear_tensorCoefficients (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C] :
    P.tensorCoefficients.Linear R where

section Map

variable {P} {P' P'' : HomologicalComplex C c}

/-- A morphism of complexes `φ : P ⟶ P'` induces maps `N ⊗ P ⟶ N ⊗ P'`, natural in `N`. -/
def tensorCoefficientsMap (φ : P ⟶ P') : P.tensorCoefficients ⟶ P'.tensorCoefficients :=
  complexOfFunctorsToFunctorToComplex.map (((tensoringRight C).mapHomologicalComplex c).map φ)

/-- At `N`, `tensorCoefficientsMap φ` is the image of `φ` under the functor `N ⊗ -`, applied to each
term. This is not a `simp` lemma, since the simp normal form is `tensorCoefficientsMap_app_f`. -/
theorem tensorCoefficientsMap_app (φ : P ⟶ P') (N : C) :
    (tensorCoefficientsMap φ).app N = (((tensoringLeft C).obj N).mapHomologicalComplex c).map φ :=
  (rfl)

/-- In each degree, `tensorCoefficientsMap φ` is `φ` tensored with the coefficients. -/
@[simp]
theorem tensorCoefficientsMap_app_f (φ : P ⟶ P') (N : C) (i : ι) :
    ((tensorCoefficientsMap φ).app N).f i = N ◁ φ.f i :=
  (rfl)

@[simp]
theorem tensorCoefficientsMap_id : tensorCoefficientsMap (𝟙 P) = 𝟙 P.tensorCoefficients :=
  -- `tensorCoefficientsMap` is by definition the action of this composite functor on morphisms
  ((tensoringRight C).mapHomologicalComplex c ⋙ complexOfFunctorsToFunctorToComplex).map_id P

@[simp, reassoc]
theorem tensorCoefficientsMap_comp (φ : P ⟶ P') (ψ : P' ⟶ P'') :
    tensorCoefficientsMap (φ ≫ ψ) = tensorCoefficientsMap φ ≫ tensorCoefficientsMap ψ :=
  -- `tensorCoefficientsMap` is by definition the action of this composite functor on morphisms
  ((tensoringRight C).mapHomologicalComplex c ⋙ complexOfFunctorsToFunctorToComplex).map_comp φ ψ

end Map

/-- The complex `𝟙_ C ⊗ P` is `P`. -/
def tensorCoefficientsUnitIso : P.tensorCoefficients.obj (𝟙_ C) ≅ P :=
  -- by definition, the term of `𝟙_ C ⊗ P` in degree `i` is `𝟙_ C ⊗ P.X i` and its differential is
  -- `𝟙_ C ◁ P.d i j` (`tensorCoefficients_obj_X`, `tensorCoefficients_obj_d`)
  Hom.isoOfComponents (fun i ↦ λ_ (P.X i)) fun i j _ ↦ (leftUnitor_naturality (P.d i j)).symm

/-- In each degree, `tensorCoefficientsUnitIso` is the left unitor. -/
@[simp]
theorem tensorCoefficientsUnitIso_hom_f (i : ι) :
    P.tensorCoefficientsUnitIso.hom.f i = (λ_ (P.X i)).hom :=
  (rfl)

/-- In each degree, the inverse of `tensorCoefficientsUnitIso` is the inverse left unitor. -/
@[simp]
theorem tensorCoefficientsUnitIso_inv_f (i : ι) :
    P.tensorCoefficientsUnitIso.inv.f i = (λ_ (P.X i)).inv :=
  (rfl)

/-- `tensorCoefficientsUnitIso` is natural in the complex. -/
@[reassoc]
theorem tensorCoefficientsUnitIso_hom_naturality {P P' : HomologicalComplex C c} (φ : P ⟶ P') :
    (tensorCoefficientsMap φ).app (𝟙_ C) ≫ P'.tensorCoefficientsUnitIso.hom =
      P.tensorCoefficientsUnitIso.hom ≫ φ := by
  refine hom_ext _ _ fun i ↦ ?_
  rw [comp_f, comp_f, tensorCoefficientsMap_app_f, tensorCoefficientsUnitIso_hom_f,
    tensorCoefficientsUnitIso_hom_f]
  -- the term of `𝟙_ C ⊗ P` in degree `i` is `𝟙_ C ⊗ P.X i`
  -- by definition (`tensorCoefficients_obj_X`)
  exact leftUnitor_naturality (φ.f i)

/-- **The action of the unit object on a complex**: the map `𝟙_ C ⊗ P ⟶ P` given by the left
unitors, on the complex `𝟙_ C ⊗ P` written as the image of `P` under the functor `𝟙_ C ⊗ -`. A
cochain with values in the unit object is capped along this map. -/
def unitAction : ((tensorLeft (𝟙_ C)).mapHomologicalComplex c).obj P ⟶ P :=
  -- by definition, `𝟙_ C ⊗ P` is the image of `P` under the functor `tensorLeft (𝟙_ C)`
  P.tensorCoefficientsUnitIso.hom

/-- The components of the action of the unit object are the left unitors. -/
@[simp]
theorem unitAction_f (i : ι) : P.unitAction.f i = (λ_ (P.X i)).hom :=
  (rfl)

/-- The action of the unit object is natural in the complex. -/
@[reassoc]
theorem unitAction_naturality {P P' : HomologicalComplex C c} (φ : P ⟶ P') :
    P.unitAction ≫ φ =
      ((tensorLeft (𝟙_ C)).mapHomologicalComplex c).map φ ≫ P'.unitAction := by
  ext i : 1
  simp

section Braided

variable [BraidedCategory C]

/-- In a braided category, the complex with terms `Pᵢ ⊗ N` is isomorphic to `N ⊗ P`. -/
def tensorRightIsoTensorCoefficients (N : C) :
    ((tensorRight N).mapHomologicalComplex c).obj P ≅ P.tensorCoefficients.obj N :=
  -- by definition, `N ⊗ P` is the image of `P` under the functor `tensorLeft N`
  (NatIso.mapHomologicalComplex (BraidedCategory.tensorLeftIsoTensorRight N).symm c).app P

/-- In each degree, `tensorRightIsoTensorCoefficients` is the inverse of the braiding. -/
@[simp]
theorem tensorRightIsoTensorCoefficients_hom_f (N : C) (i : ι) :
    (P.tensorRightIsoTensorCoefficients N).hom.f i = (β_ N (P.X i)).inv :=
  (rfl)

/-- In each degree, the inverse of `tensorRightIsoTensorCoefficients` is the braiding. -/
@[simp]
theorem tensorRightIsoTensorCoefficients_inv_f (N : C) (i : ι) :
    (P.tensorRightIsoTensorCoefficients N).inv.f i = (β_ N (P.X i)).hom :=
  (rfl)

/-- `tensorRightIsoTensorCoefficients` is natural in the coefficients. -/
@[reassoc]
theorem tensorRightIsoTensorCoefficients_hom_naturality {N N' : C} (f : N ⟶ N') :
    (NatTrans.mapHomologicalComplex ((tensoringRight C).map f) c).app P ≫
        (P.tensorRightIsoTensorCoefficients N').hom =
      (P.tensorRightIsoTensorCoefficients N).hom ≫ P.tensorCoefficients.map f := by
  refine hom_ext _ _ fun i ↦ ?_
  rw [comp_f, comp_f, tensorRightIsoTensorCoefficients_hom_f,
    tensorRightIsoTensorCoefficients_hom_f, tensorCoefficients_map_f]
  -- the term of `N ⊗ P` in degree `i` is `N ⊗ P.X i` by definition (`tensorCoefficients_obj_X`)
  exact BraidedCategory.braiding_inv_naturality_right (P.X i) f

end Braided

section Homology

variable [CategoryWithHomology C]

/-- **Homology with coefficients**: the functor sending an object `N` to `Hᵢ(N ⊗ P)`. -/
abbrev homologyCoefficients (i : ι) : C ⥤ C :=
  P.tensorCoefficients ⋙ homologyFunctor C c i

instance additive_homologyCoefficients (i : ι) : (P.homologyCoefficients i).Additive :=
  inferInstanceAs (_ ⋙ _).Additive

instance linear_homologyCoefficients (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C]
    (i : ι) : (P.homologyCoefficients i).Linear R :=
  inferInstanceAs ((_ ⋙ _).Linear R)

/-- Homology with coefficients in `N` vanishes in degree `i` exactly when `N ⊗ P` is exact there. -/
theorem isZero_homologyCoefficients_iff_exactAt (N : C) (i : ι) :
    IsZero ((P.homologyCoefficients i).obj N) ↔ (P.tensorCoefficients.obj N).ExactAt i :=
  (exactAt_iff_isZero_homology _ i).symm

/-- Homology with coefficients in the monoidal unit is the homology of the complex. -/
def homologyCoefficientsUnitIso (i : ι) : (P.homologyCoefficients i).obj (𝟙_ C) ≅ P.homology i :=
  (homologyFunctor C c i).mapIso P.tensorCoefficientsUnitIso

/-- `homologyCoefficientsUnitIso` is induced by `tensorCoefficientsUnitIso`. -/
@[simp]
theorem homologyCoefficientsUnitIso_hom (i : ι) :
    (P.homologyCoefficientsUnitIso i).hom = homologyMap P.tensorCoefficientsUnitIso.hom i :=
  (rfl)

/-- The inverse of `homologyCoefficientsUnitIso` is induced by that of
`tensorCoefficientsUnitIso`. -/
@[simp]
theorem homologyCoefficientsUnitIso_inv (i : ι) :
    (P.homologyCoefficientsUnitIso i).inv = homologyMap P.tensorCoefficientsUnitIso.inv i :=
  (rfl)

end Homology

end HomologicalComplex
