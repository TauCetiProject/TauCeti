/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Tensoring a complex with an object of coefficients

Let `P` be a complex, of any shape, in a monoidal preadditive category `C`. For an object `N` of
`C`, the complex `N ⊗ P` has terms `N ⊗ Pᵢ`. It is an additive functor of `N`, and a linear one if
`C` is a linear monoidal category. For `P` a projective resolution of an object `M`, the homology of
`N ⊗ P` is `Tor(N, M)`.

## Main definitions

* `HomologicalComplex.tensorCoefficients P`: the functor `N ↦ N ⊗ P`.
* `HomologicalComplex.tensorCoefficientsUnitIso P`: the complex `𝟙_ C ⊗ P` is `P`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {ι : Type*} {c : ComplexShape ι} (P : HomologicalComplex C c)

/-- The functor sending an object `N` to the complex `N ⊗ P` with terms `N ⊗ Pᵢ`. -/
@[expose]
def tensorCoefficients : C ⥤ HomologicalComplex C c where
  obj N := (((tensoringLeft C).obj N).mapHomologicalComplex c).obj P
  map f := (NatTrans.mapHomologicalComplex ((tensoringLeft C).map f) c).app P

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

instance additive_tensorCoefficients : P.tensorCoefficients.Additive where

instance linear_tensorCoefficients (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C] :
    P.tensorCoefficients.Linear R where

/-- The complex `𝟙_ C ⊗ P` is `P`. -/
def tensorCoefficientsUnitIso : P.tensorCoefficients.obj (𝟙_ C) ≅ P :=
  Hom.isoOfComponents (fun i ↦ λ_ (P.X i)) fun i j _ ↦ (leftUnitor_naturality (P.d i j)).symm

/-- In each degree, `tensorCoefficientsUnitIso` is the left unitor. -/
theorem tensorCoefficientsUnitIso_hom_f (i : ι) :
    P.tensorCoefficientsUnitIso.hom.f i = (λ_ (P.X i)).hom :=
  (rfl)

/-- In each degree, the inverse of `tensorCoefficientsUnitIso` is the inverse left unitor. -/
theorem tensorCoefficientsUnitIso_inv_f (i : ι) :
    P.tensorCoefficientsUnitIso.inv.f i = (λ_ (P.X i)).inv :=
  (rfl)

end HomologicalComplex
