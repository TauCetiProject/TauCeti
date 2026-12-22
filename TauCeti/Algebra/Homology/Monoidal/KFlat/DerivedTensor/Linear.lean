/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Linear
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor
public import TauCeti.Algebra.Homology.Monoidal.Linear

/-!
# The derived tensor product is linear in each variable

The derived tensor product `TauCeti.derivedTensor C` on the unbounded derived category of an
abelian monoidal category `C` is additive in each variable, and `R`-linear in each variable when
the tensor product of `C` is `R`-linear. Tensoring with a K-flat complex is computed on complexes,
where the statement is `HomologicalComplex.monoidalPreadditive` and
`HomologicalComplex.monoidalLinear`, and additivity and linearity descend along the localization
functor (`DerivedCategory.additive_of_Q_comp`, `DerivedCategory.linear_of_Q_comp`).

## Main declarations

* `TauCeti.additive_derivedTensor_obj`, `TauCeti.additive_derivedTensor_flip_obj`: additivity in
  each variable.
* `TauCeti.linear_derivedTensor_obj`, `TauCeti.linear_derivedTensor_flip_obj`: linearity in each
  variable.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex DerivedCategory
open scoped MonoidalCategory

universe w

namespace TauCeti

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w} C]

/-- The derived tensor product is additive in the second variable. -/
instance additive_derivedTensor_obj (X : DerivedCategory C) :
    ((derivedTensor C).obj X).Additive := by
  obtain ⟨P, _, ⟨e⟩⟩ := exists_isKFlat_Q_obj_iso X
  have : (Q ⋙ (derivedTensor C).obj (Q.obj P)).Additive :=
    additive_of_iso (F := MonoidalCategory.tensorLeft P ⋙ Q)
      (asIso (Functor.bifunctorCounit₁ (derivedTensorCounit C) P)).symm
  have := additive_of_Q_comp ((derivedTensor C).obj (Q.obj P))
  exact additive_of_iso ((derivedTensor C).mapIso e)

/-- The derived tensor product is additive in the first variable. -/
instance additive_derivedTensor_flip_obj (Y : DerivedCategory C) :
    ((derivedTensor C).flip.obj Y).Additive := by
  obtain ⟨P, _, ⟨e⟩⟩ := exists_isKFlat_Q_obj_iso Y
  have : (Q ⋙ (derivedTensor C).flip.obj (Q.obj P)).Additive :=
    additive_of_iso (F := MonoidalCategory.tensorRight P ⋙ Q)
      (asIso (Functor.bifunctorCounit₂ (derivedTensorCounit C) P)).symm
  have := additive_of_Q_comp ((derivedTensor C).flip.obj (Q.obj P))
  exact additive_of_iso ((derivedTensor C).flip.mapIso e)

variable (R : Type*) [Ring R] [Linear R C] [MonoidalLinear R C]

/-- The derived tensor product is `R`-linear in the second variable when the tensor product of `C`
is `R`-linear. -/
instance linear_derivedTensor_obj (X : DerivedCategory C) :
    ((derivedTensor C).obj X).Linear R := by
  obtain ⟨P, _, ⟨e⟩⟩ := exists_isKFlat_Q_obj_iso X
  have : (Q ⋙ (derivedTensor C).obj (Q.obj P)).Linear R :=
    linear_of_iso R (F := MonoidalCategory.tensorLeft P ⋙ Q)
      (asIso (Functor.bifunctorCounit₁ (derivedTensorCounit C) P)).symm
  have := linear_of_Q_comp R ((derivedTensor C).obj (Q.obj P))
  exact linear_of_iso R ((derivedTensor C).mapIso e)

/-- The derived tensor product is `R`-linear in the first variable when the tensor product of `C`
is `R`-linear. -/
instance linear_derivedTensor_flip_obj (Y : DerivedCategory C) :
    ((derivedTensor C).flip.obj Y).Linear R := by
  obtain ⟨P, _, ⟨e⟩⟩ := exists_isKFlat_Q_obj_iso Y
  have : (Q ⋙ (derivedTensor C).flip.obj (Q.obj P)).Linear R :=
    linear_of_iso R (F := MonoidalCategory.tensorRight P ⋙ Q)
      (asIso (Functor.bifunctorCounit₂ (derivedTensorCounit C) P)).symm
  have := linear_of_Q_comp R ((derivedTensor C).flip.obj (Q.obj P))
  exact linear_of_iso R ((derivedTensor C).flip.mapIso e)

/-- The derived tensor product is additive in morphisms of the first variable. -/
@[simp]
lemma derivedTensor_map_add_app {X X' : DerivedCategory C} (f g : X ⟶ X')
    (Y : DerivedCategory C) :
    ((derivedTensor C).map (f + g)).app Y =
      ((derivedTensor C).map f).app Y + ((derivedTensor C).map g).app Y :=
  ((derivedTensor C).flip.obj Y).map_add

/-- The derived tensor product sends the zero morphism of the first variable to zero. -/
@[simp]
lemma derivedTensor_map_zero_app (X X' Y : DerivedCategory C) :
    ((derivedTensor C).map (0 : X ⟶ X')).app Y = 0 :=
  ((derivedTensor C).flip.obj Y).map_zero X X'

/-- The derived tensor product commutes with negation of morphisms of the first variable. -/
@[simp]
lemma derivedTensor_map_neg_app {X X' : DerivedCategory C} (f : X ⟶ X') (Y : DerivedCategory C) :
    ((derivedTensor C).map (-f)).app Y = -((derivedTensor C).map f).app Y :=
  ((derivedTensor C).flip.obj Y).map_neg

/-- The derived tensor product is `R`-linear in morphisms of the first variable. -/
@[simp]
lemma derivedTensor_map_smul_app {X X' : DerivedCategory C} (r : R) (f : X ⟶ X')
    (Y : DerivedCategory C) :
    ((derivedTensor C).map (r • f)).app Y = r • ((derivedTensor C).map f).app Y :=
  ((derivedTensor C).flip.obj Y).map_smul r f

end TauCeti
