/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Linear
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Basic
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

section Transfer

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ K L : CochainComplex C ℤ, HasTensor K L]
  [(CochainComplex.KFlat.localizerMorphism C).HasLeftResolutions] [HasDerivedCategory.{w} C]
  (G : DerivedCategory C ⥤ DerivedCategory C ⥤ DerivedCategory C)
  (T : CochainComplex C ℤ → CochainComplex C ℤ ⥤ CochainComplex C ℤ)
  (e : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], T P ⋙ Q ≅ Q ⋙ G.obj (Q.obj P))

include e

/-- A bifunctor on the derived category is additive in the second variable if, for every K-flat
complex `P` in the first variable, it is computed by an additive functor `T P` on complexes. -/
private lemma additive_obj_of_isKFlat [∀ P, (T P).Additive] (X : DerivedCategory C) :
    (G.obj X).Additive := by
  have : ((CochainComplex.kFlat C).ι ⋙ Q).EssSurj := by
    simpa only [CochainComplex.KFlat.localizerMorphism_functor] using
      (CochainComplex.KFlat.localizerMorphism C).essSurj_of_hasLeftResolutions Q
  let P := ((CochainComplex.kFlat C).ι ⋙ Q).objPreimage X
  have : P.obj.IsKFlat := (CochainComplex.kFlat_iff P.obj).1 P.property
  have : (Q ⋙ G.obj (Q.obj P.obj)).Additive := additive_of_iso (e P.obj)
  have : (G.obj (((CochainComplex.kFlat C).ι ⋙ Q).obj P)).Additive :=
    additive_of_Q_comp (G.obj (Q.obj P.obj))
  exact additive_of_iso (G.mapIso (((CochainComplex.kFlat C).ι ⋙ Q).objObjPreimageIso X))

/-- A bifunctor on the derived category is `R`-linear in the second variable if, for every K-flat
complex `P` in the first variable, it is computed by an `R`-linear functor `T P` on complexes. -/
private lemma linear_obj_of_isKFlat (R : Type*) [Ring R] [Linear R C] [∀ P, (T P).Linear R]
    (X : DerivedCategory C) : (G.obj X).Linear R := by
  have : ((CochainComplex.kFlat C).ι ⋙ Q).EssSurj := by
    simpa only [CochainComplex.KFlat.localizerMorphism_functor] using
      (CochainComplex.KFlat.localizerMorphism C).essSurj_of_hasLeftResolutions Q
  let P := ((CochainComplex.kFlat C).ι ⋙ Q).objPreimage X
  have : P.obj.IsKFlat := (CochainComplex.kFlat_iff P.obj).1 P.property
  have : (Q ⋙ G.obj (Q.obj P.obj)).Linear R := linear_of_iso R (e P.obj)
  have : (G.obj (((CochainComplex.kFlat C).ι ⋙ Q).obj P)).Linear R :=
    linear_of_Q_comp R (G.obj (Q.obj P.obj))
  exact linear_of_iso R (G.mapIso (((CochainComplex.kFlat C).ι ⋙ Q).objObjPreimageIso X))

end Transfer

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
    ((derivedTensor C).obj X).Additive :=
  additive_obj_of_isKFlat (derivedTensor C) MonoidalCategory.tensorLeft
    (fun P _ ↦ (asIso (Functor.bifunctorCounit₁ (derivedTensorCounit C) P)).symm) X

/-- The derived tensor product is additive in the first variable. -/
instance additive_derivedTensor_flip_obj (Y : DerivedCategory C) :
    ((derivedTensor C).flip.obj Y).Additive :=
  additive_obj_of_isKFlat (derivedTensor C).flip MonoidalCategory.tensorRight
    (fun P _ ↦ (asIso (Functor.bifunctorCounit₂ (derivedTensorCounit C) P)).symm) Y

variable (R : Type*) [Ring R] [Linear R C] [MonoidalLinear R C]

/-- The derived tensor product is `R`-linear in the second variable when the tensor product of `C`
is `R`-linear. -/
instance linear_derivedTensor_obj (X : DerivedCategory C) :
    ((derivedTensor C).obj X).Linear R :=
  linear_obj_of_isKFlat (derivedTensor C) MonoidalCategory.tensorLeft
    (fun P _ ↦ (asIso (Functor.bifunctorCounit₁ (derivedTensorCounit C) P)).symm) R X

/-- The derived tensor product is `R`-linear in the first variable when the tensor product of `C`
is `R`-linear. -/
instance linear_derivedTensor_flip_obj (Y : DerivedCategory C) :
    ((derivedTensor C).flip.obj Y).Linear R :=
  linear_obj_of_isKFlat (derivedTensor C).flip MonoidalCategory.tensorRight
    (fun P _ ↦ (asIso (Functor.bifunctorCounit₂ (derivedTensorCounit C) P)).symm) R Y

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
