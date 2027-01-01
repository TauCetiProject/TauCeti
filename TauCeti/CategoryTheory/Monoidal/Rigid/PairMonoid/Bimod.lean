/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.PairMonoid
public import Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer
public import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# The bimodules of an exact pairing

For an exact pairing of `X` with `Y`, the monoid object `X ⊗ Y` acts on `X` from the left and on `Y`
from the right, both by evaluating the two adjacent factors. This file defines `X` and `Y` as
bimodules over `X ⊗ Y` and the trivial monoid object `𝟙_ C`, which acts by the unitors.

In a linear category the pairing can be rescaled, with the coevaluation multiplied by `c` and the
evaluation by `c⁻¹`. The monoid object `X ⊗ Y` is then rescaled by `c`
(`CategoryTheory.ExactPairing.rescale_monObj`), and the two actions are multiplied by `c⁻¹`.

## Main declarations

* `CategoryTheory.ExactPairing.leftBimod`, `CategoryTheory.ExactPairing.rightBimod`: the bimodules
  `X` and `Y`.
* `CategoryTheory.ExactPairing.rightBimod_actRight_whiskerRight_comp_evaluation`: the evaluation is
  balanced over `X ⊗ Y`.
* `CategoryTheory.ExactPairing.isSplitCoequalizerEvaluation`: if the evaluation has a section, it is
  a split coequalizer of the two actions of `X ⊗ Y`, so `Y ⊗_{X ⊗ Y} X` is the tensor unit.
* `CategoryTheory.ExactPairing.rescale_leftBimod_actLeft`,
  `CategoryTheory.ExactPairing.rescale_rightBimod_actRight`: the actions for a rescaled pairing.
-/

public section

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C} (P : ExactPairing X Y)

/-- The object `X` of an exact pairing of `X` with `Y`, as a bimodule over `X ⊗ Y` and the trivial
monoid object. The left action evaluates `Y ⊗ X`. -/
@[expose, implicit_reducible, simps]
noncomputable def leftBimod : Bimod P.mon (Mon.mk (𝟙_ C)) where
  X := X
  actLeft := (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom
  one_actLeft := by simp
  left_assoc := by
    -- This is the action of the internal endomorphism algebra of `X` on `X` by evaluation.
    have h := MonoidalLeftAction.internalHomComp_eval P.actionAdjunction P.actionAdjunction X
    rw [← MonoidalLeftAction.internalEndMonObj_mul, ← P.monObj_eq_internalEndMonObj,
      P.internalHomEval_actionAdjunction] at h
    simpa only [mon_X, selfLeftAction_actionAssocIso, selfLeftAction_actionHomLeft,
      selfLeftAction_actionHomRight, selfLeftAction_actionObj, Functor.flip_obj_obj,
      curriedTensor_obj_obj] using h
  actRight := (ρ_ X).hom
  right_assoc := by simp [unitors_equal]

/-- The object `Y` of an exact pairing of `X` with `Y`, as a bimodule over the trivial monoid object
and `X ⊗ Y`. The right action evaluates `Y ⊗ X`. -/
@[expose, implicit_reducible, simps]
noncomputable def rightBimod : Bimod (Mon.mk (𝟙_ C)) P.mon where
  X := Y
  actLeft := (λ_ Y).hom
  actRight := (α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom
  actRight_one := by simp
  right_assoc := by
    simp only [mon_X, monObj_mul]
    calc
      _ = 𝟙 _ ⊗≫ ((Y ⊗ X) ◁ ε_ X Y ≫ ε_ X Y ▷ 𝟙_ C) ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal

/-- The evaluation of an exact pairing is balanced: it identifies the right action of `X ⊗ Y` on `Y`
with its left action on `X`. -/
@[reassoc]
theorem rightBimod_actRight_whiskerRight_comp_evaluation :
    P.rightBimod.actRight ▷ P.leftBimod.X ≫ ε_ X Y =
      (α_ P.rightBimod.X P.mon.X P.leftBimod.X).hom ≫ P.rightBimod.X ◁ P.leftBimod.actLeft ≫
        ε_ X Y := by
  simp only [mon_X, rightBimod_X, leftBimod_X, rightBimod_actRight, leftBimod_actLeft]
  calc
    _ = 𝟙 _ ⊗≫ (ε_ X Y ▷ (Y ⊗ X) ≫ 𝟙_ C ◁ ε_ X Y) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- **The relative tensor product of a dual pair is the tensor unit.** If the evaluation
`ev : Y ⊗ X ⟶ 𝟙_ C` of an exact pairing of `X` with `Y` has a section `s`, it is a split coequalizer
of the two actions of the monoid object `Q = X ⊗ Y`, so `Y ⊗_Q X` is `𝟙_ C`. In a dagger category
with `ev ev† = 1` one can take `s = ev†`. -/
noncomputable def isSplitCoequalizerEvaluation (s : 𝟙_ C ⟶ Y ⊗ X) (h : s ≫ ε_ X Y = 𝟙 (𝟙_ C)) :
    IsSplitCoequalizer (P.rightBimod.actRight ▷ P.leftBimod.X)
      ((α_ P.rightBimod.X P.mon.X P.leftBimod.X).hom ≫ P.rightBimod.X ◁ P.leftBimod.actLeft)
      (ε_ X Y) where
  rightSection := s
  leftSection := (ρ_ (Y ⊗ X)).inv ≫ (Y ⊗ X) ◁ s ≫ (α_ Y X (Y ⊗ X)).hom ≫
    Y ◁ (α_ X Y X).inv ≫ (α_ Y (X ⊗ Y) X).inv
  condition :=
    P.rightBimod_actRight_whiskerRight_comp_evaluation.trans (Category.assoc _ _ _).symm
  rightSection_π := h
  leftSection_bottom := by
    simp only [mon_X, rightBimod_X, leftBimod_X, leftBimod_actLeft]
    calc
      _ = 𝟙 _ ⊗≫ (Y ⊗ X) ◁ (s ≫ ε_ X Y) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [h]; monoidal
  leftSection_top := by
    simp only [mon_X, rightBimod_X, leftBimod_X, rightBimod_actRight]
    calc
      _ = 𝟙 _ ⊗≫ ((Y ⊗ X) ◁ s ≫ ε_ X Y ▷ (Y ⊗ X)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal

/-- The right section of `CategoryTheory.ExactPairing.isSplitCoequalizerEvaluation` is the given
section of the evaluation. -/
@[simp]
theorem isSplitCoequalizerEvaluation_rightSection (s : 𝟙_ C ⟶ Y ⊗ X) (h : s ≫ ε_ X Y = 𝟙 (𝟙_ C)) :
    (P.isSplitCoequalizerEvaluation s h).rightSection = s := (rfl)

/-- The left section of `CategoryTheory.ExactPairing.isSplitCoequalizerEvaluation` inserts the given
section `s` of the evaluation on the right of `Y ⊗ X`, and brackets the four factors as
`(Y ⊗ (X ⊗ Y)) ⊗ X`. -/
theorem isSplitCoequalizerEvaluation_leftSection (s : 𝟙_ C ⟶ Y ⊗ X) (h : s ≫ ε_ X Y = 𝟙 (𝟙_ C)) :
    (P.isSplitCoequalizerEvaluation s h).leftSection =
      (ρ_ (Y ⊗ X)).inv ≫ (Y ⊗ X) ◁ s ≫ (α_ Y X (Y ⊗ X)).hom ≫ Y ◁ (α_ X Y X).inv ≫
        (α_ Y (X ⊗ Y) X).inv := (rfl)

section Rescale

variable [Preadditive C] [MonoidalPreadditive C] {R : Type*} [Semiring R] [Linear R C]
  [MonoidalLinear R C] (c : Rˣ)

/-- Rescaling an exact pairing by `c` multiplies the left action on `X` by `c⁻¹`. -/
theorem rescale_leftBimod_actLeft :
    (P.rescale c).leftBimod.actLeft = (↑c⁻¹ : R) • P.leftBimod.actLeft := by
  simp

/-- Rescaling an exact pairing by `c` multiplies the right action on `Y` by `c⁻¹`. -/
theorem rescale_rightBimod_actRight :
    (P.rescale c).rightBimod.actRight = (↑c⁻¹ : R) • P.rightBimod.actRight := by
  simp

end Rescale

end CategoryTheory.ExactPairing
