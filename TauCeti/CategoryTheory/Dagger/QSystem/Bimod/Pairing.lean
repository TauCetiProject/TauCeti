/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.QSystem.Bimod
public import TauCeti.CategoryTheory.Dagger.QSystem.Pairing
public import TauCeti.CategoryTheory.Monoidal.Rigid.PairMonoid.Bimod
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# The bimodules of a dual pair and their relative tensor product

Let `X` and `Y` be dual objects of a dagger monoidal category, with coevaluation
`coev : 𝟙_ C ⟶ X ⊗ Y` and evaluation `ev : Y ⊗ X ⟶ 𝟙_ C`, and let `Q = X ⊗ Y` be their dagger
Frobenius object, with multiplication `1 ⊗ ev ⊗ 1` and unit `coev`. Then `X` is a left `Q`-module
and `Y` a right `Q`-module, both by evaluating the two adjacent factors. Regarded as bimodules over
`Q` and the trivial monoid object they are dagger Frobenius bimodules.

The balanced projector on `Y ⊗ X` is `ev† ev`. If `ev ev† = 1`, so that `Q` is a Q-system, it is the
range projection of the isometry `ev†`, and the evaluation is a split coequalizer of the two actions
of `Q`, by `CategoryTheory.ExactPairing.isSplitCoequalizerEvaluation` with section `ev†`: the
relative tensor product `Y ⊗_Q X` is the tensor unit.

On the other side, the balanced projector on `X ⊗ Y` over the trivial monoid object is the identity
(`Bimod.balancedProjector_trivial`): the relative tensor product `X ⊗_𝟙 Y` is all of `X ⊗ Y`.

## Main declarations

* `CategoryTheory.ExactPairing.daggerFrobeniusBimod_leftBimod`,
  `CategoryTheory.ExactPairing.daggerFrobeniusBimod_rightBimod`: the Frobenius equations of `X` and
  `Y`.
* `CategoryTheory.ExactPairing.balancedProjector_rightBimod_leftBimod`: the balanced projector on
  `Y ⊗ X` is `ev† ev`.

## References

* Q. Chen, R. Hernández Palomares, C. Jones and D. Penneys, *Q-system completion for
  C*-2-categories*, arXiv:2105.12010, Theorem 3.36, for the splitting of a Q-system as the tensor
  product of an object with its dual.
-/

public section

universe v u

open CategoryTheory MonoidalCategory TauCeti
open scoped MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace CategoryTheory.ExactPairing

variable [DaggerCategory C] [DaggerMonoidalCategory C] {X Y : C} (P : ExactPairing X Y)

/-- The bimodule `X` of an exact pairing of `X` with `Y` is a dagger Frobenius bimodule. -/
instance daggerFrobeniusBimod_leftBimod : DaggerFrobeniusBimod P.leftBimod where
  actLeft_comp_dagger_actLeft := by
    simp only [mon_X, leftBimod_X, leftBimod_actLeft, dagger_monObj_mul, dagger_comp,
      dagger_whiskerLeft, dagger_associator_hom, dagger_rightUnitor_hom, Category.assoc]
    generalize dagger (ε_ X Y) = e
    calc
      _ = 𝟙 _ ⊗≫ X ◁ (𝟙_ C ◁ ε_ X Y ≫ e ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  actRight_comp_dagger_actRight := by
    simp [unitors_equal]

/-- The bimodule `Y` of an exact pairing of `X` with `Y` is a dagger Frobenius bimodule. -/
instance daggerFrobeniusBimod_rightBimod : DaggerFrobeniusBimod P.rightBimod where
  actLeft_comp_dagger_actLeft := by
    simp [unitors_equal]
  actRight_comp_dagger_actRight := by
    simp only [mon_X, rightBimod_X, rightBimod_actRight, dagger_monObj_mul, dagger_comp,
      dagger_whiskerRight, dagger_associator_inv, dagger_leftUnitor_hom, Category.assoc]
    generalize dagger (ε_ X Y) = e
    calc
      _ = 𝟙 _ ⊗≫ (ε_ X Y ▷ 𝟙_ C ≫ 𝟙_ C ◁ e) ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

/-- The balanced projector on `Y ⊗ X`, for an exact pairing of `X` with `Y` and the actions of
`X ⊗ Y`, is `ev† ev`; in diagrammatic order this is `ε_ X Y ≫ dagger (ε_ X Y)`. -/
@[simp]
theorem balancedProjector_rightBimod_leftBimod :
    Bimod.balancedProjector P.rightBimod P.leftBimod = ε_ X Y ≫ dagger (ε_ X Y) := by
  rw [Bimod.balancedProjector_eq_whiskerLeft_dagger_actLeft]
  simp only [mon_X, rightBimod_X, leftBimod_X, leftBimod_actLeft, rightBimod_actRight, dagger_comp,
    dagger_whiskerLeft, dagger_associator_hom, dagger_rightUnitor_hom, Category.assoc]
  generalize dagger (ε_ X Y) = e
  calc
    _ = 𝟙 _ ⊗≫ ((Y ⊗ X) ◁ e ≫ ε_ X Y ▷ (Y ⊗ X)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end CategoryTheory.ExactPairing
