/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
public import TauCeti.CategoryTheory.Monoidal.Rigid.Biproduct
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Duals and split simple families

Let `S` be a split simple family of a monoidal `R`-linear category `C`. Every object of `C` is a
finite biproduct of members of `S`, so `C` is rigid as soon as every member has a right and a left
dual. If `R` is nontrivial, a right dual of a member is again isomorphic to a member, because its
endomorphisms have rank one.

## Main definitions

* `TauCeti.IsSplitSimpleFamily.rigidCategory`: duals of the members give duals of all objects.
* `TauCeti.IsSplitSimpleFamily.rigidCategoryRightDualIso` and
  `TauCeti.IsSplitSimpleFamily.rigidCategoryLeftDualIso`: the duals of a member obtained in this way
  are isomorphic to the given ones, compatibly with evaluation and coevaluation.

## Main results

* `TauCeti.IsSplitSimpleFamily.existsUnique_nonempty_iso_of_exactPairing`: over a nontrivial
  commutative semiring, a right dual of a member is isomorphic to exactly one member.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace TauCeti.IsSplitSimpleFamily

universe w v u

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)

include hS in
/-- Over a nontrivial commutative semiring, a right dual of a member of a split simple family is
isomorphic to exactly one member. -/
theorem existsUnique_nonempty_iso_of_exactPairing [MonoidalLinear R C] [Nontrivial R]
    (i : ι) (Y : C) [ExactPairing (S i) Y] : ∃! j, Nonempty (Y ≅ S j) := by
  -- `End Y ≃ Hom(Y, 𝟙 ⊗ Y) ≃ Hom(Y ⊗ S i, 𝟙) ≃ Hom(S i, S i ⊗ 𝟙) ≃ End (S i)`
  let e := (Linear.homCongr R (Iso.refl Y) (λ_ Y).symm).trans
    ((tensorRightHomLinearEquiv R Y (S i) Y (𝟙_ C)).symm.trans
      ((tensorLeftHomLinearEquiv R (S i) (S i) Y (𝟙_ C)).trans
        (Linear.homCongr R (Iso.refl (S i)) (ρ_ (S i)))))
  rw [← hS.finrank_end_eq_one_iff, e.finrank_eq, hS.finrank_hom_self]

variable [∀ i, HasRightDual (S i)] [∀ i, HasLeftDual (S i)]

/-- **A category with a split simple family is rigid** if every member of the family has a right and
a left dual. The right dual of `X` is the biproduct of the right duals of the members in a chosen
decomposition of `X` as a finite biproduct of members, and similarly for the left dual. For a member
`S i` it is isomorphic to the given dual, by `TauCeti.IsSplitSimpleFamily.rigidCategoryRightDualIso`
and `TauCeti.IsSplitSimpleFamily.rigidCategoryLeftDualIso`. -/
@[instance_reducible]
def rigidCategory : RigidCategory C where
  rightDual X :=
    let D := hS.exists_iso_biproduct X
    let _ : Fintype D.choose := D.choose_spec.choose
    let f := D.choose_spec.choose_spec.choose
    { rightDual := ⨁ fun k ↦ (S (f k))ᘁ
      exact := exactPairingCongrLeft D.choose_spec.choose_spec.choose_spec.some }
  leftDual X :=
    let D := hS.exists_iso_biproduct X
    let _ : Fintype D.choose := D.choose_spec.choose
    let f := D.choose_spec.choose_spec.choose
    { leftDual := ⨁ fun k ↦ ᘁ(S (f k))
      exact := exactPairingCongrRight D.choose_spec.choose_spec.choose_spec.some }

/-- The right dual of a member `S i` in `TauCeti.IsSplitSimpleFamily.rigidCategory` is isomorphic to
the given right dual of `S i`. -/
def rigidCategoryRightDualIso (i : ι) : (hS.rigidCategory.rightDual (S i)).rightDual ≅ (S i)ᘁ :=
  rightDualIso (hS.rigidCategory.rightDual (S i)).exact HasRightDual.exact

/-- The isomorphism `TauCeti.IsSplitSimpleFamily.rigidCategoryRightDualIso` carries the evaluation
of the right dual in `TauCeti.IsSplitSimpleFamily.rigidCategory` to the given one. -/
@[reassoc]
theorem rigidCategoryRightDualIso_hom_whiskerRight_evaluation (i : ι) :
    (hS.rigidCategoryRightDualIso i).hom ▷ S i ≫ ε_ (S i) (S i)ᘁ =
      @ExactPairing.evaluation _ _ _ (S i) _ (hS.rigidCategory.rightDual (S i)).exact :=
  ExactPairing.rightDualIso_hom_whiskerRight_evaluation _ _

/-- The isomorphism `TauCeti.IsSplitSimpleFamily.rigidCategoryRightDualIso` carries the coevaluation
of the right dual in `TauCeti.IsSplitSimpleFamily.rigidCategory` to the given one. -/
@[reassoc]
theorem coevaluation_comp_whiskerLeft_rigidCategoryRightDualIso_hom (i : ι) :
    @ExactPairing.coevaluation _ _ _ (S i) _ (hS.rigidCategory.rightDual (S i)).exact ≫
      S i ◁ (hS.rigidCategoryRightDualIso i).hom = η_ (S i) (S i)ᘁ :=
  ExactPairing.coevaluation_comp_whiskerLeft_rightDualIso_hom _ _

/-- The left dual of a member `S i` in `TauCeti.IsSplitSimpleFamily.rigidCategory` is isomorphic to
the given left dual of `S i`. -/
def rigidCategoryLeftDualIso (i : ι) : (hS.rigidCategory.leftDual (S i)).leftDual ≅ ᘁ(S i) :=
  leftDualIso (hS.rigidCategory.leftDual (S i)).exact HasLeftDual.exact

/-- The isomorphism `TauCeti.IsSplitSimpleFamily.rigidCategoryLeftDualIso` carries the evaluation of
the left dual in `TauCeti.IsSplitSimpleFamily.rigidCategory` to the given one. -/
@[reassoc]
theorem whiskerLeft_rigidCategoryLeftDualIso_hom_evaluation (i : ι) :
    S i ◁ (hS.rigidCategoryLeftDualIso i).hom ≫ ε_ (ᘁ(S i)) (S i) =
      @ExactPairing.evaluation _ _ _ _ (S i) (hS.rigidCategory.leftDual (S i)).exact :=
  ExactPairing.whiskerLeft_leftDualIso_hom_evaluation _ _

/-- The isomorphism `TauCeti.IsSplitSimpleFamily.rigidCategoryLeftDualIso` carries the coevaluation
of the left dual in `TauCeti.IsSplitSimpleFamily.rigidCategory` to the given one. -/
@[reassoc]
theorem coevaluation_comp_rigidCategoryLeftDualIso_hom_whiskerRight (i : ι) :
    @ExactPairing.coevaluation _ _ _ _ (S i) (hS.rigidCategory.leftDual (S i)).exact ≫
      (hS.rigidCategoryLeftDualIso i).hom ▷ S i = η_ (ᘁ(S i)) (S i) :=
  ExactPairing.coevaluation_comp_leftDualIso_hom_whiskerRight _ _

end TauCeti.IsSplitSimpleFamily
