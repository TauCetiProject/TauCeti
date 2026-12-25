/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
public import TauCeti.CategoryTheory.Monoidal.Rigid.Biproduct

/-!
# Duals and split simple families

Let `S` be a split simple family of a monoidal `R`-linear category `C`. Every object of `C` is a
finite biproduct of members of `S`, so `C` is rigid as soon as every member has a right and a left
dual. A right dual of a member is again isomorphic to a member, because its endomorphisms have rank
one.

## Main definitions

* `TauCeti.IsSplitSimpleFamily.rigidCategory`: duals of the members give duals of all objects.

## Main results

* `TauCeti.IsSplitSimpleFamily.existsUnique_nonempty_iso_of_exactPairing`: a right dual of a member
  is isomorphic to exactly one member.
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
/-- Over a semiring with the strong rank condition, a right dual of a member of a split simple
family is isomorphic to exactly one member. -/
theorem existsUnique_nonempty_iso_of_exactPairing [MonoidalLinear R C] [StrongRankCondition R]
    (i : ι) (Y : C) [ExactPairing (S i) Y] : ∃! j, Nonempty (Y ≅ S j) := by
  -- `End Y ≃ Hom(Y, 𝟙 ⊗ Y) ≃ Hom(Y ⊗ S i, 𝟙) ≃ Hom(S i, S i ⊗ 𝟙) ≃ End (S i)`
  let e := (Linear.homCongr R (Iso.refl Y) (λ_ Y).symm).trans
    ((tensorRightHomLinearEquiv R Y (S i) Y (𝟙_ C)).symm.trans
      ((tensorLeftHomLinearEquiv R (S i) (S i) Y (𝟙_ C)).trans
        (Linear.homCongr R (Iso.refl (S i)) (ρ_ (S i)))))
  rw [← hS.finrank_end_eq_one_iff, e.finrank_eq, hS.finrank_hom_self]

/-- **A category with a split simple family is rigid** if every member of the family has a right and
a left dual. The right dual of `X` is the biproduct of the right duals of the members in a chosen
decomposition of `X` as a finite biproduct of members, and similarly for the left dual. -/
@[instance_reducible]
def rigidCategory [∀ i, HasRightDual (S i)] [∀ i, HasLeftDual (S i)] : RigidCategory C where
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

end TauCeti.IsSplitSimpleFamily
