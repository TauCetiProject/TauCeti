/-
Copyright (c) 2026 The Tau Ceti contributors and Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup
public import TauCeti.Algebra.Lie.Graded.Completion

/-!
# Exponential coordinates on completed BCH groups

For a positively graded Lie algebra with compatible rational scalars, levelwise exponential and
logarithm identify `d.completedLie ℒ` with `d.completedBCHGroup ℒ` (`completedBCHExp`).

## Attribution

Adapted from `Mei/Algebra/Lie/BCH/Coordinates.lean`,
`Mei/Algebra/Lie/UniversalEnveloping/BCH/Basic.lean`, and
`Mei/Algebra/Lie/UniversalEnveloping/BCH/Completion.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0). Original copyright and author credit are
retained.
-/

public section

namespace TauCeti.PositiveDegrees

attribute [local instance 100] LieRing.ofAssociativeRing

variable {N R L : Type*} [AddCommMonoid N] [DecidableEq N] [CommRing R] [SMul ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  (d : PositiveDegrees N) (ℒ : N → Submodule R L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

local notation "π" => LieIdeal.completionProjection (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ)

/-- Assemble levelwise BCH logarithms of a completed BCH element into a completed Lie element. -/
private noncomputable def completedBCHLog (g : d.completedBCHGroup ℒ) : d.completedLie ℒ :=
  LieIdeal.completionMk (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ)
    (fun k => BCHGroup.log (L := d.truncatedLie ℒ k) (CompletedGroup.projection k g))
    (fun k => by
      rw [← truncationMap_eq_factor d ℒ (Nat.le_succ k)]
      exact (BCHGroup.log_truncationMap d ℒ (Nat.le_succ k)
        (CompletedGroup.projection (k + 1) g)).symm.trans
          (congrArg (BCHGroup.log (L := d.truncatedLie ℒ k))
            (BCHGroup.truncationMap_projection d ℒ (Nat.le_succ k) g)))

private theorem completionProjection_completedBCHLog (k : ℕ) (g : d.completedBCHGroup ℒ) :
    π k (completedBCHLog d ℒ g) =
      BCHGroup.log (L := d.truncatedLie ℒ k) (CompletedGroup.projection k g) := by
  rw [completedBCHLog, LieIdeal.completionProjection_completionMk]

/-- Levelwise exponential identifies the completed Lie algebra with the completed BCH group as
sets, with inverse given by levelwise logarithms. -/
noncomputable def completedBCHExp : d.completedLie ℒ ≃ d.completedBCHGroup ℒ where
  toFun x := ⟨fun k => BCHGroup.exp (π k x),
    (mem_completedGroup_iff _ _).mpr fun k l h => by
      rw [bchTower_map]
      exact (BCHGroup.truncationMap_exp d ℒ h (π l x)).trans <| congrArg BCHGroup.exp <| by
        rw [truncationMap_eq_factor d ℒ h]
        exact LieIdeal.factor_completionProjection (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ) h x⟩
  invFun := completedBCHLog d ℒ
  left_inv x := LieIdeal.completion_ext (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ) fun k => by
    rw [completionProjection_completedBCHLog, CompletedGroup.projection_apply]
    exact BCHGroup.log_exp (L := d.truncatedLie ℒ k) (π k x)
  right_inv g := CompletedGroup.ext fun k => by
    rw [CompletedGroup.projection_apply]
    exact (congrArg BCHGroup.exp (completionProjection_completedBCHLog d ℒ k g)).trans
      (BCHGroup.exp_log (L := d.truncatedLie ℒ k) (CompletedGroup.projection k g))

/-- The order-`k` projection of `completedBCHExp` is the BCH exponential of the order-`k` Lie
projection. -/
@[simp] theorem projection_completedBCHExp (k : ℕ) (x : d.completedLie ℒ) :
    CompletedGroup.projection k (d.completedBCHExp ℒ x) = BCHGroup.exp (π k x) := by
  rw [CompletedGroup.projection_apply]; rfl

/-- The order-`k` Lie projection of `(completedBCHExp).symm` is the BCH logarithm of the order-`k`
group projection. -/
@[simp] theorem completionProjection_completedBCHExp_symm (k : ℕ) (g : d.completedBCHGroup ℒ) :
    π k ((d.completedBCHExp ℒ).symm g) = BCHGroup.log (CompletedGroup.projection k g) :=
  completionProjection_completedBCHLog d ℒ k g

/-- Zero exponentiates to the identity of the completed BCH group. -/
@[simp] theorem completedBCHExp_zero : d.completedBCHExp ℒ 0 = 1 :=
  CompletedGroup.ext fun k => by
    rw [projection_completedBCHExp, map_zero, map_one]; exact BCHGroup.exp_zero

/-- Negation in the completed Lie algebra exponentiates to inversion in the completed BCH group. -/
@[simp] theorem completedBCHExp_neg (x : d.completedLie ℒ) :
    d.completedBCHExp ℒ (-x) = (d.completedBCHExp ℒ x)⁻¹ :=
  CompletedGroup.ext fun k => by
    rw [projection_completedBCHExp, map_neg, map_inv, projection_completedBCHExp]
    exact BCHGroup.exp_neg _

/-- Commuting completed Lie elements exponentiate additively. -/
theorem completedBCHExp_add_of_lie_eq_zero {x y : d.completedLie ℒ} (h : ⁅x, y⁆ = 0) :
    d.completedBCHExp ℒ (x + y) = d.completedBCHExp ℒ x * d.completedBCHExp ℒ y :=
  CompletedGroup.ext fun k => by
    rw [map_mul, projection_completedBCHExp, projection_completedBCHExp,
      projection_completedBCHExp, map_add]
    exact BCHGroup.exp_add_of_lie_eq_zero (by rw [← LieHom.map_lie, h, map_zero])

/-- Integer multiples of a completed Lie element exponentiate to integer powers. -/
@[simp] theorem completedBCHExp_zsmul (x : d.completedLie ℒ) (n : ℤ) :
    d.completedBCHExp ℒ (n • x) = d.completedBCHExp ℒ x ^ n :=
  CompletedGroup.ext fun k => by
    rw [map_zpow, projection_completedBCHExp, projection_completedBCHExp, map_zsmul]
    exact BCHGroup.exp_zsmul n (π k x)

/-- The identity of the completed BCH group has logarithmic coordinate zero. -/
@[simp] theorem completedBCHExp_symm_one : (d.completedBCHExp ℒ).symm 1 = 0 :=
  (d.completedBCHExp ℒ).injective (by simp)

/-- Inversion in the completed BCH group negates logarithmic coordinates. -/
@[simp] theorem completedBCHExp_symm_inv (g : d.completedBCHGroup ℒ) :
    (d.completedBCHExp ℒ).symm g⁻¹ = -(d.completedBCHExp ℒ).symm g :=
  (d.completedBCHExp ℒ).injective (by simp)

/-- On elements of `L`, `completedBCHExp` agrees with `expToCompletion`. -/
@[simp] theorem completedBCHExp_toCompletion (x : L) :
    d.completedBCHExp ℒ (LieIdeal.toCompletion (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ) x) =
      d.expToCompletion ℒ x :=
  CompletedGroup.ext fun k => by
    rw [projection_completedBCHExp, LieIdeal.completionProjection_toCompletion,
      projection_expToCompletion]

end TauCeti.PositiveDegrees
