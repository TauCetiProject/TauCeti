/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Units
public import TauCeti.GroupTheory.Index.Indicator
public import TauCeti.LinearAlgebra.Orientation.Line
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# The orientation character of linear automorphisms

The sign of the determinant is a character with values in the units of the integers.
It describes the action on the orientation line with arbitrary coefficients, without choosing
a basis or an orientation. In particular, one can read the integral action of a group on
the orientation line of a real determinant line by composing with this character.
-/

public section

open Module TauCeti

namespace LinearEquiv

section CommRing

variable {K V : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

variable (K V) in
/-- The sign of the determinant as a character on the group of linear automorphisms. -/
noncomputable def orientationCharacter : (V ≃ₗ[K] V) →* ℤˣ :=
  ((Units.posSubgroup K).signIndicatorHom (by rw [Units.index_posSubgroup])).comp
    LinearEquiv.det

/-- The orientation character is the sign indicator of the positive units evaluated at
the determinant. -/
theorem orientationCharacter_apply (e : V ≃ₗ[K] V) :
    orientationCharacter K V e = (Units.posSubgroup K).signIndicator (LinearEquiv.det e) := by
  rw [orientationCharacter, MonoidHom.comp_apply, Subgroup.signIndicatorHom_apply]

@[simp]
theorem orientationCharacter_eq_one_iff (e : V ≃ₗ[K] V) :
    orientationCharacter K V e = 1 ↔ 0 < LinearMap.det e.toLinearMap := by
  rw [orientationCharacter_apply, Subgroup.signIndicator_eq_one_iff, Units.mem_posSubgroup,
    coe_det]

@[simp]
theorem orientationCharacter_eq_neg_one_iff (e : V ≃ₗ[K] V) :
    orientationCharacter K V e = -1 ↔ LinearMap.det e.toLinearMap < 0 := by
  rw [orientationCharacter_apply, Subgroup.signIndicator_eq_neg_one_iff, Units.mem_posSubgroup,
    not_lt, (LinearEquiv.det e).ne_zero.le_iff_lt, coe_det]

end CommRing

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- Transport of the orientation line by an automorphism is multiplication by its
orientation character, over any coefficient ring. -/
theorem orientationLineCongr_apply_eq_orientationCharacter_smul (e : V ≃ₗ[K] V)
    {ι R : Type*} [Fintype ι] [Ring R] (hι : Fintype.card ι = finrank K V)
    (x : orientationLine R K V ι) :
    e.orientationLineCongr R x = (orientationCharacter K V e : ℤ) • x := by
  apply Subtype.ext
  funext o
  rw [orientationLineCongr_apply, Orientation.map_eq_det_inv_smul_of_card_eq_finrank _ _ hι,
    det_symm, map_inv, inv_inv]
  rcases lt_or_gt_of_ne (LinearEquiv.det e).ne_zero with h | h
  · rw [Module.Ray.units_smul_of_neg _ h, orientationLine_apply_neg,
      (orientationCharacter_eq_neg_one_iff e).mpr (by rwa [← coe_det])]
    simp
  · rw [Module.Ray.units_smul_of_pos _ h,
      (orientationCharacter_eq_one_iff e).mpr (by rwa [← coe_det])]
    simp

end LinearEquiv

/-- Every representation of a group of odd order acts trivially on the orientation line
over any coefficient ring. -/
theorem MonoidHom.orientationLineCongr_apply_of_odd {G K V ι R : Type*} [Group G] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V] [Module K V] [Fintype ι] [Ring R]
    (τ : G →* (V ≃ₗ[K] V)) (hG : Odd (Nat.card G)) (hι : Fintype.card ι = finrank K V)
    (g : G) (x : orientationLine R K V ι) :
    (τ g).orientationLineCongr R x = x := by
  have := hG.coprime_two_left.subsingleton_monoidHom Int.units_sq
  have he : (LinearEquiv.orientationCharacter K V).comp τ = 1 := Subsingleton.elim _ _
  rw [LinearEquiv.orientationLineCongr_apply_eq_orientationCharacter_smul _ hι,
    ← MonoidHom.comp_apply, he]
  simp
