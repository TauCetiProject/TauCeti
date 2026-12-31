/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Ring.Subring.Units
public import TauCeti.Algebra.Group.PowerClassGroup.Basic
public import TauCeti.Algebra.Group.Units.Basic
public import TauCeti.FieldTheory.SquareClassGroup.Multiplicative

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.Data.ZMod.Two

/-!
# Square classes of real numbers

A nonzero real number is a square exactly when it is positive, so the square-class group of `ℝ`
has two elements: the trivial class and the class of `-1`.  This file records that description in
the form used to read signs off square-class invariants such as the discriminant of a quadratic
form.

## Main definitions

* `TauCeti.squareClassGroupRealEquiv`: the sign `ℝˣ ⧸ (ℝˣ)² ≃ ZMod 2` of a real square class, as a
  `ZMod 2`-linear equivalence.

## Main results

* `Units.isSquare_iff_pos`: a real unit is a square iff it is positive.
* `Units.squareClass_eq_zero_iff_pos`: a real unit has trivial square class iff it is positive.
* `Units.squareClass_eq_squareClass_neg_one_iff_neg`: a real unit has the square class of `-1`
  iff it is negative.
* `TauCeti.powMonoidHom_two_range_mk_eq_one_iff_pos_real`: a real unit has trivial class in
  `ℝˣ ⧸ (ℝˣ)²`, spelled through `powMonoidHom 2` as in `2`-descent, iff it is positive.
* `TauCeti.sum_squareClass_eq_ncard_nsmul`: the square classes of a finite family of real units
  add up to the number of negative members times the class of `-1`.
* `TauCeti.nsmul_squareClass_neg_one_eq_zero_iff_even`: `n • [-1]` vanishes in the real
  square-class group exactly when `n` is even.
* `TauCeti.eq_one_or_eq_squareClassHom_neg_one`: every real square class is either the trivial
  class or the class of `-1`, in multiplicative notation.
* `TauCeti.natCard_units_quotient_square_real`: the multiplicative real square-class group has two
  elements.
* `TauCeti.natCard_powerClassQuotient_real_two`: the same group, written as the power-class group
  `ℝˣ ⧸ (ℝˣ)²`, has two elements.
* `TauCeti.natCard_squareClassGroup_real` and `TauCeti.finrank_squareClassGroup_real`: the
  additive real square-class group has two elements, so it is a line over `ZMod 2`.
-/

public section

open TauCeti

namespace Units

/-- A real unit is a square exactly when it is positive. -/
@[simp]
theorem isSquare_iff_pos (u : ℝˣ) : IsSquare u ↔ 0 < (u : ℝ) := by
  rw [← Units.isSquare_coe_iff, Real.isSquare_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne h (Units.ne_zero u).symm, le_of_lt⟩

/-- The squares in the real unit group are exactly the positive units. -/
theorem square_eq_posSubgroup_real : Subgroup.square ℝˣ = Units.posSubgroup ℝ := by
  ext u
  rw [Subgroup.mem_square, Units.mem_posSubgroup, isSquare_iff_pos]

/-- A real unit has trivial square class exactly when it is positive.

This is not tagged `@[simp]` because `squareClass_eq_zero_iff` rewrites its left-hand side first;
`Units.isSquare_iff_pos` supplies the resulting simp-normal rule. -/
theorem squareClass_eq_zero_iff_pos (u : ℝˣ) : squareClass u = 0 ↔ 0 < (u : ℝ) := by
  rw [squareClass_eq_zero_iff, isSquare_iff_pos]

/-- A real unit has the square class of `-1` exactly when it is negative. -/
@[simp]
theorem squareClass_eq_squareClass_neg_one_iff_neg (u : ℝˣ) :
    squareClass u = squareClass (-1 : ℝˣ) ↔ (u : ℝ) < 0 := by
  rw [squareClass_eq_iff_isSquare_mul, ← Units.isSquare_coe_iff, Real.isSquare_iff]
  simp only [Units.val_neg, mul_neg, mul_one]
  constructor
  · exact fun h ↦ lt_of_le_of_ne (neg_nonneg.mp h) (Units.ne_zero u)
  · exact fun h ↦ neg_nonneg.mpr h.le

end Units

namespace TauCeti

/-- A real unit has trivial class in `ℝˣ ⧸ (ℝˣ)²`, with the squares written as the range of
`powMonoidHom 2`, exactly when it is positive. -/
theorem powMonoidHom_two_range_mk_eq_one_iff_pos_real (u : ℝˣ) :
    (u : ℝˣ ⧸ (powMonoidHom 2 : ℝˣ →* ℝˣ).range) = 1 ↔ 0 < (u : ℝ) := by
  rw [QuotientGroup.eq_one_iff, ← Units.isSquare_iff_pos]
  simp [IsSquare, sq, eq_comm]

/-- The `n`-th multiple of the square class of `-1` in the real square-class group vanishes
exactly when `n` is even. -/
@[simp]
theorem nsmul_squareClass_neg_one_eq_zero_iff_even (n : ℕ) :
    n • squareClass (-1 : ℝˣ) = 0 ↔ Even n := by
  rw [← squareClass_pow, Units.squareClass_eq_zero_iff_pos, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one]
  rcases n.even_or_odd with hn | hn
  · simp [hn, hn.neg_one_pow]
  · simp [hn.neg_one_pow, Nat.not_even_iff_odd.mpr hn]

/-- The square classes of a finite family of real units add up to the number of negative members
times the class of `-1`. -/
theorem sum_squareClass_eq_ncard_nsmul {ι : Type*} [Fintype ι] (w : ι → ℝˣ) :
    ∑ i, squareClass (w i) = {i | (w i : ℝ) < 0}.ncard • squareClass (-1 : ℝˣ) := by
  classical
  have hterm : ∀ i, squareClass (w i) =
      if (w i : ℝ) < 0 then squareClass (-1 : ℝˣ) else 0 := fun i ↦ by
    split_ifs with hi
    · exact (Units.squareClass_eq_squareClass_neg_one_iff_neg _).mpr hi
    · exact (Units.squareClass_eq_zero_iff_pos _).mpr
        (lt_of_le_of_ne (not_lt.mp hi) (Units.ne_zero (w i)).symm)
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, ← Set.ncard_coe_finset]
  simp

/-- Every real multiplicative square class is either trivial or the class of `-1`. -/
theorem eq_one_or_eq_squareClassHom_neg_one (x : ℝˣ ⧸ Subgroup.square ℝˣ) :
    x = 1 ∨ x = squareClassHom (-1 : ℝˣ) := by
  obtain ⟨u, rfl⟩ := squareClassHom_surjective x
  rcases lt_or_gt_of_ne (Units.ne_zero u) with hu | hu
  · exact Or.inr ((squareClassHom_eq_iff _ _).mpr
      ((Units.squareClass_eq_squareClass_neg_one_iff_neg u).mpr hu))
  · exact Or.inl ((squareClassHom_eq_one_iff u).mpr ((Units.isSquare_iff_pos u).mpr hu))

/-- The multiplicative real square-class group has exactly two elements, the trivial class and the
class of `-1`. -/
theorem natCard_units_quotient_square_real : Nat.card (ℝˣ ⧸ Subgroup.square ℝˣ) = 2 := by
  refine Nat.card_eq_two_iff.mpr ⟨1, squareClassHom (-1 : ℝˣ), ?_, ?_⟩
  · rw [ne_comm, Ne, squareClassHom_eq_one_iff, Units.isSquare_iff_pos]
    norm_num
  · exact Set.eq_univ_of_forall fun x ↦ by simpa using eq_one_or_eq_squareClassHom_neg_one x

/-- The group `ℝˣ ⧸ (ℝˣ)²` of real square classes, written as a power-class group, has two
elements. (They are the classes of `1` and `-1`, by `eq_one_or_eq_squareClassHom_neg_one`.) -/
theorem natCard_powerClassQuotient_real_two : Nat.card (powerClassQuotient ℝˣ 2) = 2 := by
  rw [powerClassQuotient, powerSubgroup_eq_range_powMonoidHom, ← square_eq_range_powMonoidHom]
  exact natCard_units_quotient_square_real

/-- The real square-class group has exactly two elements, the trivial class and the class of
`-1`. -/
@[simp]
theorem natCard_squareClassGroup_real : Nat.card (SquareClassGroup ℝ) = 2 := by
  rw [← natCard_multiplicativeSquareClassGroup]
  exact natCard_units_quotient_square_real

/-- The real square-class group is finite. -/
instance : Finite (SquareClassGroup ℝ) :=
  Nat.finite_of_card_ne_zero (natCard_squareClassGroup_real ▸ two_ne_zero)

/-- The real square-class group is a line over `ZMod 2`. -/
@[simp]
theorem finrank_squareClassGroup_real : Module.finrank (ZMod 2) (SquareClassGroup ℝ) = 1 := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := SquareClassGroup ℝ)
  rw [natCard_squareClassGroup_real, Nat.card_zmod] at h
  exact Nat.pow_right_injective le_rfl (h.symm.trans (pow_one 2).symm)

/-- The **sign of a real square class**: the `ZMod 2`-linear equivalence `ℝˣ ⧸ (ℝˣ)² ≃ ZMod 2`,
sending the class of a positive unit to `0` and the class of a negative unit to `1`
(`squareClassGroupRealEquiv_squareClass`). Both sides are lines over `ZMod 2`, so this is the only
such equivalence. -/
noncomputable def squareClassGroupRealEquiv : SquareClassGroup ℝ ≃ₗ[ZMod 2] ZMod 2 :=
  LinearEquiv.ofFinrankEq _ _ (by rw [finrank_squareClassGroup_real, Module.finrank_self])

/-- The sign of the square class of a real unit `u` is `0` if `u` is positive and `1` otherwise. -/
@[simp]
theorem squareClassGroupRealEquiv_squareClass (u : ℝˣ) :
    squareClassGroupRealEquiv (squareClass u) = if 0 < (u : ℝ) then 0 else 1 := by
  split_ifs with hu
  · rw [(Units.squareClass_eq_zero_iff_pos u).mpr hu, map_zero]
  · exact ZMod.ne_zero_iff_eq_one.mp <| by
      rwa [Ne, LinearEquiv.map_eq_zero_iff, Units.squareClass_eq_zero_iff_pos]

end TauCeti
