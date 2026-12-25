/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Ring.Star

/-!
# Inequalities in star-ordered rings

`StarOrderedRing.nonneg_of_mul_eq_one` shows that in a star-ordered ring a left inverse of a
nonnegative element is nonnegative, and `StarOrderedRing.posMulReflectLT` shows that
multiplication by a positive element reflects strict inequalities in a star-ordered field.
-/

public section

/-- In a star-ordered ring, a left inverse `b` of a nonnegative element `a`, `b * a = 1`, is
nonnegative: `b * a * star b = star b` is nonnegative. -/
theorem StarOrderedRing.nonneg_of_mul_eq_one {R : Type*} [Semiring R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] {a b : R} (ha : 0 ≤ a) (h : b * a = 1) : 0 ≤ b := by
  have := star_right_conjugate_nonneg ha b
  rwa [h, one_mul, star_nonneg_iff] at this

/-- In a star-ordered field, multiplication by a positive element reflects strict
inequalities. -/
theorem StarOrderedRing.posMulReflectLT (R : Type*) [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] : PosMulReflectLT R := by
  apply posMulReflectLE_iff_posMulReflectLT.mp
  refine { elim := ?_ }
  intro a b c h
  have ha : 0 < (a : R) := a.property
  have hstar : star (a : R) = a := (IsSelfAdjoint.of_nonneg ha.le).star_eq
  have hinv : 0 ≤ (a : R)⁻¹ := by
    have h := star_left_conjugate_nonneg ha.le (a : R)⁻¹
    simpa only [star_inv₀, hstar, inv_mul_cancel₀ ha.ne', one_mul] using h
  have hcancel := mul_le_mul_of_nonneg_left h hinv
  simpa only [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] using hcancel
