/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Defs

/-!
# Strict order on star-ordered domains

`StarOrderedRing.isStrictOrderedRing_of_isDomain` uses `StarOrderedRing.induction_on`
to show that multiplication preserves strict inequalities. For fields,
`StarOrderedRing.posMulReflectLT` shows that multiplication also reflects strict inequalities.
-/

public section

/-- In a star-ordered integral domain, multiplication by a positive element is strictly
monotone. -/
theorem StarOrderedRing.isStrictOrderedRing_of_isDomain (R : Type*) [CommRing R] [IsDomain R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] : IsStrictOrderedRing R := by
  refine IsStrictOrderedRing.of_mul_pos fun a b ha hb ↦ ?_
  have hnonneg (c : R) (hc : 0 ≤ c) : 0 ≤ a * c := by
    induction hc using StarOrderedRing.induction_on with
    | star_mul_self x =>
      have heq : a * (star x * x) = star x * a * x := by ac_rfl
      rw [heq]
      exact star_left_conjugate_nonneg ha.le x
    | zero => rw [mul_zero]
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact add_nonneg hx hy
  exact lt_of_le_of_ne (hnonneg b hb.le) (mul_ne_zero ha.ne' hb.ne').symm

/-- In a star-ordered field, multiplication by a positive element reflects strict
inequalities. -/
theorem StarOrderedRing.posMulReflectLT (R : Type*) [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] : PosMulReflectLT R := by
  have := StarOrderedRing.isStrictOrderedRing_of_isDomain R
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
