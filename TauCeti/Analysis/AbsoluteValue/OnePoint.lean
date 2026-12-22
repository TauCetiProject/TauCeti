/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local approximation to a point at infinity

For a real-valued absolute value, the local factor in Roth's inequality measures closeness
to a finite target by the truncated distance and closeness to infinity by the reciprocal
of the local height. We allow values in any linearly ordered field.

The change of variable `x ↦ (x - c)⁻¹` sends infinity to zero. If the target differs from
the pole, the new truncated distance is bounded by a fixed multiple of the original factor.
This allows one to use a single change of variable for finitely many targets.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, §6.2, (6.2.5).
-/

public section

open scoped OnePoint

namespace AbsoluteValue

variable {R S : Type*} [Field S] [LinearOrder S]

section Ring

variable [Ring R] (w : AbsoluteValue R S)

/-- The local approximation factor at a target on the projective line. At infinity the
reciprocal is taken after the maximum, giving factor `1` even at `x = 0`. -/
def onePointApprox (x : R) (t : OnePoint R) : S :=
  t.elim (max 1 (w x))⁻¹ fun a ↦ min 1 (w (x - a))

@[simp]
theorem onePointApprox_infty (x : R) :
    w.onePointApprox x ∞ = (max 1 (w x))⁻¹ :=
  (rfl)

@[simp]
theorem onePointApprox_coe (x a : R) :
    w.onePointApprox x a = min 1 (w (x - a)) :=
  (rfl)

variable [IsStrictOrderedRing S]

theorem onePointApprox_nonneg (x : R) (t : OnePoint R) : 0 ≤ w.onePointApprox x t := by
  cases t using OnePoint.rec
  · rw [onePointApprox_infty]
    positivity
  · exact le_min zero_le_one (w.nonneg _)

theorem onePointApprox_le_one (x : R) (t : OnePoint R) : w.onePointApprox x t ≤ 1 := by
  cases t using OnePoint.rec
  · exact inv_le_one_of_one_le₀ (le_max_left _ _)
  · exact min_le_left _ _

@[simp]
theorem onePointApprox_pos_iff (x : R) (t : OnePoint R) :
    0 < w.onePointApprox x t ↔ (x : OnePoint R) ≠ t := by
  cases t using OnePoint.rec
  · simp [lt_max_iff]
  · simp [lt_min_iff, sub_ne_zero]

@[simp]
theorem onePointApprox_eq_zero_iff (x : R) (t : OnePoint R) :
    w.onePointApprox x t = 0 ↔ (x : OnePoint R) = t := by
  rw [← not_iff_not, ← ne_eq, ← (w.onePointApprox_nonneg x t).lt_iff_ne', w.onePointApprox_pos_iff]

end Ring

variable [DivisionRing R] [IsStrictOrderedRing S] (w : AbsoluteValue R S)

/-- Inverting both arguments increases the truncated distance by at most a factor
depending on the nonzero target. The bound also holds at `x = 0` with total inversion. -/
theorem min_one_apply_inv_sub_inv_le (x : R) {y : R} (hy : y ≠ 0) :
    min 1 (w (x⁻¹ - y⁻¹)) ≤ max 1 ((1 + w y) / w y ^ 2) * min 1 (w (x - y)) := by
  have hd := w.pos hy
  set u := min 1 (w (x⁻¹ - y⁻¹))
  have hu : 0 ≤ u := le_min zero_le_one (w.nonneg _)
  have hu₁ : u ≤ 1 := min_le_left _ _
  -- Clearing both denominators gives a bound valid even at the pole.
  have hxy : u * w x * w y ≤ w (x - y) := by
    by_cases hx : x = 0
    · simp [hx]
    calc
      _ ≤ w (x⁻¹ - y⁻¹) * w x * w y := by gcongr; exact min_le_right _ _
      _ = w (x - y) := by
        rw [inv_sub_inv' hx hy, map_mul, map_mul, map_inv₀, map_inv₀, w.map_sub y x]
        have := w.pos hx
        field_simp
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
  refine le_min (hu₁.trans (le_max_left _ _)) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (w.nonneg (x - y)))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have htri : w y ≤ w x + w (x - y) := by
    linarith [w.le_sub y x, w.map_sub y x]
  calc
    _ = u * w y * w y := by ring
    _ ≤ u * (w x + w (x - y)) * w y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri hu) hd.le
    _ = u * w x * w y + u * (w (x - y) * w y) := by ring
    _ ≤ w (x - y) + 1 * (w (x - y) * w y) := by gcongr
    _ = _ := by ring

/-- The local distortion bound for translation followed by inversion. A finite target
`a` becomes `(a - c)⁻¹`, and infinity becomes zero. The constant is uniform in `x`. -/
theorem exists_pos_forall_min_one_apply_sub_le_onePointApprox {t : OnePoint R} {c : R}
    (hc : (c : OnePoint R) ≠ t) :
    ∃ C : S, 0 < C ∧ ∀ x : R,
      min 1 (w ((x - c)⁻¹ - t.elim 0 (fun a ↦ (a - c)⁻¹))) ≤ C * w.onePointApprox x t := by
  cases t using OnePoint.rec with
  | coe a =>
    have ha : a - c ≠ 0 := sub_ne_zero.mpr (fun h ↦ hc (by rw [h]))
    refine ⟨max 1 ((1 + w (a - c)) / w (a - c) ^ 2), by positivity, fun x ↦ ?_⟩
    simpa only [OnePoint.elim_some, onePointApprox_coe, sub_sub_sub_cancel_right] using
      w.min_one_apply_inv_sub_inv_le (x - c) ha
  | infty =>
    have hc₀ := w.nonneg c
    refine ⟨1 + w c, by positivity, fun x ↦ ?_⟩
    rw [OnePoint.elim_infty, sub_zero, onePointApprox_infty, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    set u := min 1 (w ((x - c)⁻¹))
    have hu : 0 ≤ u := le_min zero_le_one (w.nonneg _)
    have hu₁ : u ≤ 1 := min_le_left _ _
    have h : u * w (x - c) ≤ 1 := by
      calc
        _ ≤ w ((x - c)⁻¹) * w (x - c) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (w.nonneg _)
        _ ≤ 1 := by rw [map_inv₀]; exact inv_mul_le_one
    rw [mul_max_of_nonneg _ _ hu, mul_one]
    refine max_le (by linarith) ?_
    calc
      _ ≤ u * (w (x - c) + w c) := mul_le_mul_of_nonneg_left
        (sub_le_iff_le_add.mp (w.le_sub x c)) hu
      _ ≤ 1 + w c := by rw [mul_add]; exact add_le_add h (mul_le_of_le_one_left hc₀ hu₁)

end AbsoluteValue
