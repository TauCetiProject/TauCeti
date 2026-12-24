/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.NoncommRing

/-!
# Inequalities in star-ordered rings

`StarOrderedRing.nonneg_of_mul_eq_one` shows that in a star-ordered ring a left inverse of a
nonnegative element is nonnegative, and `StarOrderedRing.posMulReflectLT` shows that
multiplication by a positive element reflects strict inequalities in a star-ordered field.

With a proper star, a right unit of `y` is a right unit of every `t` with `t⋆ t ≤ y⋆ y`
(`StarOrderedRing.mul_eq_self_of_star_mul_self_le`). The map
`z ↦ z - z e - e⋆ z + e⋆ z e`, which is `z ↦ (1 - e)⋆ z (1 - e)` written without a unit, is
additive and sends `s⋆ s` to `(s - s e)⋆ (s - s e)`, so it is monotone; it sends `y⋆ y` to `0` and
`t⋆ t` to `(t - t e)⋆ (t - t e)`.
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

/-- In a star-ordered ring with a proper star, a right unit `e` of `y` is a right unit of every `t`
with `t⋆ t ≤ y⋆ y`. -/
theorem StarOrderedRing.mul_eq_self_of_star_mul_self_le {R : Type*} [NonUnitalRing R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsProperStar R] {t y e : R}
    (h : star t * t ≤ star y * y) (hy : y * e = y) : t * e = t := by
  -- `Φ z = z - z e - e⋆ z + e⋆ z e` is nonnegative on sums of elements `s⋆ s`.
  have hΦ {p : R} (hp : p ∈ AddSubmonoid.closure (Set.range fun s : R ↦ star s * s)) :
      0 ≤ p - p * e - star e * p + star e * p * e := by
    induction hp using AddSubmonoid.closure_induction with
    | mem _ hx =>
      obtain ⟨s, rfl⟩ := hx
      convert star_mul_self_nonneg (s - s * e) using 1
      simp only [star_sub, star_mul]
      noncomm_ring
    | zero => simp
    | add p q _ _ hp hq =>
      convert add_nonneg hp hq using 1
      noncomm_ring
  obtain ⟨p, hp, hyp⟩ := (StarOrderedRing.le_iff _ _).mp h
  have hΦy : star y * y - star y * y * e - star e * (star y * y) + star e * (star y * y) * e =
      star (t - t * e) * (t - t * e) + (p - p * e - star e * p + star e * p * e) := by
    rw [hyp]
    simp only [star_sub, star_mul]
    noncomm_ring
  have hΦy0 :
      star y * y - star y * y * e - star e * (star y * y) + star e * (star y * y) * e = 0 := by
    have : star (y - y * e) * (y - y * e) = 0 := by rw [hy, sub_self, mul_zero]
    rw [← this]
    simp only [star_sub, star_mul]
    noncomm_ring
  have hle : star (t - t * e) * (t - t * e) ≤ 0 := by
    rw [← sub_nonneg, zero_sub, ← neg_eq_of_add_eq_zero_left (hΦy.symm.trans hΦy0), neg_neg]
    exact hΦ hp
  exact (sub_eq_zero.mp (star_mul_self_eq_zero.mp (le_antisymm hle (star_mul_self_nonneg _)))).symm
