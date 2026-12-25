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

With a proper star, a right unit `e` of `b` is a right unit of every `t` with `t⋆ t ≤ b`
(`StarOrderedRing.mul_eq_self_of_star_mul_self_le`). The map
`z ↦ z - z e - e⋆ z + e⋆ z e`, which is `z ↦ (1 - e)⋆ z (1 - e)` written without a unit, is
additive and sends `s⋆ s` to `(s - s e)⋆ (s - s e)`, so it is monotone; it sends `b` to `0` and
`t⋆ t` to `(t - t e)⋆ (t - t e)`. Taking stars, a left unit of `b` is a left unit of every `t`
with `t t⋆ ≤ b` (`StarOrderedRing.mul_eq_self_of_mul_star_self_le`).

So for an idempotent `q`, every `u` with `u⋆ u ≤ q` and `u u⋆ ≤ q` lies in the corner `q R q`
(`IsIdempotentElem.mul_mul_eq_self_of_le`), and `u u⋆ ≤ q` alone gives `u⋆ q u = u⋆ u`
(`IsIdempotentElem.star_mul_mul_eq_star_mul_self`). No partial isometry is needed: for a
partial isometry `u` these are statements about its initial and final projections.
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

/-- In a star-ordered ring with a proper star, a right unit `e` of `b` is a right unit of every `t`
with `t⋆ t ≤ b`. -/
theorem StarOrderedRing.mul_eq_self_of_star_mul_self_le {R : Type*} [NonUnitalRing R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsProperStar R] {t b e : R}
    (h : star t * t ≤ b) (hb : b * e = b) : t * e = t := by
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
  -- `b = t⋆ t + p` with `Φ p ≥ 0`, and `Φ b = 0` since `b e = b`.
  obtain ⟨p, hp, rfl⟩ := (StarOrderedRing.le_iff _ _).mp h
  have hΦb : star (t - t * e) * (t - t * e) + (p - p * e - star e * p + star e * p * e) = 0 := by
    have h0 : (star t * t + p) - (star t * t + p) * e - star e * (star t * t + p) +
        star e * ((star t * t + p) * e) = 0 := by
      rw [hb]
      abel
    rw [← h0]
    simp only [star_sub, star_mul]
    noncomm_ring
  have hle : star (t - t * e) * (t - t * e) ≤ 0 := by
    rw [← neg_eq_of_add_eq_zero_left hΦb, neg_nonpos]
    exact hΦ hp
  exact (sub_eq_zero.mp (star_mul_self_eq_zero.mp (le_antisymm hle (star_mul_self_nonneg _)))).symm

/-- In a star-ordered ring with a proper star, a left unit `e` of `b` is a left unit of every `t`
with `t t⋆ ≤ b`. -/
theorem StarOrderedRing.mul_eq_self_of_mul_star_self_le {R : Type*} [NonUnitalRing R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsProperStar R] {t b e : R}
    (h : t * star t ≤ b) (hb : e * b = b) : e * t = t := by
  have hb' : star b = b := (IsSelfAdjoint.of_nonneg ((mul_star_self_nonneg t).trans h)).star_eq
  have := StarOrderedRing.mul_eq_self_of_star_mul_self_le (t := star t) (b := b) (e := star e)
    (by rwa [star_star]) (by rw [← hb', ← star_mul, hb])
  rw [← star_mul] at this
  exact star_injective this

/-- In a star-ordered ring with a proper star, an element `u` with `u⋆ u ≤ q` and `u u⋆ ≤ q` for an
idempotent `q` lies in the corner `q R q`: `q * u * q = u`. -/
theorem IsIdempotentElem.mul_mul_eq_self_of_le {R : Type*} [NonUnitalRing R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [IsProperStar R] {u q : R} (hq : IsIdempotentElem q)
    (h₁ : star u * u ≤ q) (h₂ : u * star u ≤ q) : q * u * q = u := by
  rw [StarOrderedRing.mul_eq_self_of_mul_star_self_le h₂ hq.eq,
    StarOrderedRing.mul_eq_self_of_star_mul_self_le h₁ hq.eq]

/-- In a star-ordered ring with a proper star, compressing an idempotent `q` with `u u⋆ ≤ q` by
`u` gives `u⋆ u`: `star u * q * u = star u * u`. -/
theorem IsIdempotentElem.star_mul_mul_eq_star_mul_self {R : Type*} [NonUnitalRing R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsProperStar R] {u q : R}
    (hq : IsIdempotentElem q) (h : u * star u ≤ q) : star u * q * u = star u * u := by
  rw [mul_assoc, StarOrderedRing.mul_eq_self_of_mul_star_self_le h hq.eq]
