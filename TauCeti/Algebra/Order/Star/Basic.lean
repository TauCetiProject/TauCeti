/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Inequalities in star-ordered rings

`StarOrderedRing.nonneg_of_mul_eq_one` shows that in a star-ordered ring a left inverse of a
nonnegative element is nonnegative, `StarOrderedRing.posMulReflectLT` shows that multiplication by
a positive element reflects strict inequalities in a star-ordered field, and
`Rat.cast_strictMono_of_starOrderedRing` (with its positivity corollary
`Rat.cast_pos_iff_of_starOrderedRing`) shows that the canonical cast `ℚ → K` into any star-ordered
division ring is strictly monotone.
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

/-- The canonical cast `ℚ → K` into any star-ordered division ring is strictly monotone. Unlike
`Rat.cast_strictMono`, the partial order on `K` need not be linear (for instance `K = ℂ` with
`ComplexOrder`). -/
theorem Rat.cast_strictMono_of_starOrderedRing {K : Type*} [DivisionRing K] [PartialOrder K]
    [StarRing K] [StarOrderedRing K] : StrictMono (Rat.cast : ℚ → K) := by
  have : CharZero K := ⟨(strictMono_nat_of_lt_succ fun n : ℕ ↦ by simp).injective⟩
  let f : ℚ →⋆ₙ+* K :=
    { toFun := Rat.cast
      map_zero' := Rat.cast_zero
      map_add' := Rat.cast_add
      map_mul' := Rat.cast_mul
      map_star' := fun r ↦ by simp [star_ratCast] }
  exact Monotone.strictMono_of_injective
    (fun _ _ h ↦ NonUnitalStarRingHom.map_le_map_of_map_star f h) Rat.cast_injective

/-- The canonical cast `ℚ → K` into any star-ordered division ring preserves and reflects
positivity. -/
theorem Rat.cast_pos_iff_of_starOrderedRing {K : Type*} [DivisionRing K] [PartialOrder K]
    [StarRing K] [StarOrderedRing K] (q : ℚ) : (0 : K) < (q : K) ↔ 0 < q := by
  simpa only [Rat.cast_zero] using
    (Rat.cast_strictMono_of_starOrderedRing (K := K)).lt_iff_lt (a := 0) (b := q)
