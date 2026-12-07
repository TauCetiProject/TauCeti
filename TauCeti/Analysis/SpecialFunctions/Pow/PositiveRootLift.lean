/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.NumberTheory.Niven

/-!
# The positive root lift of a real tuple

For `d : ℕ` and a real tuple `x : ι → ℝ`, the *positive root lift* `TauCeti.positiveRootLift d x`
is the tuple of real powers `x i ^ (1 / d)`. For `d ≠ 0` and `0 ≤ x i` its coordinate is the
unique nonnegative `d`-th root of `x i`, and it is positive when `x i` is; for `d = 0` it is the
junk value `1`. The lifts for `d` and `e * d` are coherent: for `e ≠ 0` and `0 ≤ x i`, the `e`-th
power of the coordinate of the lift for `e * d` is the coordinate of the lift for `d`. Such
coherent choices of roots turn equations with rational exponents in positive reals into equations
with integer exponents, as for the Nahm equations of a rational matrix. Root lifts of algebraic
numbers are algebraic.

## Main definitions

* `TauCeti.positiveRootLift d x`: the tuple of real powers `x i ^ (1 / d)`.

## Main results

* `TauCeti.positiveRootLift_pow`, `TauCeti.eq_positiveRootLift_iff`: for `d ≠ 0` the lift of a
  nonnegative coordinate is its unique nonnegative `d`-th root.
* `TauCeti.positiveRootLift_mul_pow`: for `e ≠ 0` and `0 ≤ x i`, the `e`-th power of the
  coordinate of the lift for `e * d` is the coordinate of the lift for `d`.
* `TauCeti.positiveRootLift_comp`: the lift commutes with reindexing the tuple.
* `TauCeti.isIntegral_positiveRootLift`: if `x i` is algebraic over `ℚ`, so is every
  `positiveRootLift d x i`.
-/

public section

namespace TauCeti

variable {ι κ : Type*}

/-- The *positive root lift* of a real tuple `x` with respect to `d : ℕ`: the tuple of real powers
`x i ^ (1 / d)`. For `d ≠ 0` and `0 ≤ x i` its coordinate is the unique nonnegative `d`-th root of
`x i` (`TauCeti.eq_positiveRootLift_iff`), positive when `x i` is; for `d = 0` it is the junk
value `1`. -/
noncomputable def positiveRootLift (d : ℕ) (x : ι → ℝ) (i : ι) : ℝ :=
  x i ^ (d⁻¹ : ℝ)

theorem positiveRootLift_apply (d : ℕ) (x : ι → ℝ) (i : ι) :
    positiveRootLift d x i = x i ^ (d⁻¹ : ℝ) :=
  (rfl)

variable {d e : ℕ} {x : ι → ℝ} {i : ι}

theorem positiveRootLift_nonneg (hx : 0 ≤ x i) : 0 ≤ positiveRootLift d x i :=
  Real.rpow_nonneg hx _

theorem positiveRootLift_pos (hx : 0 < x i) : 0 < positiveRootLift d x i :=
  Real.rpow_pos_of_pos hx _

/-- For `d ≠ 0`, the `d`-th power of the positive root lift of a nonnegative coordinate is that
coordinate. -/
@[simp]
theorem positiveRootLift_pow (hd : d ≠ 0) (hx : 0 ≤ x i) : positiveRootLift d x i ^ d = x i :=
  Real.rpow_inv_natCast_pow hx hd

/-- **Uniqueness of the positive root lift.** For `d ≠ 0`, the positive root lift of a nonnegative
coordinate is its only nonnegative `d`-th root. -/
theorem eq_positiveRootLift_iff (hd : d ≠ 0) (hx : 0 ≤ x i) {y : ℝ} (hy : 0 ≤ y) :
    y = positiveRootLift d x i ↔ y ^ d = x i := by
  rw [positiveRootLift_apply, Real.eq_rpow_inv hy hx (Nat.cast_ne_zero.2 hd), Real.rpow_natCast]

@[simp]
theorem positiveRootLift_zero_left (x : ι → ℝ) : positiveRootLift 0 x = 1 := by
  ext i
  simp [positiveRootLift_apply]

@[simp]
theorem positiveRootLift_one_left (x : ι → ℝ) : positiveRootLift 1 x = x := by
  ext i
  simp [positiveRootLift_apply]

/-- For `d ≠ 0` the positive root lift of the zero tuple is zero. -/
@[simp]
theorem positiveRootLift_zero_right (hd : d ≠ 0) : positiveRootLift d (0 : ι → ℝ) = 0 := by
  ext i
  simp [positiveRootLift_apply, hd]

/-- The positive root lift commutes with reindexing the tuple. -/
@[simp]
theorem positiveRootLift_comp (d : ℕ) (x : ι → ℝ) (f : κ → ι) :
    positiveRootLift d (x ∘ f) = positiveRootLift d x ∘ f :=
  (rfl)

/-- **Compatibility with multiplying the denominator.** For `e ≠ 0`, the `e`-th power of the
positive root lift for `e * d` of a nonnegative coordinate is its positive root lift for `d`. So
the positive root lifts for `d` and `e * d` are coherent choices of roots. -/
@[simp]
theorem positiveRootLift_mul_pow (he : e ≠ 0) (hx : 0 ≤ x i) :
    positiveRootLift (e * d) x i ^ e = positiveRootLift d x i := by
  rw [positiveRootLift_apply, positiveRootLift_apply, ← Real.rpow_mul_natCast hx]
  congr 1
  simp [he]

/-- **Root lifts of algebraic numbers are algebraic.** If `x i` is algebraic over `ℚ`, then so is
`positiveRootLift d x i`, for every `d`. -/
theorem isIntegral_positiveRootLift (hx : IsIntegral ℚ (x i)) (d : ℕ) :
    IsIntegral ℚ (positiveRootLift d x i) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simpa using isIntegral_one
  -- A nonnegative algebraic `t` has an algebraic root `t ^ (1 / d)`, whose `d`-th power is `t`.
  have key {t : ℝ} (ht : 0 ≤ t) (htI : IsIntegral ℚ t) : IsIntegral ℚ (t ^ ((d : ℝ)⁻¹)) :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hd) (by rwa [Real.rpow_inv_natCast_pow ht hd])
  rw [positiveRootLift_apply]
  rcases le_or_gt 0 (x i) with h0 | h0
  · exact key h0 hx
  -- For `x i < 0` the real power is `(-x i) ^ (1 / d) * cos (π / d)`, and `cos (π / d)` is
  -- algebraic.
  have hcos : IsIntegral ℚ (Real.cos ((d : ℝ)⁻¹ * Real.pi)) := by
    have h := Real.isAlgebraic_cos_rat_mul_pi ((d : ℚ)⁻¹)
    rw [Rat.cast_inv, Rat.cast_natCast] at h
    exact (h.extendScalars (S := ℚ) (algebraMap ℤ ℚ).injective_int).isIntegral
  rw [Real.rpow_def_of_neg h0, ← Real.log_neg_eq_log, ← Real.rpow_def_of_pos (neg_pos.2 h0)]
  exact (key (neg_nonneg.2 h0.le) hx.neg).mul hcos

end TauCeti
