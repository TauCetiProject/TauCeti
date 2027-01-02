/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real powers and logarithms of functions of polynomial growth

Let `u` be a real function on a seminormed group with a positive lower bound and
`‖u x‖ ≤ K (1 + ‖x‖) ^ k`. Then `u ^ r` has polynomial growth for every real exponent `r`, and
`log u` grows at most like `(1 + ‖x‖) ^ k`.

## Main results

* `TauCeti.exists_norm_rpow_le_mul_one_add_norm_pow`: the bound for `u ^ r`.
* `TauCeti.norm_log_le_mul_one_add_norm_pow`: the bound for `log u`.
-/

public section

namespace TauCeti

variable {E : Type*} [SeminormedAddGroup E] {u : E → ℝ} {a K : ℝ} {k : ℕ}

/-- Real powers of a function of polynomial growth with a positive lower bound have polynomial
growth. -/
theorem exists_norm_rpow_le_mul_one_add_norm_pow (ha : 0 < a) (hau : ∀ x, a ≤ u x)
    (hK : ∀ x, ‖u x‖ ≤ K * (1 + ‖x‖) ^ k) (r : ℝ) :
    ∃ (C : ℝ) (m : ℕ), ∀ x, ‖u x ^ r‖ ≤ C * (1 + ‖x‖) ^ m := by
  refine ⟨a ^ r + (1 + K) ^ ⌈r⌉₊, k * ⌈r⌉₊, fun x ↦ ?_⟩
  have hux : 0 < u x := ha.trans_le (hau x)
  have hx1 : 1 ≤ (1 + ‖x‖) ^ k := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
  have hKx := hK x
  rw [Real.norm_of_nonneg hux.le] at hKx
  have hK0 : 0 ≤ K := by
    by_contra hK0
    nlinarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hux.le r), add_mul, pow_mul, ← mul_pow]
  rcases le_total r 0 with hr | hr
  · refine (Real.rpow_le_rpow_of_nonpos ha (hau x) hr).trans
      ((le_mul_of_one_le_right (Real.rpow_nonneg ha.le _) (one_le_pow₀ (n := ⌈r⌉₊) hx1)).trans ?_)
    exact le_add_of_nonneg_right (by positivity)
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    calc u x ^ r ≤ ((1 + K) * (1 + ‖x‖) ^ k) ^ r :=
          Real.rpow_le_rpow hux.le (by nlinarith) hr
      _ ≤ ((1 + K) * (1 + ‖x‖) ^ k) ^ (⌈r⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith) (Nat.le_ceil r)
      _ = _ := Real.rpow_natCast _ _


/-- The logarithm of a function with the lower bound `a > 0` and `‖u x‖ ≤ K (1 + ‖x‖) ^ k` is
bounded by `(|log a| + K) (1 + ‖x‖) ^ k`. -/
theorem norm_log_le_mul_one_add_norm_pow (ha : 0 < a) (hau : ∀ x, a ≤ u x)
    (hK : ∀ x, ‖u x‖ ≤ K * (1 + ‖x‖) ^ k) (x : E) :
    ‖Real.log (u x)‖ ≤ (|Real.log a| + K) * (1 + ‖x‖) ^ k := by
  have hpos : 0 < u x := ha.trans_le (hau x)
  have hux := hK x
  rw [Real.norm_of_nonneg hpos.le] at hux
  have h := le_mul_of_one_le_right (abs_nonneg (Real.log a))
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)) : 1 ≤ (1 + ‖x‖) ^ k)
  rw [add_mul, Real.norm_eq_abs, abs_le]
  constructor
  · linarith [Real.log_le_log ha (hau x), neg_abs_le (Real.log a)]
  · linarith [Real.log_le_self hpos.le, abs_nonneg (Real.log a)]

end TauCeti
