/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Tactic.Abel

/-!
# Power-difference bound for nonarchimedean submultiplicative functions

For any nonarchimedean, nonnegative, submultiplicative function `f : R → Γ` vanishing at zero
(such as a valuation or a nonarchimedean ring seminorm), the identity
`x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y` (which needs no
commutativity) gives

`f (x ^ n - y ^ n) ≤ f (x - y) * c ^ (n - 1)`

whenever `f x ≤ c` and `f y ≤ c`.

## Main results

* `IsNonarchimedean.apply_pow_sub_pow_le`: the power-difference estimate above.
-/

public section

namespace IsNonarchimedean

variable {R Γ : Type*} [Ring R] [CommMonoidWithZero Γ] [LinearOrder Γ]
  [ZeroLEOneClass Γ] [PosMulMono Γ] [MulPosMono Γ] {f : R → Γ}

/-- If `f` is nonarchimedean, nonnegative, submultiplicative, and vanishes at `0`, then
`f (x ^ n - y ^ n) ≤ f (x - y) * c ^ (n - 1)` whenever `f x ≤ c` and `f y ≤ c`. -/
theorem apply_pow_sub_pow_le (hf0 : f 0 = 0) (hf_nn : ∀ a, 0 ≤ f a)
    (hf_mul : ∀ a b, f (a * b) ≤ f a * f b) (hf_na : IsNonarchimedean f)
    {x y : R} {c : Γ} (hx : f x ≤ c) (hy : f y ≤ c) (n : ℕ) :
    f (x ^ n - y ^ n) ≤ f (x - y) * c ^ (n - 1) := by
  have hc : 0 ≤ c := (hf_nn x).trans hx
  have hpow (a : R) (k : ℕ) : f (a ^ (k + 1)) ≤ f a ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ a (k + 1), pow_succ (f a) (k + 1)]
      exact (hf_mul _ _).trans
        (mul_le_mul ih le_rfl (hf_nn a) (pow_nonneg (hf_nn a) _))
  induction n with
  | zero => simpa [hf0] using hf_nn (x - y)
  | succ n ih =>
    rcases n with _ | n
    · simp
    simp only [Nat.add_sub_cancel] at ih ⊢
    -- `x ^ (n + 2) - y ^ (n + 2) = x ^ (n + 1) * (x - y) + (x ^ (n + 1) - y ^ (n + 1)) * y`
    -- holds without `x` and `y` commuting.
    have heq : x ^ (n + 2) - y ^ (n + 2) =
        x ^ (n + 1) * (x - y) + (x ^ (n + 1) - y ^ (n + 1)) * y := by
      rw [pow_succ x (n + 1), pow_succ y (n + 1), mul_sub, sub_mul]
      abel
    rw [heq]
    refine (hf_na _ _).trans (max_le ?_ ?_)
    · calc
        f (x ^ (n + 1) * (x - y)) ≤ f (x ^ (n + 1)) * f (x - y) := hf_mul _ _
        _ ≤ f x ^ (n + 1) * f (x - y) :=
          mul_le_mul_of_nonneg_right (hpow x n) (hf_nn _)
        _ ≤ c ^ (n + 1) * f (x - y) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hf_nn x) hx _) (hf_nn _)
        _ = f (x - y) * c ^ (n + 1) := mul_comm _ _
    · calc
        f ((x ^ (n + 1) - y ^ (n + 1)) * y) ≤ f (x ^ (n + 1) - y ^ (n + 1)) * f y :=
          hf_mul _ _
        _ ≤ (f (x - y) * c ^ n) * c :=
          mul_le_mul ih hy (hf_nn _) (mul_nonneg (hf_nn _) (pow_nonneg hc _))
        _ = f (x - y) * c ^ (n + 1) := by rw [pow_succ, mul_assoc]

end IsNonarchimedean
