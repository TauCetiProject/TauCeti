/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.CategoryTheory.GradedObject.Twisted.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The 3-cocycles of a finite cyclic group

For `n ≠ 0` and a unit `ζ` with `ζ ^ n = 1`, the function `ω(a, b, c) = ζ ^ (a * ⌊(b + c) / n⌋)` of
representatives `0 ≤ a, b, c < n` is a normalized `3`-cocycle on `ZMod n`. The exponent is `a` if
adding `b` and `c` produces a carry, and `0` otherwise.

The product of the values `ω(a, j • a, a)` for `0 ≤ j < n` is `ζ ^ (a ^ 2)`. This product depends
only on the cohomology class.

## Main definitions

* `TauCeti.GradedObject.TwistingCocycle.cyclic`: the cocycle of `ζ`.

## Main results

* `TauCeti.GradedObject.TwistingCocycle.prod_range_cyclic_ω`: the product along the multiples
  of `a`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Example 2.6.4
-/

public section

namespace TauCeti.GradedObject.TwistingCocycle

variable {n : ℕ} [NeZero n]

/-- The carry of the sum of two representatives. -/
private theorem mul_carry_add_val (a b : ZMod n) :
    n * ((a.val + b.val) / n) + (a + b).val = a.val + b.val := by
  rw [ZMod.val_add, Nat.div_add_mod]

/-- The carry is a `2`-cocycle on `ZMod n` with values in the natural numbers. -/
private theorem carry_add_carry (a b c : ZMod n) :
    (b.val + c.val) / n + (a.val + (b + c).val) / n =
      (a.val + b.val) / n + ((a + b).val + c.val) / n := by
  have h₁ := mul_carry_add_val a b
  have h₂ := mul_carry_add_val (a + b) c
  have h₃ := mul_carry_add_val b c
  have h₄ := mul_carry_add_val a (b + c)
  rw [← add_assoc] at h₄
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_neZero n) ?_
  rw [mul_add, mul_add]
  lia

variable {R : Type*} [Monoid R]

/-- **The `3`-cocycle of a root of unity on a cyclic group**: for `ζ ^ n = 1`, the normalized
`3`-cocycle `ω(a, b, c) = ζ ^ (a * ⌊(b + c) / n⌋)` on `ZMod n`, for the representatives
`0 ≤ a, b, c < n`. -/
def cyclic (ζ : Rˣ) (hζ : ζ ^ n = 1) : TwistingCocycle (ZMod n) R where
  ω a b c := ζ ^ (a.val * ((b.val + c.val) / n))
  cocycle a b c d := by
    have h₁ := mul_carry_add_val a b
    have h₂ := carry_add_carry b c d
    -- The two exponents differ by a multiple of `n`.
    have h : (a + b).val * ((c.val + d.val) / n) + a.val * ((b.val + (c + d).val) / n) +
        n * ((a.val + b.val) / n * ((c.val + d.val) / n)) =
        b.val * ((c.val + d.val) / n) + a.val * (((b + c).val + d.val) / n) +
          a.val * ((b.val + c.val) / n) := by
      linear_combination ((c.val + d.val) / n) * h₁ + a.val * h₂
    rw [← pow_add, ← pow_add, ← pow_add, ← h, pow_add _ _ (n * _), pow_mul, hζ, one_pow, mul_one]
  ω_zero a c := by simp [Nat.div_eq_of_lt (ZMod.val_lt c)]

@[simp]
theorem cyclic_ω (ζ : Rˣ) (hζ : ζ ^ n = 1) (a b c : ZMod n) :
    (cyclic ζ hζ).ω a b c = ζ ^ (a.val * ((b.val + c.val) / n)) := (rfl)

/-- The product of the values of the cocycle of `ζ` along the multiples of `a` is
`ζ ^ (a ^ 2)`. -/
theorem prod_range_cyclic_ω {R : Type*} [CommMonoid R] (ζ : Rˣ) (hζ : ζ ^ n = 1) (a : ZMod n) :
    ∏ j ∈ Finset.range n, (cyclic ζ hζ).ω a (j • a) a = ζ ^ a.val ^ 2 := by
  -- The number of carries when `a` is added `n` times is `a`.
  have h (m : ℕ) : n * ∑ j ∈ Finset.range m, ((j • a).val + a.val) / n + (m • a).val =
      m * a.val := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := mul_carry_add_val (m • a) a
      rw [Finset.sum_range_succ, succ_nsmul, mul_add, add_mul, one_mul]
      lia
  have hn := h n
  rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, ZMod.val_zero, add_zero] at hn
  simp only [cyclic_ω, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  rw [Nat.eq_of_mul_eq_mul_left (Nat.pos_of_neZero n) hn, sq]

end TauCeti.GradedObject.TwistingCocycle
