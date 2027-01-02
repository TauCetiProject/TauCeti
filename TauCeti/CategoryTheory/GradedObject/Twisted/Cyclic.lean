/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.CategoryTheory.GradedObject.Twisted.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.ZMod.Carry

/-!
# The 3-cocycles of a finite cyclic group

Let `n > 0`. For a unit `ζ` with `ζ ^ n = 1`, the function `ω(a, b, c) = ζ ^ (a * ⌊(b + c) / n⌋)` of
representatives `0 ≤ a, b, c < n` is a normalized `3`-cocycle on `ZMod n`. The exponent is `a` if
adding `b` and `c` produces a carry, and `0` otherwise. The product of the values `ω(a, j • a, a)`
for `0 ≤ j < n` is `ζ ^ (a ^ 2)`. This product depends only on the cohomology class.

For `n = 0` every unit `ζ` is allowed. There are no carries, and the cocycle on `ZMod 0 = ℤ` is
trivial.

## Main definitions

* `Units.cyclicTwistingCocycle`: the cocycle of `ζ`.

## Main results

* `Units.prod_range_cyclicTwistingCocycle_ω`: for `n > 0`, the product along the multiples of `a`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Example 2.6.4
-/

public section

open TauCeti.GradedObject

namespace Units

variable {n : ℕ} {R : Type*} [Monoid R]

/-- **The `3`-cocycle of a root of unity on a cyclic group**: for `ζ ^ n = 1`, the normalized
`3`-cocycle `ω(a, b, c) = ζ ^ (a * ⌊(b + c) / n⌋)` on `ZMod n`, for the representatives
`0 ≤ a, b, c < n` if `n > 0`. For `n = 0` it is trivial. -/
def cyclicTwistingCocycle (ζ : Rˣ) (hζ : ζ ^ n = 1) : TwistingCocycle (ZMod n) R where
  ω a b c := ζ ^ (a.val * ((b.val + c.val) / n))
  cocycle a b c d := by
    obtain rfl | _ := eq_zero_or_neZero n
    · simp only [Nat.div_zero, mul_zero, pow_zero, mul_one]
    have h₁ := ZMod.mul_carry_add_val a b
    have h₂ := ZMod.carry_add_carry b c d
    -- The two exponents differ by a multiple of `n`.
    have h : (a + b).val * ((c.val + d.val) / n) + a.val * ((b.val + (c + d).val) / n) +
        n * ((a.val + b.val) / n * ((c.val + d.val) / n)) =
        b.val * ((c.val + d.val) / n) + a.val * (((b + c).val + d.val) / n) +
          a.val * ((b.val + c.val) / n) := by
      linear_combination ((c.val + d.val) / n) * h₁ + a.val * h₂
    simp only [← pow_add]
    rw [← h, pow_add _ _ (n * _), pow_mul, hζ, one_pow, mul_one]
  ω_zero a c := by
    obtain rfl | _ := eq_zero_or_neZero n
    · simp only [Nat.div_zero, mul_zero, pow_zero]
    · simp [Nat.div_eq_of_lt (ZMod.val_lt c)]

@[simp]
theorem cyclicTwistingCocycle_ω (ζ : Rˣ) (hζ : ζ ^ n = 1) (a b c : ZMod n) :
    (ζ.cyclicTwistingCocycle hζ).ω a b c = ζ ^ (a.val * ((b.val + c.val) / n)) := (rfl)

/-- For `n > 0` the product of the values of the cocycle of `ζ` along the multiples of `a` is
`ζ ^ (a ^ 2)`. -/
theorem prod_range_cyclicTwistingCocycle_ω [NeZero n] {R : Type*} [CommMonoid R]
    (ζ : Rˣ) (hζ : ζ ^ n = 1)
    (a : ZMod n) :
    ∏ j ∈ Finset.range n, (ζ.cyclicTwistingCocycle hζ).ω a (j • a) a = ζ ^ a.val ^ 2 := by
  -- The number of carries when `a` is added `n` times is `a`.
  have h (m : ℕ) : n * ∑ j ∈ Finset.range m, ((j • a).val + a.val) / n + (m • a).val =
      m * a.val := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := ZMod.mul_carry_add_val (m • a) a
      rw [Finset.sum_range_succ, succ_nsmul, mul_add, add_mul, one_mul]
      lia
  have hn := h n
  rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, ZMod.val_zero, add_zero] at hn
  simp only [cyclicTwistingCocycle_ω, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  rw [Nat.eq_of_mul_eq_mul_left (Nat.pos_of_neZero n) hn, sq]

end Units
