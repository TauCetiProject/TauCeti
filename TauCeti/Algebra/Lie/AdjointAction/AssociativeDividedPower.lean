/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import TauCeti.RingTheory.DividedPowers.Associative

/-!
# Divided powers of inner derivations

Let `A` be an associative algebra over `ℚ`, bracketed by its commutator. The adjoint action of `a`
is the difference of the commuting operators of left and right multiplication by `a`, so its divided
powers are given by the signed sums of the products `a⁽ⁱ⁾ u a⁽ʲ⁾`.

## Main results

* `TauCeti.Associative.dividedPower_ad_apply`.
-/

public section

open LieAlgebra Finset

namespace TauCeti.Associative

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- **The divided powers of an inner derivation**:
`(ad a)⁽ⁿ⁾ u = ∑_{i + j = n} (-1)ʲ a⁽ⁱ⁾ u a⁽ʲ⁾`. -/
theorem dividedPower_ad_apply (a u : A) (n : ℕ) :
    dividedPower n (ad ℚ A a) u =
      ∑ p ∈ antidiagonal n, (-1 : ℤ) ^ p.2 • (dividedPower p.1 a * u * dividedPower p.2 a) := by
  have hl (k : ℕ) : dividedPower k (LinearMap.mulLeft ℚ a) =
      LinearMap.mulLeft ℚ (dividedPower k a) := by
    ext; simp [dividedPower_def, LinearMap.pow_mulLeft]
  have hr (k : ℕ) : dividedPower k (LinearMap.mulRight ℚ a) =
      LinearMap.mulRight ℚ (dividedPower k a) := by
    ext; simp [dividedPower_def, LinearMap.pow_mulRight]
  rw [ad_eq_lmul_left_sub_lmul_right, Pi.sub_apply,
    dividedPower_sub (LinearMap.commute_mulLeft_right a a), LinearMap.sum_apply]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [hl, hr, ← Int.cast_smul_eq_zsmul ℚ]
  simp [mul_assoc]

end TauCeti.Associative
