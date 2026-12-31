/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Weight

/-!
# Real powers of weights of finitely supported exponents

For a positive real base, raising the base to the weight of an exponent vector yields the
product obtained by using the corresponding base power at each coordinate. This expresses
monomial weights as products of variable radii.
-/

public section

namespace Finsupp

/-- The product of the radii of a monomial is the base raised to its weight when each radius
is obtained by raising the positive base to the weight of the corresponding variable. -/
theorem prod_rpow_eq_rpow_weight {σ : Type*} (α : σ →₀ ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (c : σ → ℝ) : α.prod (fun i n ↦ (ρ ^ c i) ^ n) = ρ ^ weight c α := by
  rw [weight_apply, Finsupp.sum, Finsupp.prod, Real.rpow_sum_of_pos hρ]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Real.rpow_mul_natCast hρ.le, nsmul_eq_mul, mul_comm]

end Finsupp
