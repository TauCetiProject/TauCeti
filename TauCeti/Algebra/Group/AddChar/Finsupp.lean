/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Additive characters on natural-number linear combinations

An additive character whose values on a family `a i` are the powers `u ^ n i` of one unit `u` takes
the value `u ^ (∑ᵢ νᵢ nᵢ)` at `∑ᵢ νᵢ aᵢ`.

## Main results

* `AddChar.map_linearCombination_eq_zpow`: the value of the character at `∑ᵢ νᵢ aᵢ`.
-/

public section

namespace AddChar

variable {ι A M : Type*} [AddCommMonoid A] [Monoid M]

/-- If `χ (a i) = u ^ n i` for every `i`, with a unit `u` and integers `n i`, then
`χ (∑ᵢ νᵢ aᵢ) = u ^ (∑ᵢ νᵢ nᵢ)`. -/
theorem map_linearCombination_eq_zpow {χ : AddChar A M} {a : ι → A} {n : ι → ℤ} {u : Mˣ}
    (h : ∀ i, χ (a i) = ↑(u ^ n i)) (ν : ι →₀ ℕ) :
    χ (Finsupp.linearCombination ℕ a ν) = ↑(u ^ Finsupp.linearCombination ℕ n ν) := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add ν ν' hν hν' =>
    rw [map_add, map_add_eq_mul, map_add, hν, hν', zpow_add, Units.val_mul]
  | single i m =>
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_nsmul_eq_pow, h,
      ← Units.val_pow_eq_pow_val, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]

end AddChar
