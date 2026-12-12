/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuantumTorus.Bar
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.ReduceModChar

/-!
# An order-three quantum parameter without a bar over 𝔽₇

The parameter `u = 2` has order three in `𝔽₇`, and its three exchange factors
multiply to `1 + X^3`. For a
form taking the values `1` and `-1` on a pair and its reversal, a bar would require
a scalar endomorphism sending `2` to `4`. Every ring endomorphism fixes `2 = 1 + 1`.
-/

public section

namespace TauCeti.Examples.BarZModSeven

/-- The unit `2` in `ZMod 7`. -/
def parameter : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by decide)

/-- The unit `2` has multiplicative order three in `ZMod 7`. -/
theorem orderOf_parameter : orderOf parameter = 3 := by
  rw [orderOf_eq_iff (by decide)]
  constructor
  · apply Units.ext
    decide
  · intro m hm0 hm3 hm
    have h := congrArg Units.val hm
    interval_cases m <;> exact absurd h (by decide)

/-- Over `ZMod 7`, the factors `1 + 2 * X`, `1 + X`, and `1 + 4 * X` multiply to `1 + X^3`. -/
theorem one_add_two_mul_X_mul_one_add_X_mul_one_add_four_mul_X :
    ((1 + 2 * Polynomial.X) * (1 + Polynomial.X) * (1 + 4 * Polynomial.X) :
      Polynomial (ZMod 7)) = 1 + Polynomial.X ^ 3 := by
  ring_nf
  reduce_mod_char

/-- No scalar endomorphism supplies the bar condition for the order-three parameter
when the form has `Λ a b = 1` and `Λ b a = -1`. -/
theorem not_exists_barCondition {L : Type*} [AddCommGroup L]
    (Λ : LinearMap.BilinForm ℤ L) {a b : L} (hab : Λ a b = 1) (hba : Λ b a = -1) :
    ¬ ∃ σ : ZMod 7 →+* ZMod 7, QuantumTorus.BarCondition σ parameter Λ := by
  rintro ⟨σ, hσ⟩
  have h := hσ a b
  rw [hab, hba, zpow_one, zpow_neg_one] at h
  have hval : (parameter : ZMod 7) = 2 := by simp [parameter, ZMod.coe_unitOfCoprime]
  have hinv : ((parameter⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 4 := by
    have hmul : (parameter : ZMod 7) * 4 = 1 := by rw [hval]; decide
    calc
      ((parameter⁻¹ : (ZMod 7)ˣ) : ZMod 7) = ↑parameter⁻¹ * (↑parameter * 4) := by
        rw [hmul, mul_one]
      _ = 4 := by simp [← mul_assoc]
  have h2 : (2 : ZMod 7) = 1 + 1 := rfl
  rw [hinv, hval, h2, map_add, map_one] at h
  exact absurd h (by decide)

end TauCeti.Examples.BarZModSeven
