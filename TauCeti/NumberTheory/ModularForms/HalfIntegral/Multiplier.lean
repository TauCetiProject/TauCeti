/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Multiplier

/-!
# Odd powers of the theta automorphy factor

On `Γ₀(4)`, the square of the theta automorphy factor is
`χ₄(d) (cz + d)`.  This file records the odd-power form used by the
transformation law for a modular form of weight `k + 1/2`.
-/

public section

open Complex CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti

/-! ### The odd-power formula -/

/-! The square law already fixes the choice of square root.  Splitting an odd
power into an even part and one remaining factor gives the formula directly. -/
theorem thetaAutomorphy_odd_pow_of_mem_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4)
    (k : ℕ) (z : ℍ) :
    thetaAutomorphy γ z ^ (2 * k + 1) =
      (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) ^ k *
        ((γ 1 0 : ℂ) * z + γ 1 1) ^ k * thetaAutomorphy γ z := by
  rw [pow_add, pow_mul, thetaAutomorphy_sq_of_mem_Gamma0 hγ z, mul_pow]
  ring

end TauCeti
