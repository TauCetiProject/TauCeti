/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith

/-!
# The exponent `n / p`

For a space of finite dimension `n` and an exponent `p ∈ [0, ∞]`, the number `n / p` is the critical
order of the Sobolev embedding of `Lᵖ` functions. It is written `n * p.toReal⁻¹`, so that it is `0`
for `p = ∞`. This file proves that it is positive for `0 < p < ∞` on a nontrivial space, and that
`n / 2` exceeds `1` in dimension `n > 2`.
-/

public section

namespace TauCeti

/-- On a nontrivial space of dimension `n`, and for `0 < p < ∞`, the exponent `n / p` is
positive. -/
theorem finrank_mul_inv_toReal_pos (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] {p : ENNReal} (hp₀ : p ≠ 0) (hp : p ≠ ⊤) :
    0 < (Module.finrank K V : ℝ) * p.toReal⁻¹ :=
  mul_pos (Nat.cast_pos.2 Module.finrank_pos) (inv_pos.2 (ENNReal.toReal_pos hp₀ hp))

/-- In dimension `n > 2` the exponent `n / 2` exceeds `1`. -/
theorem one_lt_finrank_mul_inv_toReal_two {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (hd : 2 < Module.finrank K V) :
    (1 : ℝ) < Module.finrank K V * (2 : ENNReal).toReal⁻¹ := by
  have : (2 : ℝ) < Module.finrank K V := by exact_mod_cast hd
  rw [ENNReal.toReal_ofNat]
  linarith

end TauCeti
