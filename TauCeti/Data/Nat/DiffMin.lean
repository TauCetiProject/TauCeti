/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.MinMax

/-!
# Pairs of natural numbers by difference and minimum

A pair `(p, q)` of natural numbers is determined by its difference `p - q : ℤ` and its minimum
`min p q`. `TauCeti.diffMinEquiv : ℤ × ℕ ≃ ℕ × ℕ` sends `(n, s)` to `(s + n⁺, s + n⁻)`, where
`n⁺ = n.toNat` and `n⁻ = (-n).toNat`. It regroups a double series over `ℕ × ℕ` by the
difference of the indices, as in the Cauchy product of a power series in `z` with one in `1 / z`.
-/

public section

namespace TauCeti

/-- `(n, s) ↦ (s + n⁺, s + n⁻)` enumerates `ℕ × ℕ` by the difference `n` and the minimum `s` of
the two coordinates. -/
def diffMinEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun x := (x.2 + x.1.toNat, x.2 + (-x.1).toNat)
  invFun p := ((p.1 : ℤ) - p.2, min p.1 p.2)
  left_inv x := by ext <;> simp <;> omega
  right_inv p := by ext <;> simp <;> omega

/-- `diffMinEquiv` adds the minimum to the positive and negative parts of the difference. -/
@[simp]
theorem diffMinEquiv_apply (x : ℤ × ℕ) :
    diffMinEquiv x = (x.2 + x.1.toNat, x.2 + (-x.1).toNat) := (rfl)

/-- The inverse of `diffMinEquiv` records the difference and the minimum of the coordinates. -/
@[simp]
theorem diffMinEquiv_symm_apply (p : ℕ × ℕ) :
    diffMinEquiv.symm p = ((p.1 : ℤ) - p.2, min p.1 p.2) := (rfl)

end TauCeti
