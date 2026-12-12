/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Insert
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.MinMax

/-!
# Pairs of natural numbers by difference and minimum

A pair `(p, q)` of natural numbers is determined by its difference `p - q : ℤ` and its minimum
`min p q`. `TauCeti.diffMinEquiv : ℤ × ℕ ≃ ℕ × ℕ` sends `(n, s)` to `(s + n⁺, s + n⁻)`, where
`n⁺ = n.toNat` and `n⁻ = (-n).toNat`. It regroups a double series over `ℕ × ℕ` by the
difference of the indices, as in the Cauchy product of a power series in `z` with one in `1 / z`.
For an unsigned gap, `Nat.gapFiber` lists the possible orders of the pair.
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

namespace Nat

open Finset

/-- The ordered pairs with prescribed gap `e` and smaller index `j`. -/
def gapFiber (e j : ℕ) : Finset (ℕ × ℕ) := {(j, j + e), (j + e, j)}

/-- The two possible orders of a pair with prescribed gap and smaller index. -/
theorem gapFiber_def (e j : ℕ) : gapFiber e j = {(j, j + e), (j + e, j)} := (rfl)

/-- Membership is characterized by the gap and smaller coordinate of the pair. -/
@[simp] theorem mem_gapFiber {v : ℕ × ℕ} {e j : ℕ} :
    v ∈ gapFiber e j ↔ (max v.1 v.2 - min v.1 v.2, min v.1 v.2) = (e, j) := by
  obtain ⟨i, k⟩ := v
  rcases le_total i k with hik | hki
  · simp only [gapFiber_def, mem_insert, mem_singleton, Prod.mk.injEq,
      max_eq_right hik, min_eq_left hik]
    omega
  · simp only [gapFiber_def, mem_insert, mem_singleton, Prod.mk.injEq,
      max_eq_left hki, min_eq_right hki]
    omega

end Nat
