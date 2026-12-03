/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Insert

/-!
# Finite fibres of the natural-number pair gap

The gap and smaller coordinate of an ordered pair of naturals determine it up to transposition.
-/

public section

namespace Nat

open Finset

/-- The ordered pairs with prescribed gap `e` and smaller index `j`. -/
def gapFiber (e j : ℕ) : Finset (ℕ × ℕ) := {(j, j + e), (j + e, j)}

/-- The two possible orders of a pair with prescribed gap and smaller index. -/
theorem gapFiber_def (e j : ℕ) : gapFiber e j = {(j, j + e), (j + e, j)} := by rfl

/-- Membership is characterized by the gap and smaller coordinate of the pair. -/
@[simp] theorem mem_gapFiber {v : ℕ × ℕ} {e j : ℕ} :
    v ∈ gapFiber e j ↔ (max v.1 v.2 - min v.1 v.2, min v.1 v.2) = (e, j) := by
  obtain ⟨i, k⟩ := v
  rcases le_total i k with hik | hki
  · simp only [gapFiber, mem_insert, mem_singleton, Prod.mk.injEq,
      max_eq_right hik, min_eq_left hik]
    omega
  · simp only [gapFiber, mem_insert, mem_singleton, Prod.mk.injEq,
      max_eq_left hki, min_eq_right hki]
    omega

end Nat
