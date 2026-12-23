/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# The Legendre symbol `(a | 3)`

The Legendre symbol `(a | 3)` depends only on `a` modulo `3`: it is `0` when `3 ∣ a`, `1` when
`a ≡ 1 (mod 3)` and `-1` when `a ≡ 2 (mod 3)`, since `1` is the only nonzero square modulo `3`.

## Main results

* `TauCeti.legendreSym_three`: `(a | 3)` for an integer `a`, by the residue of `a` modulo `3`.
* `TauCeti.legendreSym_three_natCast`: the same for a natural number `n`.
-/

public section

namespace TauCeti

/-- **The Legendre symbol `(a | 3)`** is `0`, `1` or `-1` according as `a` is `0`, `1` or `2`
modulo `3`. -/
theorem legendreSym_three (a : ℤ) :
    legendreSym 3 a = if a % 3 = 0 then 0 else if a % 3 = 1 then 1 else -1 := by
  rw [legendreSym.mod]
  rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h | h | h <;>
    · simp only [Nat.cast_ofNat, h]
      decide

/-- **The Legendre symbol `(n | 3)`** of a natural number `n` is `0`, `1` or `-1` according as
`n` is `0`, `1` or `2` modulo `3`. -/
theorem legendreSym_three_natCast (n : ℕ) :
    legendreSym 3 n = if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1 := by
  rw [legendreSym_three]
  split_ifs <;> omega

end TauCeti
