/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Fib.Zeckendorf

/-!
# Natural numbers between consecutive Fibonacci numbers

Every `N ≥ 2` lies in a range `Fₖ₊₂ < N ≤ Fₖ₊₃`, which is read off from `Nat.greatestFib (N - 1)`.
Inside such a range the only Fibonacci number is the upper end `Fₖ₊₃`.

## Main results

* `Nat.exists_fib_add_two_lt_and_le_fib_add_three`: every `N ≥ 2` satisfies
  `Fₖ₊₂ < N ≤ Fₖ₊₃` for some `k`.
* `Nat.exists_fib_eq_iff_eq_fib_add_three_of_fib_lt_of_le`: for `Fₖ₊₂ < N ≤ Fₖ₊₃`, the number
  `N` is a Fibonacci number exactly when `N = Fₖ₊₃`.
-/

public section

namespace Nat

/-- Every `N ≥ 2` lies in a range `Fₖ₊₂ < N ≤ Fₖ₊₃` between consecutive Fibonacci numbers. -/
theorem exists_fib_add_two_lt_and_le_fib_add_three {N : ℕ} (hN : 2 ≤ N) :
    ∃ k, fib (k + 2) < N ∧ N ≤ fib (k + 3) := by
  -- `greatestFib (N - 1) = k + 2` gives `fib (k + 2) ≤ N - 1 < fib (k + 3)`.
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le'
    (le_greatestFib.2 (by rw [fib_two]; omega) : 2 ≤ greatestFib (N - 1))
  have h₁ : fib (k + 2) ≤ N - 1 := hk ▸ fib_greatestFib_le (N - 1)
  have h₂ : N - 1 < fib (k + 3) := by simpa [hk] using lt_fib_greatestFib_add_one (N - 1)
  exact ⟨k, by omega, by omega⟩

/-- For `Fₖ₊₂ < N ≤ Fₖ₊₃`, the number `N` is a Fibonacci number exactly when `N = Fₖ₊₃`. -/
theorem exists_fib_eq_iff_eq_fib_add_three_of_fib_lt_of_le {N k : ℕ} (hlo : fib (k + 2) < N)
    (hup : N ≤ fib (k + 3)) : (∃ j, fib j = N) ↔ N = fib (k + 3) := by
  refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨k + 3, h.symm⟩⟩
  subst hj
  have hj : k + 2 < j := (fib_lt_fib (by omega)).1 hlo
  exact le_antisymm hup (fib_mono (by omega))

end Nat
