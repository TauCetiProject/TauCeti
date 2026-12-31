/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Chebyshev
import TauCeti.RingTheory.Polynomial.Chebyshev.Basis

/-!
# Quantum integers at the indeterminate loop parameter

At the loop parameter `X` of `R[X]` the quantum integer `[n]` is the Chebyshev polynomial `S_(n-1)`
itself. For `n ≠ 0` it is monic, so it is not zero when `R` is nontrivial.

## Main results

* `TauCeti.qInt_X`: the quantum integer `[n]` at `X` is `S_(n-1)`.
* `TauCeti.monic_qInt_X` and `TauCeti.qInt_X_ne_zero`: it is monic, and nonzero, for `n ≠ 0`.
-/

public section

open Polynomial Polynomial.Chebyshev

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The quantum integer `[n]` at the indeterminate is the Chebyshev polynomial `S_(n-1)`. -/
theorem qInt_X (n : ℕ) : qInt R[X] X n = S R ((n : ℤ) - 1) := by
  rw [qInt_def, ← map_S C, eval_map, eval₂_C_X]

/-- The quantum integers `[n]` with `n ≠ 0` at the indeterminate are monic polynomials. -/
theorem monic_qInt_X {n : ℕ} (hn : n ≠ 0) : (qInt R[X] X n).Monic := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [qInt_X, Nat.cast_succ, add_sub_cancel_right]
  exact monic_S_natCast R n

/-- No quantum integer `[n]` with `n ≠ 0` vanishes at the indeterminate. -/
theorem qInt_X_ne_zero [Nontrivial R] {n : ℕ} (hn : n ≠ 0) : qInt R[X] X n ≠ 0 :=
  (monic_qInt_X R hn).ne_zero

end TauCeti
