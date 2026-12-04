/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Basic

/-!
# Interval matrices

An `m × k` interval matrix `J : Fin m → Fin k → NonemptyInterval ℝ` stands for the set of real
matrices whose `(i, j)` entry lies in `J i j`, just as an interval vector stands for its box
`TauCeti.box`.

## Main definitions

* `TauCeti.intervalMatrix`: the real matrices with entries in an interval matrix.
-/

public section

namespace TauCeti

/-- The real matrices with entries in an interval matrix: `M ∈ intervalMatrix J` when
`M i j ∈ J i j` for all `i` and `j`. -/
def intervalMatrix {m k : ℕ} (J : Fin m → Fin k → NonemptyInterval ℝ) :
    Set (Matrix (Fin m) (Fin k) ℝ) :=
  {M | ∀ i j, M i j ∈ J i j}

@[simp]
theorem mem_intervalMatrix {m k : ℕ} {J : Fin m → Fin k → NonemptyInterval ℝ}
    {M : Matrix (Fin m) (Fin k) ℝ} : M ∈ intervalMatrix J ↔ ∀ i j, M i j ∈ J i j :=
  Iff.rfl

end TauCeti
