/-
Copyright (c) 2026 Bastiaan J Braams and Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, Tau Ceti
-/
module

public import Mathlib.Analysis.Complex.IntegerCompl
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Density of the complement of the integers in `ℂ`

An integer translate of a noninteger is different from every integer
(`Complex.integerComplement_add_ne_intCast`).

The set `Complex.integerComplement` of complex numbers that are not integers is dense in `ℂ`
(`Complex.dense_integerComplement`), since the integers form a countable set. Two continuous
functions on `ℂ` that agree off the integers therefore agree everywhere (`Continuous.ext_on`).
-/

public section

namespace Complex

/-- An integer translate of a noninteger complex number cannot be an integer. -/
theorem integerComplement_add_ne_intCast {x : ℂ} (hx : x ∈ integerComplement) (n k : ℤ) :
    x + n ≠ k := by
  have h := integerComplement_add_ne_zero hx (n - k)
  rw [Int.cast_sub, ← add_sub_assoc, sub_ne_zero] at h
  exact h

/-- The complement of the integers is dense in `ℂ`. -/
theorem dense_integerComplement : Dense integerComplement :=
  (Set.countable_range ((↑) : ℤ → ℂ)).dense_compl ℂ

end Complex
