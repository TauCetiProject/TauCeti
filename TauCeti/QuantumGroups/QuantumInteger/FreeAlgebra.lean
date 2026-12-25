/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Free
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
import TauCeti.Algebra.Star.Free

/-!
# Quantum divided powers and word reversal

Mathlib's `star` on `FreeAlgebra K I` reverses words and fixes the scalars. This file shows that it
commutes with quantum divided powers. In particular it fixes the divided powers of the generators.

## Main results

* `TauCeti.star_quantumDividedPower`: `star (x^(n)) = (star x)^(n)` in a free algebra.
-/

public section

namespace TauCeti

/-- Word reversal on a free algebra commutes with quantum divided powers. -/
@[simp]
theorem star_quantumDividedPower {I K : Type*} [Field K] (t : K) (x : FreeAlgebra K I) (n : ℕ) :
    star (quantumDividedPower t x n) = quantumDividedPower t (star x) n := by
  rw [quantumDividedPower_def, quantumDividedPower_def, FreeAlgebra.star_smul, star_pow]

end TauCeti
