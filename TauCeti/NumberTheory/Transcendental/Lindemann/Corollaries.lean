/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.AlgebraicLogs

import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
import Mathlib.RingTheory.Localization.Integral

/-!
# The Hermite–Lindemann theorem for logarithms

This file derives from the Hermite–Lindemann theorem `Complex.transcendental_exp` (the
exponential of a nonzero algebraic number is transcendental) that every nonzero logarithm of an
algebraic number is transcendental, for every branch of the logarithm. Equivalently, the
`ℚ`-subspace `TauCeti.algebraicLogs` of logarithms of algebraic numbers meets the algebraic
numbers only in `0`. Mathlib's `Complex.transcendental_log` is the special case of the principal
logarithm `Complex.log`.

## Main results

* `TauCeti.transcendental_of_mem_algebraicLogs`: every nonzero `λ ∈ 𝓛` is transcendental.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §1.1, Theorem 1.2 and its reformulation for logarithms of algebraic numbers.
-/

public section

open Complex

namespace TauCeti

/-- **Hermite–Lindemann for logarithms.** Every nonzero logarithm of an algebraic number, for any
branch of the logarithm, is transcendental. -/
theorem transcendental_of_mem_algebraicLogs {l : ℂ} (hl : l ∈ algebraicLogs) (hl0 : l ≠ 0) :
    Transcendental ℚ l := fun h ↦
  transcendental_exp hl0 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h)
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicLogs.1 hl))

end TauCeti
