/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.Gram

/-!
# Maynard's degree-three polynomial in dimension five

The rational values of both Gram forms yield a quotient strictly above two.
We evaluate the original composition sums directly in this dimension.

## References

* James Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015),
  equations (8.16) and (8.17).
-/

public section

namespace TauCeti.SieveMaynard

open Finset

/-- Coefficients of Maynard's polynomial on `(1-P₁)^b P₂^c`. -/
@[expose] def maynardCoeffsFive : ℕ × ℕ → ℚ
  | (1, 1) => 1
  | (2, 0) => 7 / 10
  | (0, 1) => 1 / 14
  | (1, 0) => -3 / 14
  | _ => 0

/-- The normalizing Gram form of the five-dimensional witness. -/
theorem gramForm_maynardGramI_five :
    gramForm (maynardGramI 5) (maynardMonomials 3) maynardCoeffsFive =
      29509 / 1222452000 := by
  decide +kernel

/-- The Gram form for the sum of the five fibre integrals. -/
theorem gramForm_maynardGramJ_five :
    gramForm (maynardGramJ 5) (maynardMonomials 3) maynardCoeffsFive =
      40493 / 838252800 := by
  decide +kernel

/-- Exact evaluation of the ratio in Maynard's equation (8.17). -/
theorem maynardGram_ratio_five :
    gramForm (maynardGramJ 5) (maynardMonomials 3) maynardCoeffsFive /
      gramForm (maynardGramI 5) (maynardMonomials 3) maynardCoeffsFive = 1417255 / 708216 := by
  rw [gramForm_maynardGramI_five, gramForm_maynardGramJ_five]
  decide +kernel

end TauCeti.SieveMaynard
