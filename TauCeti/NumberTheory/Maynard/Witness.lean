/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.Tables
import Mathlib.Algebra.Order.Field.Rat

/-!
# Maynard's finite witness in dimension 105

Maynard's Proposition 4.3 (2) uses 42 monomials. We give an explicit
integer coefficient vector on those monomials and verify the strict
comparison of the two Gram forms by exact arithmetic. The coefficients
come from a numerical generalized eigenvector, divided by `(1+b+2c)!`,
rescaled and rounded, then multiplied back by the factorial. Only the
integer coefficients enter the proof.

## References

* James Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015),
  equation (8.15) and the paragraph that follows it.
-/

public section

namespace TauCeti.SieveMaynard

open Finset

/-- Explicit integer coefficients for the weighted-degree eleven witness.
The first coordinate is the exponent of `1-P₁` and the second that of `P₂`. -/
@[expose] def maynardCoeffs105 (u : ℕ × ℕ) : ℚ :=
  let row : List ℚ := match u.2 with
    | 0 =>
      [-12035, -3169520, -11215824, -18793657, 1669725047, -737246089, -5217304980, 1747273333,
       1493336563, 664119174, -752114507, 115481563]
    | 1 =>
      [482093, 61297120, 170610901, -366551442, -7525261752, 4457234167, 10000000000, -2468280822,
       -2902883397, 739319170]
    | 2 =>
      [-2363498, -190753465, -427411907, 1384699989, 6746058365, -4663801876, -3946080993,
       1688752615]
    | 3 =>
      [2848188, 161577373, 266332981, -969989161, -1394118981, 1183366315]
    | 4 =>
      [-1044877, -43866890, -40190859, 155930294]
    | 5 =>
      [105361, 3401702]
    | _ => []
  row.getD u.1 0 * (u.1 + 2 * u.2 + 1).factorial

private def tabulatedMoment (k : ℕ) (r : List ℚ) (a b : ℕ) : ℚ :=
  (a.factorial * b.factorial : ℚ) / (k + a + 2 * b).factorial * r.getD b 0

private def entryI (u v : ℕ × ℕ) : ℚ :=
  tabulatedMoment 105 quadraticMomentRow105 (u.1 + v.1) (u.2 + v.2)

private def entryJ :=
  maynardGramJWith 105 (tabulatedMoment 104 quadraticMomentRow104)

private theorem evalI (a : ℕ × ℕ → ℚ) :
    gramForm (maynardGramI 105) (maynardMonomials 11) a =
      gramForm entryI (maynardMonomials 11) a := by
  unfold gramForm
  refine sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ ?_
  have hu' := (mem_filter.mp hu).2
  have hv' := (mem_filter.mp hv).2
  rw [maynardGramI, simplexMoment_two, quadraticMomentCoeff_105 (by omega)]
  rfl

private theorem evalJ (a : ℕ × ℕ → ℚ) :
    gramForm (maynardGramJ 105) (maynardMonomials 11) a =
      gramForm entryJ (maynardMonomials 11) a := by
  unfold gramForm
  refine sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ ?_
  have hu' := (mem_filter.mp hu).2
  have hv' := (mem_filter.mp hv).2
  congr 1
  unfold maynardGramJ entryJ maynardGramJWith
  congr 1
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  have := mem_range.mp hi
  have := mem_range.mp hj
  dsimp only
  rw [simplexMoment_two, show 105 - 1 = 104 from rfl, quadraticMomentCoeff_104 (by omega)]
  rfl

/-- The normalizing Gram form is strictly positive. -/
theorem gramForm_maynardGramI_105_pos :
    0 < gramForm (maynardGramI 105) (maynardMonomials 11) maynardCoeffs105 := by
  rw [evalI]
  decide +kernel

/-- The rational comparison is strict even with `4.00206974` in place of `4`. -/
theorem gramForm_maynardGramJ_105_gt :
    400206974 / 100000000 * gramForm (maynardGramI 105) (maynardMonomials 11) maynardCoeffs105 <
      gramForm (maynardGramJ 105) (maynardMonomials 11) maynardCoeffs105 := by
  rw [evalI, evalJ]
  decide +kernel

/-- A rational witness for the strict comparison in Proposition 4.3 (2). -/
theorem exists_maynardGramJ_gt_four_mul_maynardGramI :
    ∃ a : ℕ × ℕ → ℚ, 0 < gramForm (maynardGramI 105) (maynardMonomials 11) a ∧
      4 * gramForm (maynardGramI 105) (maynardMonomials 11) a <
        gramForm (maynardGramJ 105) (maynardMonomials 11) a :=
  ⟨maynardCoeffs105, gramForm_maynardGramI_105_pos,
    lt_trans (mul_lt_mul_of_pos_right (by decide +kernel : (4 : ℚ) < 400206974 / 100000000)
      gramForm_maynardGramI_105_pos) gramForm_maynardGramJ_105_gt⟩

end TauCeti.SieveMaynard
