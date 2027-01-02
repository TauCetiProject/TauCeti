/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.RogersRegulator
import Mathlib.Algebra.CharZero.Infinite

/-!
# Values of the Rogers dilogarithm and the Rogers regulator

Let `R` be the Rogers dilogarithm on the real line. This file computes `R(2) = π² / 4` and
`R(-1) = -π² / 12`.

The five-term combination of `R` at `(x, y) = (-1, 2)` is `π² / 6 - π²`. So the hypothesis `y < x`
in the exact five-term relation `TauCeti.Polylog.rogers_fiveTerm_of_lt` is needed, and `π²` is the
largest modulus for which the relation holds for all pairs.

The Nahm class of the matrix `A = 1` is `[1/2]` over `ℚ`, with Rogers value `π² / 12`. Its order in
the pre-Bloch group of `ℚ` is exactly twelve, which the Rogers regulator detects.

## References

* F. Calegari, S. Garoufalidis, D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  Conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023), §7.1, equation (42).
-/

public section

open Real

namespace TauCeti.Examples

open Polylog

/-- `R(2) = π² / 4`. -/
theorem rogers_two : rogers 2 = π ^ 2 / 4 := by
  have h := rogers_add_rogers_inv_of_pos two_pos
  rw [← one_div, rogers_half] at h
  linarith

/-- `R(-1) = -π² / 12`. -/
theorem rogers_neg_one : rogers (-1) = -(π ^ 2 / 12) := by
  have h := rogers_add_rogers_inv_of_neg neg_one_lt_zero
  rw [inv_neg_one] at h
  linarith

/-- The five-term combination of `R` at `(-1, 2)` is `π² / 6 - π²`, not `π² / 6`. -/
theorem rogers_fiveTerm_neg_one_two :
    rogers (-1) - rogers 2 + rogers (2 / -1) - rogers ((1 - (-1)⁻¹) / (1 - 2⁻¹)) +
      rogers ((1 - -1) / (1 - 2)) = π ^ 2 / 6 - π ^ 2 := by
  have h := rogers_fiveTerm_of_lt (x := 2) (y := -1) (by norm_num) (by norm_num) (by norm_num)
  have h2 := rogers_add_rogers_inv_of_neg (x := -2) (by norm_num)
  have h4 := rogers_add_rogers_inv_of_pos (x := 4) (by norm_num)
  norm_num at h h2 h4 ⊢
  linarith

/-- The symbol `[1/2]` has order twelve in the pre-Bloch group of `ℚ`. -/
theorem addOrderOf_preBlochSymbol_half : addOrderOf (preBlochSymbol (1 / 2 : ℚ)) = 12 := by
  refine Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero ?_) ?_
  · -- `2 [1/2] = c`.
    have hc : 2 • preBlochSymbol (1 / 2 : ℚ) = blochC ℚ := by
      rw [blochC_eq (x := 1 / 2) (by norm_num) (by norm_num), two_nsmul]
      norm_num
    rw [show 12 = 6 * 2 by norm_num, mul_smul, hc, six_nsmul_blochC (by simp)]
  · have h := addOrderOf_map_dvd (preBloch.rogersRegulator.comp (preBloch.map (Rat.castHom ℝ)))
      (preBlochSymbol (1 / 2 : ℚ))
    have : Fact (0 < π ^ 2) := ⟨by positivity⟩
    rwa [AddMonoidHom.comp_apply, preBloch.map_preBlochSymbol_of_isLocalHom,
      show Rat.castHom ℝ (1 / 2) = 1 / 2 by simp,
      preBloch.rogersRegulator_preBlochSymbol (by norm_num),
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, rogers_half,
      show (π ^ 2 / 12 : ℝ) = π ^ 2 / (12 : ℕ) by norm_num,
      AddCircle.addOrderOf_period_div (by norm_num)] at h

end TauCeti.Examples
