/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.Nahm.GaussFactor
public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.RadialExpansion.GaussFactor
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Examples for the radial expansion of Nahm sums at roots of unity

For `A = 1` and `B = 0` in rank one, the Gauss factor vanishes at `1 / 3` and is `1` at `4 / 3`,
although `e(1 / 3) = e(4 / 3)`.

* At `1 / 3` the dominant exponential cancels to all orders: the normalised Nahm sum is `O(ε ^ K)`
  for every `K`. An expansion relative to its leading coefficient does not exist here.
* At `4 / 3` the expansion has the same series `S` as at `1 / 3`, with the factor `1`.
-/

public section

namespace TauCeti.Examples

open Asymptotics Complex Filter Finset
open scoped Real Topology

variable (D : NahmDatum ℚ (Fin 1))

/-- For `A = 1` and `B = 0` the normalised Nahm sum at `1 / 3` is `O(ε ^ K)` for every `K`. -/
example (hA : D.A = 1) (hB : D.B = 0) (K : ℕ) :
    (fun ε : ℝ ↦ (Real.exp (-(nahmRogersValue D.toReal.A / ((3 : ℕ) * ε))) : ℂ) *
        analyticNahmSum D.toReal (((1 : ℤ) / (3 : ℕ) : ℝ) + I * ((ε / (2 * π * (3 : ℕ)) : ℝ) : ℂ)))
      =O[𝓝[>] 0] fun ε ↦ ε ^ K := by
  refine isBigO_exp_neg_mul_analyticNahmSum_toReal_of_nahmGaussFactor_eq_zero D (d := 2)
    (by rw [hA, hB]; exact isQuadraticDenominator_one_two)
    (by rw [hA, hB]; exact isQuadraticStrongPeriod_one_two) (by decide) (by decide)
    isCoprime_one_left ?_ K
  rw [hA, hB, nahmGaussFactor_one_two, Int.cast_one, ZMod.stdAddChar_one_zmod_two]
  norm_num

/-- For `A = 1` and `B = 0` the Gauss factor at `4 / 3` is `1`, and the series is that at
`1 / 3`. -/
example (hA : D.A = 1) (hB : D.B = 0) :
    nahmGaussFactor D.A D.B 0 2 4 3 = 1 ∧ nahmRadialSeries D 4 3 = nahmRadialSeries D 1 3 := by
  refine ⟨?_, nahmRadialSeries_congr D (by decide)⟩
  have h : ((4 : ℤ) : ZMod 2) = 0 := by decide
  rw [hA, hB, nahmGaussFactor_one_two, h, AddChar.map_zero_eq_one]
  norm_num

end TauCeti.Examples
