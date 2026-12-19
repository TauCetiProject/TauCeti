/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.ResidueMajorant
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul

/-!
# The residue majorant for `A = 2`, `B = 1`, `C = 11/60` and `m = 2`

The two residue classes modulo `2` give the linear parts `1/2` and `3/2`, and the values
`Q(0) = 11/60` and `Q(1) = 131/60` of the quadratic exponent.

## Main results

* `TauCeti.Examples.residue_two_B`: the two linear parts.
* `TauCeti.Examples.quadraticExponent_two_zero`, `TauCeti.Examples.quadraticExponent_two_one`: the
  two values of the quadratic exponent.
-/

public section

open Matrix

namespace TauCeti.Examples

/-- The linear part on the class of `s` modulo `2` is `s + 1/2`. -/
theorem residue_two_B (D : NahmDatum ℝ (Fin 1)) (hA : D.A = !![2]) (hB : D.B = ![1]) (s : ℕ) :
    (D.residue 2 fun _ ↦ s).B = ![(s : ℝ) + 1 / 2] := by
  ext i
  fin_cases i
  simp [hA, hB, dotProduct]
  ring

/-- `Q(0) = 11/60`. -/
theorem quadraticExponent_two_zero :
    quadraticExponent !![(2 : ℝ)] ![1] (11 / 60) ![0] = 11 / 60 := by
  simp [quadraticExponent_def, mulVec, dotProduct]

/-- `Q(1) = 131/60`. -/
theorem quadraticExponent_two_one :
    quadraticExponent !![(2 : ℝ)] ![1] (11 / 60) ![1] = 131 / 60 := by
  norm_num [quadraticExponent_def, mulVec, dotProduct]

/-- In rank zero with `C = 7` and `t = log 2` the majorant is `1/128` for every `m`. -/
example (D : NahmDatum ℝ (Fin 0)) (hC : D.C = 7) (m : ℕ) :
    residueMajorant D m (Real.log 2) = 1 / 128 := by
  rw [residueMajorant_of_isEmpty, hC, mul_comm, mul_neg, Real.exp_neg, mul_comm,
    ← Real.rpow_def_of_pos two_pos]
  norm_num

end TauCeti.Examples
