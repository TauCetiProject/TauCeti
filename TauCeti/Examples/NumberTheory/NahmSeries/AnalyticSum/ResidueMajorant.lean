/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.ResidueMajorant
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Ingredients of the residue split for `A = 2`, `B = 1`, `C = 11/60` and `m = 2`

The split `TauCeti.ofReal_residueMajorant` of the residue majorant uses the linear part and the
value of the quadratic exponent on each residue class. For this datum, the two classes modulo `2`
have the linear parts `1/2` and `3/2` and the values `Q(0) = 11/60` and `Q(1) = 131/60`.

A last example evaluates the majorant in rank zero: for `C = 7` and `t = log 2` it is `1/128`.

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
  rw [residueMajorant_of_isEmpty, hC, show -Real.log 2 * 7 = Real.log (1 / 128) by
    rw [show (1 / 128 : ℝ) = (2 ^ 7)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    push_cast
    ring, Real.exp_log (by norm_num)]

end TauCeti.Examples
