/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Integrability.Inv
import TauCeti.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The kernel `1 / t` against `Lᵖ` functions away from the origin

A function `f` in `Lᵖ` on the real line, `1 ≤ p < ∞`, divided by the variable, is integrable on
`{t | ε < |t|}` for every `ε > 0` (`MeasureTheory.MemLp.integrableOn_inv_smul`).
The kernel restricted to this set
belongs to the conjugate Lebesgue space by `TauCeti.memLp_indicator_inv_of_one_lt`.

## Main results

* `MeasureTheory.MemLp.integrableOn_inv_smul`: integrability of `t⁻¹ • f t` on `{t | ε < |t|}`.

## Provenance

The inverse-kernel estimate is adapted from
`DLMFMathlib/Analysis/Integral/HilbertKernel.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>). Here Hölder's inequality pairs `f` with the
cut-off kernel in the conjugate Lebesgue space.
-/

public section

open scoped ENNReal

namespace MeasureTheory

open Set in
/-- A function `f` in `Lᵖ` on the real line, `1 ≤ p < ∞`, divided by the variable, is integrable on
`{t | ε < |t|}` for every `ε > 0`. -/
theorem MemLp.integrableOn_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {p : ℝ≥0∞} {ε : ℝ} (hf : MemLp f p) (hp : 1 ≤ p) (hp' : p ≠ ∞) (hε : 0 < ε) :
    IntegrableOn (fun t ↦ t⁻¹ • f t) {t : ℝ | ε < |t|} := by
  have hpq := ENNReal.HolderConjugate.conjExponent hp
  have hq : 1 < p.conjExponent := (ENNReal.HolderConjugate.lt_top_iff_one_lt p _).1 hp'.lt_top
  rw [← integrable_indicator_iff (Real.measurableSet_lt_abs ε), ← memLp_one_iff_integrable]
  have h : p.conjExponent.HolderConjugate p := hpq.symm
  convert (TauCeti.memLp_indicator_inv_of_one_lt hε hq).smul hf (r := 1) using 1
  ext t
  simp [indicator_apply, ite_smul]

end MeasureTheory
