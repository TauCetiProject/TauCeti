/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Unitary
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Projection
import TauCeti.MeasureTheory.Function.Lp.InfiniteDimensional

/-!
# The identity of `L²([0, 1])` is not Hilbert–Schmidt

`L²([0, 1])` (Lebesgue measure restricted to `[0, 1]`) is infinite dimensional
(`TauCeti.not_finiteDimensional_Lp_restrict_of_nullSingletonClass`), so its identity has
infinite Schatten `2`-gauge (`TauCeti.Examples.schattenGauge_two_id_unitInterval`) and is the
integral operator of no square-integrable kernel
(`TauCeti.Examples.not_exists_integralOperatorL2_eq_id_unitInterval`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Examples

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **The identity of `L²([0, 1])` is not Hilbert–Schmidt.** Its Schatten `2`-gauge is
infinite. -/
theorem schattenGauge_two_id_unitInterval :
    schattenGauge 2 (ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 (volume.restrict (Icc (0 : ℝ) 1)))) =
      ∞ :=
  schattenGauge_id_of_not_finiteDimensional 2
    (not_finiteDimensional_Lp_restrict_of_nullSingletonClass 𝕜 (by simp) 2)

/-- **The identity of `L²([0, 1])` has no kernel.** It is the integral operator of no
square-integrable kernel on `[0, 1]²`. -/
theorem not_exists_integralOperatorL2_eq_id_unitInterval :
    ¬∃ K : Lp 𝕜 2 ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))),
      integralOperatorL2 _ _ K = ContinuousLinearMap.id 𝕜 _ :=
  not_exists_integralOperatorL2_eq_id_of_not_finiteDimensional
    (not_finiteDimensional_Lp_restrict_of_nullSingletonClass 𝕜 (by simp) 2)

end TauCeti.Examples
