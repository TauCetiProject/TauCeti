/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Moment
public import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm

/-!
# Rademacher moments as probability seminorms

The finite-average Rademacher moment agrees with the Lᵖ seminorm on the uniform sign cube.
This identifies moment estimates for signed sums with estimates on a probability space.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

/-- The uniform sign-cube Lᵖ seminorm is the finite-average Rademacher moment, at every
positive finite real exponent. -/
theorem eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E]
    [MeasurableSpace (ι → ℤˣ)] [MeasurableSingletonClass (ι → ℤˣ)]
    {p : ℝ} (hp : 0 < p) (x : ι → E) :
    eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) (.ofReal p) (uniformOn Set.univ) =
      ENNReal.ofReal (rademacherMoment p x) := by
  rw [← eLpNorm_norm_of_seminormedAddGroup _ .of_discrete,
    MemLp.eLpNorm_eq_integral_rpow_norm (by positivity) (by finiteness)
      MemLp.of_discrete, ENNReal.toReal_ofReal hp.le]
  simp only [norm_norm, Probability.integral_uniformOn_univ_eq_expect,
    rademacherMoment_def, one_div]

end TauCeti
