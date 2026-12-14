/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Moment
public import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher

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
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) (by finiteness) .of_discrete,
    ENNReal.toReal_ofReal hp.le]
  have hterm (ε : ι → ℤˣ) : ‖∑ i, ε i • x i‖ₑ ^ p =
      ENNReal.ofReal (‖∑ i, ε i • x i‖ ^ p) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  simp_rw [hterm]
  rw [← ofReal_integral_eq_lintegral_ofReal (Set.integrable_uniformOn _ _)
    (.of_forall fun _ ↦ by positivity), Probability.integral_uniformOn_univ_eq_expect,
    ENNReal.ofReal_rpow_of_nonneg
      (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
    rademacherMoment_def]

end TauCeti
