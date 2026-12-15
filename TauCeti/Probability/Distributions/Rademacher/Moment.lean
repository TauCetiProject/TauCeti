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

/-- The Boolean sign-cube seminorm is the Rademacher moment. The bit `true` chooses
the vector and `false` its negative. -/
theorem eLpNorm_sum_ite_eq_ofReal_rademacherMoment
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E]
    {p : ℝ} (hp : 0 < p) (x : ι → E) :
    eLpNorm (fun ε : ι → Bool ↦ ∑ i, if ε i then x i else -x i)
      (.ofReal p) (uniformOn Set.univ) = ENNReal.ofReal (rademacherMoment p x) := by
  let e : Bool ≃ ℤˣ :=
    { toFun := fun b ↦ if b then 1 else -1
      invFun := fun u ↦ decide (u = 1)
      left_inv := fun b ↦ by cases b <;> norm_num
      right_inv := fun u ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num }
  let w : (ι → Bool) ≃ (ι → ℤˣ) := Equiv.piCongrRight fun _ ↦ e
  have he (b : Bool) (z : E) : e b • z = if b then z else -z := by
    cases b <;> simp [e]
  have h := eLpNorm_comp_measurePreserving
    (.of_discrete : AEStronglyMeasurable
      (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) (uniformOn Set.univ))
    (w.measurePreserving_uniformOn_univ .of_discrete) (p := .ofReal p)
  simpa only [Function.comp_def, w, Equiv.piCongrRight_apply, Pi.map_apply, he,
    eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment hp] using h

end TauCeti
