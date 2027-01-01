/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Convex.Integral
import TauCeti.Analysis.SpecialFunctions.Log.SumExp.Basic
import TauCeti.Analysis.SpecialFunctions.Log.SumExp.Convexity

/-!
# The mean of log-sum-exp

For finitely many integrable random variables `Y i`, the mean of `log (∑ i, exp (Y i))` is at least
its value at the means of the `Y i`, since log-sum-exp is convex
(`Finset.log_sum_exp_integral_le`). It is at most `log (∑ i, E exp (Y i))`, since the logarithm is
concave (`Finset.integral_log_sum_exp_le`). In statistical mechanics, where the `-Y i` are the
random energies of the states `i`, the second bound compares the quenched free energy with the
annealed one.
-/

public section

open MeasureTheory Real

namespace Finset

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : ι → Ω → ℝ}

/-- Log-sum-exp of finitely many integrable functions is integrable, for a finite measure. -/
theorem integrable_log_sum_exp [IsFiniteMeasure P] (s : Finset ι)
    (hY : ∀ i ∈ s, Integrable (Y i) P) :
    Integrable (fun ω ↦ log (∑ i ∈ s, exp (Y i ω))) P := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hm : AEMeasurable (fun ω ↦ log (∑ i ∈ s, exp (Y i ω))) P :=
    (s.aemeasurable_fun_sum fun i hi ↦ (hY i hi).aemeasurable.exp).log
  refine ((integrable_const |log #s|).add (integrable_finsetSum s fun i hi ↦ (hY i hi).abs)).mono'
    hm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  have h := abs_le.2 (log_sum_exp_sub_log_sum_exp_mem_Icc s hs (f := fun i ↦ Y i ω) (g := fun _ ↦ 0)
    (u := ∑ i ∈ s, |Y i ω|) fun i hi ↦ abs_le.1 <| by
      simpa using single_le_sum (f := fun i ↦ |Y i ω|) (fun _ _ ↦ abs_nonneg _) hi)
  simp only [exp_zero, sum_const, nsmul_eq_mul, mul_one] at h
  have h' := abs_sub_abs_le_abs_sub (log (∑ i ∈ s, exp (Y i ω))) (log #s)
  simp only [norm_eq_abs, Pi.add_apply]
  linarith

/-- **Jensen's inequality for log-sum-exp**: for integrable `Y i` under a probability measure,
`log (∑ i, exp (E Y i)) ≤ E log (∑ i, exp (Y i))`. -/
theorem log_sum_exp_integral_le [IsProbabilityMeasure P] (s : Finset ι)
    (hY : ∀ i ∈ s, Integrable (Y i) P) :
    log (∑ i ∈ s, exp (∫ ω, Y i ω ∂P)) ≤ ∫ ω, log (∑ i ∈ s, exp (Y i ω)) ∂P := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have : Nonempty s := hs.to_subtype
  have hYs (i : s) : Integrable (fun ω ↦ Y i ω) P := hY i i.property
  have h := (convexOn_log_sum_exp (univ : Finset s)).map_integral_le (μ := P)
    (Continuous.continuousOn <| by
      exact Continuous.log (by fun_prop) fun z ↦ (univ.sum_exp_pos univ_nonempty z).ne')
    isClosed_univ (.of_forall fun _ ↦ Set.mem_univ _) (integrable_pi_iff.2 hYs)
    (univ.integrable_log_sum_exp fun i _ ↦ hYs i)
  simp only [eval_integral hYs] at h
  have e (f : ι → ℝ) : ∑ i : s, exp (f i) = ∑ i ∈ s, exp (f i) := sum_coe_sort s fun i ↦ exp (f i)
  have e' (ω : Ω) : ∑ i : s, exp (Y i ω) = ∑ i ∈ s, exp (Y i ω) := e fun i ↦ Y i ω
  simpa only [e fun i ↦ ∫ ω, Y i ω ∂P, e'] using h

/-- **The annealed bound**: for integrable `Y i` with integrable exponentials, under a probability
measure, `E log (∑ i, exp (Y i)) ≤ log (∑ i, E exp (Y i))`. -/
theorem integral_log_sum_exp_le [IsProbabilityMeasure P] (s : Finset ι)
    (hY : ∀ i ∈ s, Integrable (Y i) P) (hexp : ∀ i ∈ s, Integrable (fun ω ↦ exp (Y i ω)) P) :
    ∫ ω, log (∑ i ∈ s, exp (Y i ω)) ∂P ≤ log (∑ i ∈ s, ∫ ω, exp (Y i ω) ∂P) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  rw [← integral_finsetSum s hexp]
  exact strictConcaveOn_log_Ioi.concaveOn.le_map_integral_of_isOpen
    (continuousOn_log.mono fun _ hx ↦ (Set.mem_Ioi.1 hx).ne') isOpen_Ioi
    (.of_forall fun ω ↦ s.sum_exp_pos hs (Y · ω)) (integrable_finsetSum s hexp)
    (s.integrable_log_sum_exp hY)

end Finset
