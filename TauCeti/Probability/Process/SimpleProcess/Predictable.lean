/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StochasticInterval

/-!
# The elementary integral against a predictable process

The elementary integral `V ●[B] X` of a simple process `V` against a strongly predictable process
`X` is strongly predictable. Indeed the term of the interval `(u, v]` with height `h` is
`1_{(u, ∞)}(t) B h (X (v ∧ t) - X (u ∧ t))`. The height `h` is known at time `u`, so
`1_{(u, ∞)} h` is predictable, and a predictable process stopped at a constant time is predictable.

## Main statements

* `TauCeti.SimpleProcess.isStronglyPredictable_integral`

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.
-/

public section

open MeasureTheory Set

namespace TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}

/-- The elementary integral of a simple process against a strongly predictable process is strongly
predictable. -/
theorem isStronglyPredictable_integral (V : SimpleProcess E 𝓕) (hX : IsStronglyPredictable 𝓕 X) :
    IsStronglyPredictable 𝓕 (V ●[B] X) := by
  have hstop (s : ι) : StronglyMeasurable[𝓕.predictable] fun p : ι × Ω ↦ X (min s p.1) p.2 := by
    convert (hX.stoppedProcess (isStoppingTime_const 𝓕 s)).stronglyMeasurable_uncurry using 1
    ext ⟨t, ω⟩
    rcases le_total t s with h | h
    · simpa [h] using
        (stoppedProcess_eq_of_le (τ := fun _ ↦ (s : WithTop ι)) (WithTop.coe_le_coe.2 h)).symm
    · simpa [h] using
        (stoppedProcess_eq_of_ge (τ := fun _ ↦ (s : WithTop ι)) (WithTop.coe_le_coe.2 h)).symm
  have h : Function.uncurry (V ●[B] X) = fun p ↦ ∑ q ∈ V.value.support,
      B ((Ioi q.1).indicator (fun _ ↦ V.value q p.2) p.1)
        (X (min q.2 p.1) p.2 - X (min q.1 p.1) p.2) := by
    ext ⟨t, ω⟩
    rw [Function.uncurry_apply_pair, integral_apply]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    by_cases ht : q.1 < t
    · simp [ht]
    · have ht := not_lt.1 ht
      simp [min_eq_right ht, min_eq_right (ht.trans (V.le_of_mem_support_value q hq))]
  rw [IsStronglyPredictable, h]
  exact Finset.stronglyMeasurable_fun_sum _ fun q _ ↦ (B.continuous₂.comp_stronglyMeasurable
    ((𝓕.stronglyMeasurable_indicator_Ioi_predictable q.1 (V.stronglyMeasurable_value q)).prodMk
      ((hstop q.2).sub (hstop q.1))))

end TauCeti.SimpleProcess
