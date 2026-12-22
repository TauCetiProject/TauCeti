/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.CharFun
import TauCeti.Probability.Independence.Process.HasIndepIncrements

/-!
# Uniqueness in law of Lévy processes

The law of `X 1` determines the law of the whole Lévy process in law `X`: two Lévy processes in
law, on any two measure spaces, whose values at time `1` have the same law have the same path
law on `ℝ≥0 → ℝ` with the product σ-algebra.

By `TauCeti.IsLevyProcessInLaw.map_eval_eq` the law of `X 1` determines the law of every `X t`,
so by stationarity it determines the law of every increment `X t - X s`. A process
starting at `0` with independent increments has its path law determined by the laws of its
increments (`ProbabilityTheory.HasIndepIncrements.identDistrib`).

## Main results

* `TauCeti.IsLevyProcessInLaw.identDistrib_eval_sub`: the increments `X t - X s` and
  `X' t - X' s` have the same law.
* `TauCeti.IsLevyProcessInLaw.map_path_eq`: the path laws of `X` and `X'` agree.
* `TauCeti.IsLevyProcessInLaw.hasLaw_shift`: `t ↦ X (s + t) - X s` has the path law of `X`.
* `TauCeti.IsLevyProcessInLaw.of_identDistrib`: a process with measurable coordinates
  and the path law of a Lévy process in law is a Lévy process in law.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 7.10.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.IsLevyProcessInLaw

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} {X : ℝ≥0 → Ω → ℝ} {X' : ℝ≥0 → Ω' → ℝ}

/-- Two Lévy processes in law, on any two measure spaces, whose values at time `1` have the same
law have increments `X t - X s` and `X' t - X' s` with the same law, for all times `s` and `t`. -/
lemma identDistrib_eval_sub (hX : IsLevyProcessInLaw X P) (hX' : IsLevyProcessInLaw X' P')
    (h1 : P.map (X 1) = P'.map (X' 1)) (s t : ℝ≥0) :
    IdentDistrib (fun ω ↦ X t ω - X s ω) (fun ω ↦ X' t ω - X' s ω) P P' := by
  -- For `t < s`, the increments are the negatives of those over `[t, s]`.
  wlog hst : s ≤ t generalizing s t
  · simpa [Function.comp_def] using (this t s (le_of_not_ge hst)).comp measurable_neg
  -- Both increments have the law of the value at time `t - s`, and these laws agree.
  have h := hX.identDistrib_eval_add_sub s (t - s)
  have h' := hX'.identDistrib_eval_add_sub s (t - s)
  rw [add_tsub_cancel_of_le hst] at h h'
  exact h.trans <|
    .trans ⟨hX.aemeasurable _, hX'.aemeasurable _, hX.map_eval_eq hX' h1 _⟩ h'.symm

/-- **Uniqueness in law.** Two Lévy processes in law, on any two measure spaces, whose values at
time `1` have the same law have the same path law on `ℝ≥0 → ℝ`. -/
theorem map_path_eq (hX : IsLevyProcessInLaw X P) (hX' : IsLevyProcessInLaw X' P')
    (h1 : P.map (X 1) = P'.map (X' 1)) :
    P.map (fun ω ↦ (X · ω)) = P'.map (fun ω ↦ (X' · ω)) :=
  (hX.hasIndepIncrements.identDistrib hX'.hasIndepIncrements hX.measurable hX'.measurable
    (by simpa using hX.ae_eval_zero) (by simpa using hX'.ae_eval_zero)
    fun s t _ ↦ hX.identDistrib_eval_sub hX' h1 s t).map_eq

/-- Restarted at a fixed time `s`, a Lévy process in law keeps its path law. -/
theorem hasLaw_shift (hX : IsLevyProcessInLaw X P) (s : ℝ≥0) :
    HasLaw (fun ω t ↦ X (s + t) ω - X s ω) (P.map fun ω t ↦ X t ω) P :=
  ⟨(Measurable.of_eval (hX.shift s).measurable).aemeasurable,
    (hX.shift s).map_path_eq hX (hX.map_eval_add_sub s 1)⟩

/-- **Being a Lévy process in law is a property of the path law.** A process with measurable
coordinates that has the path law of a Lévy process in law is a Lévy process in law. -/
theorem of_identDistrib (hX : IsLevyProcessInLaw X P) (hX' : ∀ t, Measurable (X' t))
    (h : IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X' t ω) P P') : IsLevyProcessInLaw X' P' where
  measurable := hX'
  ae_eval_zero := h.ae_snd (p := fun x ↦ x 0 = 0)
    (measurable_pi_apply 0 (measurableSet_singleton 0)) hX.ae_eval_zero
  hasIndepIncrements := hX.hasIndepIncrements.of_identDistrib h
  identDistrib_eval_add_sub s t :=
    ((h.comp (u := fun x : ℝ≥0 → ℝ ↦ x (s + t) - x s) (by fun_prop)).symm.trans
      (hX.identDistrib_eval_add_sub s t)).trans (h.comp (measurable_pi_apply t))
  tendstoInMeasure t := by
    refine tendstoInMeasure_iff_dist.2 fun ε hε ↦
      (tendstoInMeasure_iff_dist.1 (hX.tendstoInMeasure t) ε hε).congr fun s ↦ ?_
    exact h.measure_mem_eq (s := {x | ε ≤ dist (x s) (x t)})
      (measurableSet_le measurable_const (by fun_prop))

end TauCeti.IsLevyProcessInLaw
