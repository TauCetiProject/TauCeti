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
* `TauCeti.IsLevyProcessInLaw.eq_map_path_iff`: the path law of `X` is the only measure on
  `ℝ≥0 → ℝ` under which the coordinate process is a Lévy process in law with the law of `X 1` at
  time `1`.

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

/-- The path law of a Lévy process in law `X` is the only measure on `ℝ≥0 → ℝ` under which the
coordinate process is a Lévy process in law with the law of `X 1` at time `1`. The statement and its
proof are modelled on `TauCeti.IsLevyProcess.eq_map_cadlag_iff`, the corresponding characterization
on the Skorokhod space. -/
theorem eq_map_path_iff (hX : IsLevyProcessInLaw X P) {Q : Measure (ℝ≥0 → ℝ)} :
    Q = P.map (fun ω ↦ (X · ω)) ↔
      IsLevyProcessInLaw (fun t x ↦ x t) Q ∧ Q.map (fun x ↦ x 1) = P.map (X 1) := by
  have hXm : Measurable fun ω ↦ (X · ω) := .of_eval hX.measurable
  refine ⟨?_, fun ⟨hQ, hQ1⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨hX.of_identDistrib measurable_pi_apply
      ⟨hXm.aemeasurable, aemeasurable_id', Measure.map_id'.symm⟩,
      Measure.map_map (measurable_pi_apply 1) hXm⟩
  · simpa only [Measure.map_id'] using hQ.map_path_eq hX hQ1

/-- A scaling identity in law for `a X_c` and `X₁` extends to all times jointly. -/
theorem map_path_scale (hX : IsLevyProcessInLaw X P) {a : ℝ} {c : ℝ≥0}
    (h : P.map (fun ω ↦ a * X c ω) = P.map (X 1)) :
    P.map (fun ω t ↦ a * X (c * t) ω) = P.map (fun ω t ↦ X t ω) := by
  have hY : IsLevyProcessInLaw (fun t ω ↦ a * X (c * t) ω) P := by
    simpa using (hX.comp_const_mul c).affine 0 a
  exact hY.map_path_eq hX (by simpa using h)

end TauCeti.IsLevyProcessInLaw
