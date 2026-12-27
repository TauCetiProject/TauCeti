/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Concat
public import TauCeti.Probability.Process.SkorokhodSpace.Reversal
import TauCeti.Algebra.Order.Sub.Basic
import TauCeti.Probability.Independence.Process.HasIndepIncrements

/-!
# Time reversal of a Lévy process

Let `X` be a random càdlàg path which is a Lévy process in law. Reversed at a time `t`, its path
`TauCeti.Cadlag.reverseAt t X`, equal to `s ↦ X t - X ((t - s)-)` before `t` and frozen at `X t`
after, has at finitely many times the joint law of the path stopped at `t`, `s ↦ X (min s t)`
(`TauCeti.IsLevyProcessInLaw.identDistrib_reverseAt`). Since finite-dimensional laws determine
laws on path space (`TauCeti.Cadlag.measure_ext_of_eval`), the reversed path has the law of the
stopped path (`TauCeti.IsLevyProcessInLaw.map_reverseAt`). This is the duality lemma of
fluctuation theory (Bertoin, Lemma II.2). It transfers to the reversed path the law of every
measurable functional of the path on `[0, t]`, such as its supremum, its infimum or the time it
spends near its running supremum, which are not functions of the path at finitely many times.

The proof compares two processes started at `0` with independent increments. The increments read
backwards, `Y s = X t - X (t - s)`, have independent increments because reversing time preserves
them (`ProbabilityTheory.HasIndepIncrements.comp_antitone`), and the stopped path
`s ↦ X (min s t)` has them because monotone changes of time do. Over `s₁ ≤ s₂` both increments are
increments of `X` over intervals of length `min s₂ t - min s₁ t`, so they have the same law, and
`ProbabilityTheory.HasIndepIncrements.identDistrib_finset` identifies the finite-dimensional laws.
At each fixed time the reversed path agrees almost surely with `Y`, since a Lévy process has no
fixed jump times (`TauCeti.IsLevyProcessInLaw.ae_leftLim_eq`) and starts at `0`.

## References

* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, Lemma II.2.
* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, §1.1, p. 20.
-/

public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace TauCeti.IsLevyProcessInLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → Cadlag ℝ}

/-- **Duality of a Lévy process with its reversal**, in finite-dimensional laws: reversed at a
time `t`, a random càdlàg path which is a Lévy process in law has, at finitely many times, the
joint law of the path stopped at `t`. -/
theorem identDistrib_reverseAt (hX : IsLevyProcessInLaw (fun t ω ↦ X ω t) P) (t : ℝ≥0)
    (J : Finset ℝ≥0) :
    IdentDistrib (fun ω (s : J) ↦ Cadlag.reverseAt t (X ω) s) (fun ω (s : J) ↦ X ω (min s t))
      P P := by
  have hm := hX.measurable
  -- The increments of `X` read backwards from `t`.
  let Y : ℝ≥0 → Ω → ℝ := fun s ω ↦ X ω t - X ω (t - s)
  have hY : HasIndepIncrements Y P := by
    have h := (hX.hasIndepIncrements.comp_antitone (φ := fun s ↦ t - s)
      fun _ _ hab ↦ tsub_le_tsub_left hab t).neg.add_left fun ω ↦ X ω t
    simpa only [Y, Pi.neg_apply, ← sub_eq_add_neg] using h
  have hZ : HasIndepIncrements (fun s ω ↦ X ω (min s t)) P :=
    hX.hasIndepIncrements.comp_monotone fun _ _ hab ↦ min_le_min_right t hab
  have hlaw (s₁ s₂ : ℝ≥0) (h : s₁ ≤ s₂) : IdentDistrib (fun ω ↦ Y s₂ ω - Y s₁ ω)
      (fun ω ↦ X ω (min s₂ t) - X ω (min s₁ t)) P P := by
    simp only [Y, sub_sub_sub_cancel_left]
    exact hX.identDistrib_eval_sub_eval_sub (tsub_le_tsub_left h t) (min_le_min_right t h)
      tsub_tsub_tsub_eq_min_tsub_min
  have hfin := hY.identDistrib_finset hZ (fun _ ↦ (hm t).sub (hm _)) (fun _ ↦ hm _)
    (ae_of_all _ fun ω ↦ by simp [Y]) (by simpa using hX.ae_eval_zero) hlaw J
  refine IdentDistrib.trans ?_ hfin
  -- At each fixed time, the reversed path agrees almost surely with `Y`.
  have hae (s : ℝ≥0) : ∀ᵐ ω ∂P, Y s ω = Cadlag.reverseAt t (X ω) s := by
    rcases lt_or_ge s t with hst | hts
    · filter_upwards [hX.ae_leftLim_eq (t - s)] with ω hω
      rw [Cadlag.reverseAt_apply_of_lt _ hst]
      exact congrArg (X ω t - ·) hω.symm
    · filter_upwards [hX.ae_eval_zero] with ω hω
      simp [Y, Cadlag.reverseAt_apply_of_ge _ hts, tsub_eq_zero_of_le hts, hω]
  refine (IdentDistrib.of_ae_eq hfin.aemeasurable_fst ?_).symm
  filter_upwards [ae_all_iff.2 fun s : J ↦ hae s] with ω hω
  exact funext hω

/-- **Duality of a Lévy process with its reversal**: reversed at a time `t`, a random càdlàg path
which is a Lévy process in law has the law of the path stopped at `t`. Both are random càdlàg
paths, and finite-dimensional laws determine laws on path space. -/
theorem map_reverseAt (hX : IsLevyProcessInLaw (fun t ω ↦ X ω t) P) (t : ℝ≥0) :
    P.map (fun ω ↦ Cadlag.reverseAt t (X ω)) = P.map (fun ω ↦ Cadlag.stop t (X ω)) := by
  have hXm : Measurable X := Cadlag.measurable_iff_eval.2 hX.measurable
  have := hX.isProbabilityMeasure
  have hrev : Measurable fun ω ↦ Cadlag.reverseAt t (X ω) :=
    (Cadlag.measurable_reverseAt t).comp hXm
  have hstop : Measurable fun ω ↦ Cadlag.stop t (X ω) := (Cadlag.measurable_stop t).comp hXm
  refine Cadlag.measure_ext_of_eval dense_univ fun J _ ↦ ?_
  rw [Measure.map_map (Cadlag.measurable_finsetRestrict_eval J) hrev,
    Measure.map_map (Cadlag.measurable_finsetRestrict_eval J) hstop]
  simpa only [comp_def, Cadlag.stop_apply] using (hX.identDistrib_reverseAt t J).map_eq

end TauCeti.IsLevyProcessInLaw
