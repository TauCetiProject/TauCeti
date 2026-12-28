/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.ReversedSupremum
import TauCeti.Algebra.Order.Sub.Basic
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Process.SkorokhodSpace.Extrema

/-!
# Time reversal of a Lévy process

Let `X` be a random càdlàg path which is a Lévy process in law. Reversed at a time `t`, its path
`TauCeti.Cadlag.reverseAt t X`, equal to `s ↦ X t - X ((t - s)-)` before `t` and frozen at `X t`
after, has the law of the path stopped at `t`, `TauCeti.Cadlag.stop t X`, on the Skorokhod space
`D([0, ∞); ℝ)` (`TauCeti.IsLevyProcessInLaw.identDistrib_reverseAt`, and
`TauCeti.IsLevyProcessInLaw.map_reverseAt` for the coordinate process under a law on paths). This
is the duality lemma of fluctuation theory (Bertoin, Lemma II.2).

Its first consequence compares the supremum with the infimum at a fixed time. With
`S t = sup_{[0,t]} X` and `I t = inf_{[0,t]} X`, the pair `(S t, X t)` has the law of
`(X t - I t, X t)` (`TauCeti.IsLevyProcessInLaw.identDistrib_runningSup_eval`), so the drawdown
`S t - X t` has the law of `-I t` (`TauCeti.IsLevyProcessInLaw.identDistrib_runningSup_sub_eval`)
(Bertoin, Proposition VI.3). Neither side is a function of the path at finitely many times, which
is why the equality of the laws of whole paths is needed.

The proof compares two processes started at `0` with independent increments. The increments read
backwards, `Y s = X t - X (t - s)`, have independent increments because reversing time preserves
them (`ProbabilityTheory.HasIndepIncrements.comp_antitone`), and the stopped path
`s ↦ X (min s t)` has them because monotone changes of time do. Over `s₁ ≤ s₂` both increments are
increments of `X` over intervals of length `min s₂ t - min s₁ t`, so they have the same law, and
`ProbabilityTheory.HasIndepIncrements.identDistrib_finset` identifies the finite-dimensional laws.
At each fixed time the reversed path agrees almost surely with `Y`, since a Lévy process has no
fixed jump times (`TauCeti.IsLevyProcessInLaw.ae_leftLim_eq`) and starts at `0`. Finite-dimensional
laws determine a law on the Skorokhod space (`TauCeti.Cadlag.measure_ext_of_eval`). At the
reversal time, the reversed path has running supremum `X t - I t` whenever `X` starts at `0` and
does not jump at `t` (`TauCeti.Cadlag.runningSup_reverseAt_self`), which holds almost surely.

## References

* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, Lemma II.2 and
  Proposition VI.3.
* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, §1.1, p. 20.
-/

public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace TauCeti.IsLevyProcessInLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → Cadlag ℝ}

/-- Reversed at a time `t`, a random càdlàg path which is a Lévy process in law has, at finitely
many times, the joint law of the path stopped at `t`. -/
private theorem identDistrib_reverseAt_finset (hX : IsLevyProcessInLaw (fun t ω ↦ X ω t) P)
    (t : ℝ≥0) (J : Finset ℝ≥0) :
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
which is a Lévy process in law has the law of the path stopped at `t` on the Skorokhod space. -/
theorem identDistrib_reverseAt (hX : IsLevyProcessInLaw (fun t ω ↦ X ω t) P) (t : ℝ≥0) :
    IdentDistrib (fun ω ↦ Cadlag.reverseAt t (X ω)) (fun ω ↦ Cadlag.stop t (X ω)) P P := by
  have := hX.isProbabilityMeasure
  have hXm : Measurable X := Cadlag.measurable_iff_eval.2 hX.measurable
  have hrev : Measurable fun ω ↦ Cadlag.reverseAt t (X ω) :=
    (Cadlag.measurable_reverseAt t).comp hXm
  have hstop : Measurable fun ω ↦ Cadlag.stop t (X ω) := (Cadlag.measurable_stop t).comp hXm
  refine ⟨hrev.aemeasurable, hstop.aemeasurable,
    Cadlag.measure_ext_of_eval dense_univ fun J _ ↦ ?_⟩
  have hJ := Cadlag.measurable_finsetRestrict_eval (E := ℝ) J
  rw [Measure.map_map hJ hrev, Measure.map_map hJ hstop]
  simpa only [comp_def, Cadlag.stop_apply] using (identDistrib_reverseAt_finset hX t J).map_eq

/-- **Duality of a Lévy process with its reversal**, for the coordinate process under a law `Q` on
the Skorokhod space: reversal at `t` maps `Q` to the law of the path stopped at `t`. -/
theorem map_reverseAt {Q : Measure (Cadlag ℝ)} (hQ : IsLevyProcessInLaw (fun t x ↦ x t) Q)
    (t : ℝ≥0) : Q.map (Cadlag.reverseAt t) = Q.map (Cadlag.stop t) :=
  (identDistrib_reverseAt (X := id) hQ t).map_eq

/-- **The supremum and the infimum at a fixed time.** For a random càdlàg path `X` which is a Lévy
process in law, the pair of its running supremum and its value at `t` has the law of the pair
`(X t - inf_{[0,t]} X, X t)`. -/
theorem identDistrib_runningSup_eval (hX : IsLevyProcessInLaw (fun t ω ↦ X ω t) P) (t : ℝ≥0) :
    IdentDistrib (fun ω ↦ ((X ω).runningSup t, X ω t))
      (fun ω ↦ (X ω t - (X ω).pathInf 0 t, X ω t)) P P := by
  let F : Cadlag ℝ → ℝ × ℝ := fun y ↦ (y.runningSup t, y t)
  have hF : Measurable F :=
    ((Cadlag.measurable_eval t).comp Cadlag.continuous_runningSup.measurable).prodMk
      (Cadlag.measurable_eval t)
  have h := (hX.identDistrib_reverseAt t).comp hF
  simp only [F, comp_def, Cadlag.runningSup_stop, Cadlag.stop_apply, min_self] at h
  refine h.symm.trans (IdentDistrib.of_ae_eq h.aemeasurable_fst ?_)
  filter_upwards [hX.ae_leftLim_eq t, hX.ae_eval_zero] with ω hl h0
  rw [Cadlag.runningSup_reverseAt_self hl.le h0, Cadlag.reverseAt_apply_of_ge _ le_rfl]

/-- **The drawdown at a fixed time has the law of the negated infimum.** For a random càdlàg path
`X` which is a Lévy process in law, `sup_{[0,t]} X - X t` has the law of `-inf_{[0,t]} X`. -/
theorem identDistrib_runningSup_sub_eval (hX : IsLevyProcessInLaw (fun t ω ↦ X ω t) P)
    (t : ℝ≥0) :
    IdentDistrib (fun ω ↦ (X ω).runningSup t - X ω t) (fun ω ↦ -(X ω).pathInf 0 t) P P := by
  have h :=
    (hX.identDistrib_runningSup_eval t).comp (u := fun p : ℝ × ℝ ↦ p.1 - p.2) (by fun_prop)
  simpa only [comp_def, sub_sub_cancel_left] using h

end TauCeti.IsLevyProcessInLaw
