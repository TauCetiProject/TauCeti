/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Reflected
import TauCeti.Probability.LevyProcesses.Jump.Compensation
import TauCeti.Probability.LevyProcesses.Reversal
import TauCeti.Probability.LevyProcesses.Triplet
import TauCeti.Probability.Process.SkorokhodSpace.Extrema
import TauCeti.Probability.Process.SkorokhodSpace.Jump.PointMeasure

/-!
# The zero set of the drawdown of a Lévy process

Let `X` be a real Lévy process with running supremum `S t = sup_{[0,t]} X`. The excursions of `X`
below its supremum are read between the zeros of the drawdown `S - X`, the times at which `X` is at
its supremum, and the local time of `S - X` at `0` grows only on this zero set. This file proves two
almost sure properties of the zero set that the excursion theory of `S - X` rests on. The first
holds when `X` passes below `0` immediately, that is, when the first-passage time
`TauCeti.Cadlag.firstPassageBelow 0` of `X` strictly below `0` is almost surely `0`; the second
follows from the first. A spectrally positive Lévy process that is not a subordinator passes below
`0` immediately (Bertoin, Theorem VII.1, for `-X`), and so does every Lévy process for which
`P (X t < 0)` does not tend to `0` as `t ↓ 0`, by the zero-one law
`ProbabilityTheory.HasIndepIncrements.ae_firstPassage_zero_eq_zero_of_not_tendsto` applied to `-X`.

* **The zero set is Lebesgue-null** (`TauCeti.IsLevyProcessInLaw.ae_nnvolume_setOf_runningSup_eq`):
  almost surely, `X` is at its supremum only on a set of times of Lebesgue measure `0`. At a fixed
  time `t > 0`, `S t - X t` has the law of `-inf_{[0,t]} X`
  (`TauCeti.IsLevyProcessInLaw.identDistrib_runningSup_sub_eval`), which is almost surely positive
  because `X` passes below `0` before `t`. So `P (S t = X t) = 0` for every `t > 0`, and Fubini's
  theorem gives the null occupation.
* **No jump starts from the supremum**
  (`TauCeti.IsLevyProcess.ae_forall_eq_leftLim_of_leftLim_eq_leftLim_runningSup`): almost surely,
  whenever `X (u-) = S (u-)`, the process does not jump at `u`. The jumps of `X` have compensator
  `ds ν(dr)`, `ν` the Lévy measure
  (`TauCeti.IsLevyProcess.lintegral_jumpPointMeasure_stopBefore`), so the mean number of jumps at
  times `u` with `X (u-) = S (u-)` is `ν(ℝ \ {0})` times the mean Lebesgue measure of these times.
  They differ from the zeros of `S - X` only at the countably many times at which `X` or `S` jumps,
  so this measure is `0` when the zero set is null, and the product is `0` even when `ν` is
  infinite.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, §1.1.2, p. 20.
* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, Proposition VI.3 and
  Theorem VII.1.
-/

public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → Cadlag ℝ}

namespace IsLevyProcessInLaw

/-- **The zero set of the drawdown is Lebesgue-null.** Let the random càdlàg path `X` be a Lévy
process in law which almost surely passes below `0` immediately. Then almost surely the set of
times at which `X` equals its running supremum has Lebesgue measure `0`. -/
theorem ae_nnvolume_setOf_runningSup_eq (hX : IsLevyProcessInLaw (fun t ω ↦ X ω t) P)
    (h0 : ∀ᵐ ω ∂P, Cadlag.firstPassageBelow 0 (X ω) = 0) :
    ∀ᵐ ω ∂P, nnvolume {s | (X ω).runningSup s = X ω s} = 0 := by
  have := hX.isProbabilityMeasure
  have hXm : Measurable X := Cadlag.measurable_iff_eval.2 hX.measurable
  let A : Set (Ω × ℝ≥0) := {p | (X p.1).runningSup p.2 = X p.1 p.2}
  have hA : MeasurableSet A := measurableSet_eq_fun
    (Cadlag.measurable_eval₂.comp
      (((Cadlag.continuous_runningSup.measurable.comp hXm).comp measurable_fst).prodMk
        measurable_snd))
    (Cadlag.measurable_eval₂.comp ((hXm.comp measurable_fst).prodMk measurable_snd))
  -- At each time `t > 0`, the path is almost surely not at its supremum.
  have ht (t : ℝ≥0) (ht : t ≠ 0) : P ((fun ω ↦ (ω, t)) ⁻¹' A) = 0 := by
    have hlaw := (hX.identDistrib_runningSup_sub_eval t).measure_mem_eq
      (measurableSet_singleton (0 : ℝ))
    simp only [preimage, mem_singleton_iff, sub_eq_zero, neg_eq_zero] at hlaw
    rw [show (fun ω ↦ (ω, t)) ⁻¹' A = {ω | (X ω).runningSup t = X ω t} from rfl, hlaw,
      ← compl_mem_ae_iff]
    filter_upwards [h0] with ω hω
    obtain ⟨r, hrt, hr⟩ := Cadlag.firstPassageBelow_lt_iff.1
      (hω.trans_lt (ENNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)))
    rw [neg_zero] at hr
    exact ((Cadlag.pathInf_le _ zero_le (ENNReal.coe_le_coe.1 hrt.le)).trans_lt hr).ne
  have hprod : (P.prod nnvolume) A = 0 := by
    rw [Measure.prod_apply_symm hA]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have hne : ∀ᵐ t ∂nnvolume, t ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t ht0
    exact ht t ht0
  exact Measure.measure_ae_null_of_prod_null hprod

end IsLevyProcessInLaw

namespace IsLevyProcess

/-- At a time `u`, the path stopped strictly before `u` is at its running supremum exactly when the
left limits of the path and of its running supremum agree at `u`. -/
private theorem stopBefore_apply_self_eq_runningSup_iff (x : Cadlag ℝ) (u : ℝ≥0) :
    Cadlag.stopBefore u x u = (Cadlag.stopBefore u x).runningSup u ↔
      leftLim x u = leftLim x.runningSup u := by
  rw [Cadlag.runningSup_stopBefore, Cadlag.stopBefore_apply_of_le _ le_rfl,
    Cadlag.stopBefore_apply_of_le _ le_rfl, ENNReal.toNNReal_coe]

/-- If a càdlàg path is at its running supremum only on a Lebesgue-null set of times, then so are
the times at which the left limits of the path and of its running supremum agree: the two sets
differ only at the countably many times at which the path or its running supremum jumps. -/
private theorem nnvolume_setOf_leftLim_eq_leftLim_runningSup {x : Cadlag ℝ}
    (hx : nnvolume {s | x.runningSup s = x s} = 0) :
    nnvolume {s | leftLim x s = leftLim x.runningSup s} = 0 := by
  refine measure_mono_null (fun s hs ↦ ?_) (measure_union_null hx
    ((x.countable_setOf_not_continuousAt.union
      x.runningSup.countable_setOf_not_continuousAt).measure_zero nnvolume))
  by_cases hc : ContinuousAt x s ∧ ContinuousAt x.runningSup s
  · left
    rw [mem_ofPred_eq, ← hc.1.continuousWithinAt.leftLim_eq,
      ← hc.2.continuousWithinAt.leftLim_eq, hs.symm]
  · exact .inr (not_and_or.1 hc)

/-- **No jump of a Lévy process starts from its supremum.** Let the random càdlàg path `X` be a
Lévy process whose set of times at its running supremum is almost surely Lebesgue-null, for
instance one which passes below `0` immediately
(`TauCeti.IsLevyProcessInLaw.ae_nnvolume_setOf_runningSup_eq`). Then almost surely, at every time
`u` at which the left limits of `X` and of its running supremum agree, `X` does not jump. -/
theorem ae_forall_eq_leftLim_of_leftLim_eq_leftLim_runningSup
    (hX : IsLevyProcess (fun t ω ↦ X ω t) P)
    (hZ : ∀ᵐ ω ∂P, nnvolume {s | (X ω).runningSup s = X ω s} = 0) :
    ∀ᵐ ω ∂P, ∀ u, leftLim (X ω) u = leftLim (X ω).runningSup u → X ω u = leftLim (X ω) u := by
  obtain ⟨T, hT⟩ := hX.exists_hasLevyTriplet
  have hXm : Measurable X := Cadlag.measurable_iff_eval.2 hX.measurable
  -- Count the jumps at the times at which the path before the jump is at its supremum.
  let B : Set (ℝ≥0 × Cadlag ℝ × ℝ) := {p | p.2.1 p.1 = p.2.1.runningSup p.1 ∧ p.2.2 ≠ 0}
  have hy : Measurable fun p : ℝ≥0 × Cadlag ℝ × ℝ ↦ p.2.1 := measurable_fst.comp measurable_snd
  have hB : MeasurableSet B :=
    (measurableSet_eq_fun (Cadlag.measurable_eval₂.comp (hy.prodMk measurable_fst))
      (Cadlag.measurable_eval₂.comp
        ((Cadlag.continuous_runningSup.measurable.comp hy).prodMk measurable_fst))).inter
      ((measurableSet_singleton 0).compl.preimage (measurable_snd.comp measurable_snd))
  let G : ℝ≥0 → Cadlag ℝ → ℝ → ℝ≥0∞ := fun s y r ↦ B.indicator 1 (s, y, r)
  have hG : Measurable fun p : ℝ≥0 × Cadlag ℝ × ℝ ↦ G p.1 p.2.1 p.2.2 :=
    measurable_one.indicator hB
  have hcomp := hX.lintegral_jumpPointMeasure_stopBefore hT hG
  -- The compensator vanishes: the times with `X (s-) = S (s-)` are almost surely Lebesgue-null.
  have hzero : ∫⁻ ω, ∫⁻ s, ∫⁻ r, G s (Cadlag.stopBefore s (X ω)) r ∂T.levyMeasure ∂nnvolume ∂P =
      0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hZ] with ω hω
    refine (lintegral_congr_ae (ae_iff.2 (measure_mono_null (fun s hs ↦ ?_)
      (nnvolume_setOf_leftLim_eq_leftLim_runningSup hω)))).trans lintegral_zero
    by_contra h
    refine hs ?_
    have hG0 (r : ℝ) : G s (Cadlag.stopBefore s (X ω)) r = 0 := indicator_of_notMem
      (fun hr : (s, Cadlag.stopBefore s (X ω), r) ∈ B ↦
        h ((stopBefore_apply_self_eq_runningSup_iff _ _).1 hr.1)) _
    simp only [hG0, lintegral_zero]
  have hstop : Measurable fun p : ℝ≥0 × Cadlag ℝ ↦ Cadlag.stopBefore (p.1 : ℝ≥0∞) p.2 :=
    Cadlag.measurable_stopBefore₂.comp (measurable_coe_nnreal_ennreal.prodMap measurable_id)
  have hmeas : Measurable fun ω ↦
      ∫⁻ p, G p.1 (Cadlag.stopBefore p.1 (X ω)) p.2 ∂(X ω).jumpPointMeasure :=
    Cadlag.measurable_lintegral_jumpPointMeasure hXm <| hG.comp <|
      (measurable_fst.comp measurable_snd).prodMk ((hstop.comp
        ((measurable_fst.comp measurable_snd).prodMk (hXm.comp measurable_fst))).prodMk
          (measurable_snd.comp measurable_snd))
  -- So almost surely no such jump occurs.
  filter_upwards [(lintegral_eq_zero_iff hmeas).1 (hcomp.trans hzero)] with ω hω u hu
  rw [Pi.zero_apply, Cadlag.lintegral_jumpPointMeasure (X ω)
    (f := fun p ↦ G p.1 (Cadlag.stopBefore p.1 (X ω)) p.2)
    (hG.comp (measurable_fst.prodMk ((hstop.comp (measurable_fst.prodMk measurable_const)).prodMk
      measurable_snd)))
    (fun s ↦ by simp [G, B]), tsum_eq_zero_iff] at hω
  by_contra hne
  have hmem : (u, Cadlag.stopBefore u (X ω), X ω u - leftLim (X ω) u) ∈ B :=
    ⟨(stopBefore_apply_self_eq_runningSup_iff _ _).2 hu, sub_ne_zero.2 hne⟩
  exact one_ne_zero ((indicator_of_mem hmem 1).symm.trans (hω u))

end IsLevyProcess

end TauCeti
