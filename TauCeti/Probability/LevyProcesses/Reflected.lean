/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.ReflectFrom
import TauCeti.Data.ENNReal.Operations
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.Stopping

/-!
# The strong Markov property of a Lévy process reflected at its running infimum

Let the random càdlàg path `Y` be a Lévy process, `I` its running infimum and `Y - I` the path
reflected at its running infimum (`TauCeti.Cadlag.reflected`). After a time `τ`, the reflected path
is the restarted path `t ↦ Y (τ + t) - Y τ` reflected from the current height `Y τ - I τ`
(`TauCeti.Cadlag.reflected_add`). Let `Y` be adapted to a filtration `ℱ` with every increment
`Y t - Y s`, `s ≤ t`, independent of `ℱ s`, and let `τ` be a stopping time of `ℱ`. Where `τ` is
finite, the restarted path is independent of the past at `τ` and has the law of `Y`. Hence `Y - I`
is a strong Markov process: given the past at `τ`, the path of `Y - I` after `τ` is distributed as a
copy of `Y` reflected from the height `Y τ - I τ` (`TauCeti.Cadlag.reflectFrom`). Where this height
is `0`, the pair of `Y - I` and of the increments of `I` starts afresh. This is proved at stopping
times of the right-continuous hull `ℱ.rightCont`. They include the stopping times of `ℱ` and the
first-passage times below a level, which may be infinite with positive probability.

This holds for every Lévy process. It is mostly used when `Y` is spectrally positive, that is, has
no negative jumps and is not a subordinator: then `-I` is almost surely continuous and serves as a
local time at `0` of `Y - I`, with the first-passage times as its inverse
(`TauCeti.IsSpectrallyPositive.runningInf_isLocalTime`).

## Main results

* `TauCeti.IsLevyProcessInLaw.reflected_strongMarkov`: the strong Markov property of `Y - I`.
* `TauCeti.IsLevyProcessInLaw.reflected_runningInf_strongMarkov_of_eq_zero`: on an event of the past
  where `τ` is finite and `Y - I` vanishes at `τ`, the path of `Y - I` after `τ` and the increments
  of `I` after `τ` are jointly a copy of `(Y - I, I)` independent of the past.
* `TauCeti.IsLevyProcessInLaw.reflected_runningInf_strongMarkov_firstPassageBelow`: the case of the
  first-passage time below a level.
* `TauCeti.IsLevyProcessInLaw.setLIntegral_firstPassageBelow_mul_restart`: the path `Y` restarted
  at its first-passage time below a level, on the event that this time is finite, is a copy of `Y`
  independent of this time.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, §1.1.2, p. 20.
* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, Proposition VI.1 (for the dual
  process `-X`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.IsLevyProcessInLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → Cadlag ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}

/-- **The strong Markov property of a Lévy process reflected at its running infimum.** Let the
random càdlàg path `Y`, adapted to `ℱ`, be a Lévy process in law with every increment `Y t - Y s`,
`s ≤ t`, independent of `ℱ s`, and let `τ` be a stopping time of the right-continuous hull of `ℱ`,
for instance of `ℱ` itself. On every event `A` of the σ-algebra of `τ` on which `τ` is almost surely
finite, the integral of a nonnegative Borel function `G` on the Skorokhod space at the reflected
path after `τ` is that of `G` at an independent copy of `Y` reflected from the height of the
reflected path at `τ`. -/
theorem reflected_strongMarkov (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P)
    (hℱ : StronglyAdapted ℱ fun t ω ↦ Y ω t)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (fun ω ↦ Y ω t - Y ω s) inferInstance) (ℱ s) P)
    (hτ : IsStoppingTime ℱ.rightCont τ) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hfin : ∀ᵐ ω ∂P.restrict A, τ ω ≠ ⊤) {G : Cadlag ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω in A, G (Cadlag.shift (τ ω).untopA (Cadlag.reflected (Y ω))) ∂P =
      ∫⁻ ω in A, ∫⁻ ω', G (Cadlag.reflectFrom (Cadlag.reflected (Y ω) (τ ω).untopA) (Y ω'))
        ∂P ∂P := by
  have hadapt : Adapted ℱ.rightCont fun t ω ↦ Cadlag.reflected (Y ω) t := fun t ↦
    (hℱ.adapted.cadlag_reflected t).mono (ℱ.le_rightCont t) le_rfl
  -- The height of the reflected path at `τ` belongs to the past at `τ`.
  have hZ : Measurable[hτ.measurableSpace] fun ω ↦ Cadlag.reflected (Y ω) (τ ω).untopA := by
    simpa +unfoldPartialApp only [stoppedValue] using measurable_stoppedValue
      (hadapt.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
        fun ω ↦ (Cadlag.reflected (Y ω)).isCadlag.isRightContinuous) hτ
  have hshift (ω : Ω) : Cadlag.shift (τ ω).untopA (Cadlag.reflected (Y ω)) =
      Cadlag.reflectFrom (Cadlag.reflected (Y ω) (τ ω).untopA)
        (Cadlag.restart (τ ω).untopA (Y ω)) :=
    Cadlag.ext fun t ↦ by rw [Cadlag.shift_apply, Cadlag.reflected_add]
  simpa only [hshift, Function.comp_apply] using
    hY.setLIntegral_prodMk_restart hℱ hindep hτ hZ hA hfin (hG.comp Cadlag.measurable_reflectFrom₂)

/-- **The reflected process and the running infimum start afresh from the zeros of the reflected
process.** Let the random càdlàg path `Y`, adapted to `ℱ`, be a Lévy process in law with every
increment `Y t - Y s`, `s ≤ t`, independent of `ℱ s`, and let `τ` be a stopping time of the
right-continuous hull of `ℱ`, for instance of `ℱ` itself. Let `A` be an event of the σ-algebra of
`τ` on which `τ` is almost surely finite and the reflected path almost surely vanishes at `τ`. On
`A`, the reflected path after `τ` and the increments of the running infimum after `τ` have together
the law of the whole reflected path and running infimum, times the probability of `A`: they are
independent of the past at `τ`. -/
theorem reflected_runningInf_strongMarkov_of_eq_zero
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) (hℱ : StronglyAdapted ℱ fun t ω ↦ Y ω t)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (fun ω ↦ Y ω t - Y ω s) inferInstance) (ℱ s) P)
    (hτ : IsStoppingTime ℱ.rightCont τ) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hfin : ∀ᵐ ω ∂P.restrict A, τ ω ≠ ⊤)
    (h0 : ∀ᵐ ω ∂P.restrict A, Cadlag.reflected (Y ω) (τ ω).untopA = 0)
    {G : Cadlag ℝ × Cadlag ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω in A, G (Cadlag.shift (τ ω).untopA (Cadlag.reflected (Y ω)),
        Cadlag.restart (τ ω).untopA (Cadlag.runningInf (Y ω))) ∂P =
      P A * ∫⁻ ω, G (Cadlag.reflected (Y ω), Cadlag.runningInf (Y ω)) ∂P := by
  have hf : Measurable fun p : Unit × Cadlag ℝ ↦
      G (Cadlag.reflected p.2, Cadlag.runningInf p.2) :=
    hG.comp <| (Cadlag.measurable_reflected.comp measurable_snd).prodMk
      (Cadlag.measurable_runningInf.comp measurable_snd)
  calc ∫⁻ ω in A, G (Cadlag.shift (τ ω).untopA (Cadlag.reflected (Y ω)),
        Cadlag.restart (τ ω).untopA (Cadlag.runningInf (Y ω))) ∂P
      = ∫⁻ ω in A, G (Cadlag.reflected (Cadlag.restart (τ ω).untopA (Y ω)),
          Cadlag.runningInf (Cadlag.restart (τ ω).untopA (Y ω))) ∂P :=
        lintegral_congr_ae <| h0.mono fun ω h ↦ congrArg G <| Prod.ext
          (Cadlag.ext fun t ↦ by
            rw [Cadlag.shift_apply, Cadlag.reflected_add_of_reflected_eq_zero h])
          (Cadlag.ext fun t ↦ by
            rw [Cadlag.restart_apply, Cadlag.runningInf_add_of_reflected_eq_zero h,
              add_sub_cancel_left])
    _ = ∫⁻ _ in A, ∫⁻ ω, G (Cadlag.reflected (Y ω), Cadlag.runningInf (Y ω)) ∂P ∂P :=
        hY.setLIntegral_prodMk_restart hℱ hindep hτ (Z := fun _ ↦ ()) measurable_const hA hfin hf
    _ = P A * ∫⁻ ω, G (Cadlag.reflected (Y ω), Cadlag.runningInf (Y ω)) ∂P := by
        rw [setLIntegral_const, mul_comm]

/-- That the first-passage time below `-a` is finite is an event of its stopped σ-algebra. -/
private theorem measurableSet_firstPassageBelow_ne_top {a : ℝ}
    (hT : IsStoppingTime ℱ fun ω ↦ Cadlag.firstPassageBelow a (Y ω)) :
    MeasurableSet[hT.measurableSpace] {ω | Cadlag.firstPassageBelow a (Y ω) ≠ ⊤} :=
  -- Stopping times take values in `WithTop ℝ≥0`, which is `ℝ≥0∞` by definition.
  hT.measurableSet_lt_top.congr (Set.ext fun _ ↦ WithTop.lt_top_iff_ne_top)

/-- **The reflected process and the running infimum start afresh at first passage below a level.**
Let the random càdlàg path `Y`, adapted to `ℱ`, be a Lévy process in law with every increment
`Y t - Y s`, `s ≤ t`, independent of `ℱ s`, and let `T` be its first-passage time below `-a`. On the
part of an event of the σ-algebra of `T` where `T` is finite, the reflected path after `T` and the
increments of the running infimum after `T` have together the law of the whole reflected path and
running infimum, times the probability of this part. The time `T` may be infinite with positive
probability. -/
theorem reflected_runningInf_strongMarkov_firstPassageBelow
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) (hℱ : StronglyAdapted ℱ fun t ω ↦ Y ω t)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (fun ω ↦ Y ω t - Y ω s) inferInstance) (ℱ s) P) {a : ℝ} {A : Set Ω}
    (hA : MeasurableSet[(hℱ.adapted.isStoppingTime_firstPassageBelow a).measurableSpace] A)
    {G : Cadlag ℝ × Cadlag ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω in A ∩ {ω | Cadlag.firstPassageBelow a (Y ω) ≠ ⊤},
        G (Cadlag.shift (Cadlag.firstPassageBelow a (Y ω)).toNNReal (Cadlag.reflected (Y ω)),
          Cadlag.restart (Cadlag.firstPassageBelow a (Y ω)).toNNReal (Cadlag.runningInf (Y ω))) ∂P =
      P (A ∩ {ω | Cadlag.firstPassageBelow a (Y ω) ≠ ⊤}) *
        ∫⁻ ω, G (Cadlag.reflected (Y ω), Cadlag.runningInf (Y ω)) ∂P := by
  have hT := hℱ.adapted.isStoppingTime_firstPassageBelow a
  have hlt : MeasurableSet[hT.measurableSpace] {ω | Cadlag.firstPassageBelow a (Y ω) ≠ ⊤} :=
    measurableSet_firstPassageBelow_ne_top hT
  have hE := @MeasurableSet.inter _ hT.measurableSpace _ _ hA hlt
  have hmem := ae_restrict_of_forall_mem (μ := P) (hT.measurableSpace_le _ hE) fun _ hω ↦ hω.2
  have huntop := hmem.mono fun _ h ↦ ENNReal.untopA_eq_toNNReal h
  rw [← hY.reflected_runningInf_strongMarkov_of_eq_zero hℱ hindep hT hE hmem
    (huntop.mono fun ω h ↦ h ▸ Cadlag.reflected_firstPassageBelow a (Y ω)) hG]
  exact lintegral_congr_ae <| huntop.mono fun _ h ↦ by simp only [h]

/-- **A Lévy process starts afresh at first passage below a level.** Let the random càdlàg path `Y`
be a Lévy process in law, and let `T` be its first-passage time below `-a`. On the event that `T` is
finite, the path `t ↦ Y (T + t) - Y T` restarted at `T` has the law of `Y` and is independent of
`T`: the integral of a product of nonnegative functions of `T` and of the restarted path is a
product. The time `T` may be infinite with positive probability. -/
theorem setLIntegral_firstPassageBelow_mul_restart (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P)
    (a : ℝ) {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) {G : Cadlag ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω in {ω | Cadlag.firstPassageBelow a (Y ω) ≠ ⊤}, f (Cadlag.firstPassageBelow a (Y ω)) *
        G (Cadlag.restart (Cadlag.firstPassageBelow a (Y ω)).toNNReal (Y ω)) ∂P =
      (∫⁻ ω in {ω | Cadlag.firstPassageBelow a (Y ω) ≠ ⊤},
        f (Cadlag.firstPassageBelow a (Y ω)) ∂P) * ∫⁻ ω, G (Y ω) ∂P := by
  have hYm : Measurable Y := Cadlag.measurable_iff_eval.2 hY.measurable
  have hℱ := Filtration.stronglyAdapted_natural fun t ↦ (hY.measurable t).stronglyMeasurable
  have hT := hℱ.adapted.isStoppingTime_firstPassageBelow a
  have hA : MeasurableSet[hT.measurableSpace] {ω | Cadlag.firstPassageBelow a (Y ω) ≠ ⊤} :=
    measurableSet_firstPassageBelow_ne_top hT
  have hA' := hT.measurableSpace_le _ hA
  have h := hY.setLIntegral_prodMk_restart hℱ
    (fun _ _ ↦ hY.hasIndepIncrements.indep_comap_sub_natural _ hY.ae_eval_zero) hT
    hT.measurable.untopA hA (ae_restrict_of_forall_mem hA' fun _ h ↦ h)
    (f := fun p : ℝ≥0 × Cadlag ℝ ↦ f p.1 * G p.2) (by fun_prop)
  have hGY : Measurable fun ω ↦ G (Y ω) := hG.comp hYm
  have hfT : Measurable fun ω ↦ f (Cadlag.firstPassageBelow a (Y ω)) :=
    hf.comp ((Cadlag.measurable_firstPassageBelow a).comp hYm)
  simp only [lintegral_const_mul _ hGY] at h
  rw [← lintegral_mul_const _ hfT]
  refine (setLIntegral_congr_fun hA' fun ω hω ↦ ?_).trans
    (h.trans (setLIntegral_congr_fun hA' fun ω hω ↦ ?_)) <;>
  simp only [ENNReal.untopA_eq_toNNReal hω, ENNReal.coe_toNNReal hω]

end TauCeti.IsLevyProcessInLaw
