/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Basic
public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Concat
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Independence.RestrictedLaw
import TauCeti.Probability.Independence.Stopping
import TauCeti.Probability.InfinitelyDivisible.Representation
import TauCeti.Probability.LevyProcesses.Existence
import TauCeti.Probability.LevyProcesses.PathLaw
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.SkorokhodSpace.IndepIncrements
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Lévy processes as laws on the Skorokhod space

Every Lévy process in law has a càdlàg modification, which is a Lévy process. So a Lévy process can
be taken to be a random element of the Skorokhod space `D([0, ∞); ℝ)` (`TauCeti.Cadlag ℝ`), and the
law of this random element is determined by the law of the process at time `1`. For every
infinitely divisible law there is exactly one law on `D([0, ∞); ℝ)` under which the coordinate
process is a Lévy process with this law at time `1`.

## Main results

* `TauCeti.IsLevyProcessInLaw.exists_isLevyProcess_modification`: the càdlàg modification.
* `TauCeti.IsLevyProcess.exists_cadlag_ae_forall_eq`: a Lévy process agrees almost surely, at all
  times at once, with one all of whose paths are càdlàg.
* `Measurable.isLevyProcess_map_cadlag_iff`: a random càdlàg path is a Lévy process if and only if
  the coordinate process is one under its law.
* `TauCeti.IsLevyProcessInLaw.map_cadlag_eq`: the law of a random càdlàg path which is a Lévy
  process is determined by the law of its value at time `1`.
* `TauCeti.IsLevyProcessInLaw.hasLaw_restrict_restart`: the strong Markov property for a random
  càdlàg path which is a Lévy process in law, adapted to a filtration whose past is independent of
  the future increments. Let `τ` be a stopping time of the right-continuous hull of the filtration.
  On the part of an event of the past at `τ` where `τ` is finite, the path restarted at `τ` has the
  law of the original one.
* `TauCeti.IsLevyProcessInLaw.strongMarkov_restart`: if `τ` is almost surely finite, the restarted
  path has the law of the original one and is independent of the past at `τ`.
* `TauCeti.IsLevyProcessInLaw.identDistrib_restart`: restarted at a fixed time, the path has the law
  of the original one. Its independence of the stopped path is
  `ProbabilityTheory.HasIndepIncrements.indepFun_cadlag_stop_restart`.
* `TauCeti.IsLevyProcessInLaw.setLIntegral_prodMk_restart`: the strong Markov property as an
  identity for functions of the past and of the restarted path, on an event of the past where `τ`
  is almost surely finite.
* `TauCeti.IsLevyProcess.eq_map_cadlag_iff`: the law of a random càdlàg path `Y` which is a Lévy
  process is the only one under which the coordinate process is a Lévy process with the law of `Y 1`
  at time `1`.
* `TauCeti.IsInfinitelyDivisible.existsUnique_levyLaw`: existence and uniqueness of the law on
  `D([0, ∞); ℝ)` of the Lévy process with a given infinitely divisible law at time `1`.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorems 7.10, 11.5 and 40.10 and
  Corollary 11.6.
-/

public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'}

/-- **The law of a Lévy process on the Skorokhod space.** A random càdlàg path `Y` is a Lévy process
if and only if the coordinate process is a Lévy process under the law of `Y`. -/
theorem Measurable.isLevyProcess_map_cadlag_iff {Y : Ω → TauCeti.Cadlag ℝ} (hY : Measurable Y) :
    TauCeti.IsLevyProcess TauCeti.Cadlag.coord (P.map Y) ↔
      TauCeti.IsLevyProcess (fun t ω ↦ Y ω t) P := by
  rw [TauCeti.Cadlag.coord_def]
  have hYt := TauCeti.Cadlag.measurable_iff_eval.1 hY
  have hid : IdentDistrib (fun ω t ↦ Y ω t) (fun (x : TauCeti.Cadlag ℝ) t ↦ x t) P (P.map Y) := by
    have hpath : Measurable fun (x : TauCeti.Cadlag ℝ) t ↦ x t :=
      Measurable.of_eval TauCeti.Cadlag.measurable_eval
    exact ⟨(hpath.comp hY).aemeasurable, hpath.aemeasurable, (Measure.map_map hpath hY).symm⟩
  exact ⟨fun h ↦ ⟨h.toIsLevyProcessInLaw.of_identDistrib hYt hid.symm,
      .of_forall fun ω ↦ (Y ω).isCadlag⟩,
    fun h ↦ ⟨h.toIsLevyProcessInLaw.of_identDistrib TauCeti.Cadlag.measurable_eval hid,
      .of_forall fun x ↦ x.isCadlag⟩⟩

namespace TauCeti

/-- **Every Lévy process in law has a càdlàg modification** (Sato, Theorem 11.5). If `X` is a Lévy
process in law, there is a random element `Y` of the Skorokhod space, that is, a process all of
whose paths are càdlàg, which is a Lévy process and satisfies `Y t = X t` almost surely for every
time `t`. It is unique up to a null set by `Dense.cadlag_ae_eq`. -/
theorem IsLevyProcessInLaw.exists_isLevyProcess_modification {X : ℝ≥0 → Ω → ℝ}
    (hX : IsLevyProcessInLaw X P) :
    ∃ Y : Ω → Cadlag ℝ, Measurable Y ∧ IsLevyProcess (fun t ω ↦ Y ω t) P ∧
      ∀ t, (fun ω ↦ Y ω t) =ᵐ[P] X t := by
  obtain ⟨Y, hY, hYX⟩ :=
    hX.hasIndepIncrements.exists_cadlag_modification hX.aemeasurable hX.tendstoInMeasure
  exact ⟨Y, hY, ⟨hX.congr (Cadlag.measurable_iff_eval.1 hY) fun t ↦ (hYX t).symm,
    .of_forall fun ω ↦ (Y ω).isCadlag⟩, hYX⟩

/-- **A Lévy process is a random càdlàg path.** If `X` is a Lévy process, there is a random element
`Y` of the Skorokhod space, that is, a process all of whose paths are càdlàg, which is a Lévy
process and almost surely agrees with `X` at all times at once. So a statement about almost every
path of `X` may be proved under the assumption that every path is càdlàg. -/
theorem IsLevyProcess.exists_cadlag_ae_forall_eq {X : ℝ≥0 → Ω → ℝ} (hX : IsLevyProcess X P) :
    ∃ Y : Ω → Cadlag ℝ, Measurable Y ∧ IsLevyProcess (fun t ω ↦ Y ω t) P ∧
      ∀ᵐ ω ∂P, ∀ t, X t ω = Y ω t := by
  obtain ⟨Y, hYm, hY, hYX⟩ := hX.toIsLevyProcessInLaw.exists_isLevyProcess_modification
  exact ⟨Y, hYm, hY, indist_of_ae_isRightContinuous
    (hX.ae_isCadlag.mono fun _ h ↦ h.isRightContinuous)
    (.of_forall fun ω ↦ (Y ω).isCadlag.isRightContinuous) fun t ↦ (hYX t).symm⟩

/-- **The law at time `1` determines the law on the Skorokhod space.** Two random càdlàg paths, on
any two measure spaces, which are Lévy processes in law and have the same law at time `1`, have the
same law on `D([0, ∞); ℝ)`. -/
theorem IsLevyProcessInLaw.map_cadlag_eq {Y : Ω → Cadlag ℝ} {Y' : Ω' → Cadlag ℝ}
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) (hY' : IsLevyProcessInLaw (fun t ω ↦ Y' ω t) P')
    (h1 : P.map (fun ω ↦ Y ω 1) = P'.map fun ω ↦ Y' ω 1) : P.map Y = P'.map Y' := by
  have := hY.isProbabilityMeasure
  have hYm : Measurable Y := Cadlag.measurable_iff_eval.2 hY.measurable
  have hYm' : Measurable Y' := Cadlag.measurable_iff_eval.2 hY'.measurable
  have hc : Measurable fun (x : Cadlag ℝ) t ↦ x t := Measurable.of_eval Cadlag.measurable_eval
  refine Cadlag.measure_map_coe_injective ?_
  simpa only [Measure.map_map hc hYm, Measure.map_map hc hYm', comp_def] using
    hY.map_path_eq hY' h1

/-- **The strong Markov property on the Skorokhod space, at possibly infinite times.** Let the
random càdlàg path `Y`, adapted to `ℱ`, be a Lévy process in law with every increment `Y t - Y s`,
`s ≤ t`, independent of `ℱ s`, and let `τ` be a stopping time of the right-continuous hull of `ℱ`,
for instance of `ℱ` itself. On the part of an event `A` of the σ-algebra of `τ` where `τ` is finite,
the path `t ↦ Y (τ + t) - Y τ` restarted at `τ` has the law of `Y` on `D([0, ∞); ℝ)`, times the
probability of this part. -/
theorem IsLevyProcessInLaw.hasLaw_restrict_restart {Y : Ω → Cadlag ℝ}
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ : StronglyAdapted ℱ fun t ω ↦ Y ω t)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (fun ω ↦ Y ω t - Y ω s) inferInstance) (ℱ s) P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ.rightCont τ)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    HasLaw (fun ω ↦ Cadlag.restart (τ ω).untopA (Y ω)) (P (A ∩ {ω | τ ω ≠ ⊤}) • P.map Y)
      (P.restrict (A ∩ {ω | τ ω ≠ ⊤})) := by
  have := hY.isProbabilityMeasure
  have hYm : Measurable Y := Cadlag.measurable_iff_eval.2 hY.measurable
  have hrc (ω : Ω) : IsRightContinuous fun t ↦ Y ω t := (Y ω).isCadlag.isRightContinuous
  have hRm : Measurable fun ω ↦ Cadlag.restart (τ ω).untopA (Y ω) :=
    Cadlag.measurable_restart₂.comp (hτ.measurable'.untopA.prodMk hYm)
  have hE : MeasurableSet (A ∩ {ω | τ ω ≠ ⊤}) :=
    (hτ.measurableSpace_le _ hA).inter hτ.measurableSet_eq_top.compl
  -- First compare the values at all times, that is, laws on `ℝ≥0 → ℝ`.
  have hpath := (hτ.hasLaw_restrict_stoppedValue_add_const_sub_stoppedValue (.of_forall hrc)
    hY.hasLaw_shift (fun s ↦ hℱ.adapted.indep_comap_shift_sub_rightCont hindep
      (.of_forall fun ω ↦ hrc ω s)) hA).congr
    (Y := fun ω t ↦ Cadlag.restart (τ ω).untopA (Y ω) t) <|
    ae_restrict_of_forall_mem hE fun ω hω ↦ funext fun t ↦
      (Cadlag.restart_apply _ _ _).trans
        (stoppedValue_add_const_sub_stoppedValue (u := fun t ω ↦ Y ω t) t hω.2).symm
  -- These laws determine the laws on the Skorokhod space.
  have hc : Measurable fun (x : Cadlag ℝ) t ↦ x t := Measurable.of_eval Cadlag.measurable_eval
  refine ⟨hRm.aemeasurable, Cadlag.measure_map_coe_injective ?_⟩
  simpa only [Measure.map_smul _ hc.aemeasurable, Measure.map_map hc hRm, Measure.map_map hc hYm,
    comp_def] using hpath.map_eq

/-- **The strong Markov property on the Skorokhod space.** Let the random càdlàg path `Y`, adapted
to `ℱ`, be a Lévy process in law with every increment `Y t - Y s`, `s ≤ t`, independent of `ℱ s`,
and let `τ` be an almost surely finite stopping time of the right-continuous hull of `ℱ`, for
instance of `ℱ` itself. Then the path `t ↦ Y (τ + t) - Y τ` restarted at `τ` has the law of `Y` on
`D([0, ∞); ℝ)`, and it is independent of the σ-algebra of `τ`. Where `τ = ⊤`, the fixed time
`(⊤ : WithTop ℝ≥0).untopA` replaces `τ`. -/
theorem IsLevyProcessInLaw.strongMarkov_restart {Y : Ω → Cadlag ℝ}
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ : StronglyAdapted ℱ fun t ω ↦ Y ω t)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (fun ω ↦ Y ω t - Y ω s) inferInstance) (ℱ s) P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ.rightCont τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IdentDistrib (fun ω ↦ Cadlag.restart (τ ω).untopA (Y ω)) Y P P ∧
      Indep (.comap (fun ω ↦ Cadlag.restart (τ ω).untopA (Y ω)) inferInstance)
        hτ.measurableSpace P := by
  have := hY.isProbabilityMeasure
  have hYm : Measurable Y := Cadlag.measurable_iff_eval.2 hY.measurable
  have hlaw {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :=
    hY.hasLaw_restrict_restart hℱ hindep hτ hA
  have huniv : HasLaw (fun ω ↦ Cadlag.restart (τ ω).untopA (Y ω)) (P.map Y) P :=
    HasLaw.of_restrict_of_ae_mem (by simpa using hlaw .univ) hfin
  exact ⟨huniv.identDistrib (hasLaw_map hYm.aemeasurable),
    indep_comap_of_forall_hasLaw_restrict_inter hfin fun _ ↦ hlaw⟩

/-- **Restarting at a fixed time on the Skorokhod space.** Restarted at a fixed time `s`, a random
càdlàg path which is a Lévy process in law keeps its law on `D([0, ∞); ℝ)`. -/
theorem IsLevyProcessInLaw.identDistrib_restart {Y : Ω → Cadlag ℝ}
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) (s : ℝ≥0) :
    IdentDistrib (fun ω ↦ Cadlag.restart s (Y ω)) Y P P := by
  have := hY.isProbabilityMeasure
  let ℱ := Filtration.natural (fun t ω ↦ Y ω t) fun t ↦ (hY.measurable t).stronglyMeasurable
  have h := (hY.strongMarkov_restart (Filtration.stronglyAdapted_natural _)
    (fun _ _ hst ↦ hY.hasIndepIncrements.indep_comap_sub_natural _ hY.ae_eval_zero hst)
    (isStoppingTime_const ℱ.rightCont s) (ae_of_all _ fun _ ↦ WithTop.coe_ne_top)).1
  simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using h

/-- **The strong Markov property on the Skorokhod space, with a parameter from the past.** Let the
random càdlàg path `Y`, adapted to `ℱ`, be a Lévy process in law with every increment `Y t - Y s`,
`s ≤ t`, independent of `ℱ s`, and let `τ` be a stopping time of the right-continuous hull of `ℱ`,
for instance of `ℱ` itself. On an event `A` of the σ-algebra of `τ` for this hull on which `τ` is
almost surely finite, the integral of a nonnegative measurable function of the path restarted at `τ`
and of a random variable `Z` measurable for that σ-algebra is computed by replacing the restarted
path by an independent copy of `Y`. -/
theorem IsLevyProcessInLaw.setLIntegral_prodMk_restart {Y : Ω → Cadlag ℝ}
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ : StronglyAdapted ℱ fun t ω ↦ Y ω t)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (fun ω ↦ Y ω t - Y ω s) inferInstance) (ℱ s) P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ.rightCont τ)
    {S : Type*} [MeasurableSpace S] {Z : Ω → S} (hZ : Measurable[hτ.measurableSpace] Z)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hfin : ∀ᵐ ω ∂P.restrict A, τ ω ≠ ⊤) {f : S × Cadlag ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in A, f (Z ω, Cadlag.restart (τ ω).untopA (Y ω)) ∂P =
      ∫⁻ ω in A, ∫⁻ ω', f (Z ω, Y ω') ∂P ∂P := by
  have := hY.isProbabilityMeasure
  have hYm : Measurable Y := Cadlag.measurable_iff_eval.2 hY.measurable
  have hZm : Measurable Z := hZ.mono hτ.measurableSpace_le le_rfl
  have hRm : Measurable fun ω ↦ Cadlag.restart (τ ω).untopA (Y ω) :=
    Cadlag.measurable_restart₂.comp (hτ.measurable'.untopA.prodMk hYm)
  -- Up to a null set, `A` is its part on which `τ` is finite.
  have hAfin : P.restrict (A ∩ {ω | τ ω ≠ ⊤}) = P.restrict A := by
    have h := Measure.restrict_restrict (μ := P) (t := A) hτ.measurableSet_eq_top.compl
    rw [inter_comm]
    exact h.symm.trans (Measure.restrict_eq_self_of_ae_mem hfin)
  have hjoint := map_restrict_prodMk_eq_prod_of_forall_hasLaw_restrict_inter hτ.measurableSpace_le
    (fun _ ↦ hY.hasLaw_restrict_restart hℱ hindep hτ) hZ hA
  rw [hAfin] at hjoint
  rw [← lintegral_map hf (hZm.prodMk hRm), hjoint, lintegral_prod _ hf.aemeasurable,
    lintegral_map hf.lintegral_prod_right' hZm]
  exact lintegral_congr fun ω ↦ lintegral_map (hf.comp measurable_prodMk_left) hYm

/-- If the random càdlàg path `Y` is a Lévy process, then its law is the only measure on
`D([0, ∞); ℝ)` under which the coordinate process is a Lévy process with the law of `Y 1` at time
`1`. -/
theorem IsLevyProcess.eq_map_cadlag_iff {Y : Ω → Cadlag ℝ} (hY : IsLevyProcess (fun t ω ↦ Y ω t) P)
    {Q : Measure (Cadlag ℝ)} :
    Q = P.map Y ↔ IsLevyProcess Cadlag.coord Q ∧
      Q.map (Cadlag.coord 1) = P.map fun ω ↦ Y ω 1 := by
  have hYm : Measurable Y := Cadlag.measurable_iff_eval.2 hY.measurable
  refine ⟨?_, fun ⟨hQ, hQ1⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨hYm.isLevyProcess_map_cadlag_iff.2 hY, by
      rw [Cadlag.coord_def]
      exact Measure.map_map (Cadlag.measurable_eval 1) hYm⟩
  · rw [Cadlag.coord_def] at hQ hQ1
    simpa only [Measure.map_id'] using
      hQ.toIsLevyProcessInLaw.map_cadlag_eq (Y := fun x ↦ x) hY.toIsLevyProcessInLaw hQ1

/-- **Lévy processes as laws on the Skorokhod space.** For every infinitely divisible law `ν` on `ℝ`
there is exactly one measure on `D([0, ∞); ℝ)` under which the coordinate process is a Lévy process
with law `ν` at time `1`. It is a probability measure, by
`TauCeti.IsLevyProcessInLaw.isProbabilityMeasure`. -/
theorem IsInfinitelyDivisible.existsUnique_levyLaw {ν : Measure ℝ} (hν : IsInfinitelyDivisible ν) :
    ∃! Q : Measure (Cadlag ℝ), IsLevyProcess Cadlag.coord Q ∧
      Q.map (Cadlag.coord 1) = ν := by
  obtain ⟨T, hT⟩ := hν.exists_hasLevyTriplet
  obtain ⟨P, -, hX, hXT⟩ := exists_isLevyProcessInLaw T
  obtain ⟨Y, -, hY, hYX⟩ := hX.exists_isLevyProcess_modification
  have hν1 : P.map (fun ω ↦ Y ω 1) = ν := (Measure.map_congr (hYX 1)).trans (hXT.measure_eq hT)
  subst hν1
  exact ⟨P.map Y, hY.eq_map_cadlag_iff.1 rfl, fun Q hQ ↦ hY.eq_map_cadlag_iff.2 hQ⟩

end TauCeti
