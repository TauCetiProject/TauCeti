/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Basic
public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Concat
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.InfinitelyDivisible.Representation
import TauCeti.Probability.LevyProcesses.Existence
import TauCeti.Probability.LevyProcesses.PathLaw
import TauCeti.Probability.LevyProcesses.StrongMarkov
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.SkorokhodSpace.Filtration
import TauCeti.Probability.Process.SkorokhodSpace.IndepIncrements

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
* `TauCeti.IsLevyProcessInLaw.strongMarkov_restart`: the strong Markov property for a random càdlàg
  path which is a Lévy process in law, adapted to a filtration whose past is independent of the
  future increments. Restarted at an almost surely finite stopping time of the right-continuous hull
  of the filtration, the path has the law of the original one and is independent of the past at this
  time.
* `TauCeti.IsLevyProcessInLaw.identDistrib_restart`,
  `TauCeti.IsLevyProcessInLaw.indepFun_stop_restart`: at a fixed time, with no filtration, the
  restarted path has the law of the original one and is independent of the stopped path.
* `TauCeti.IsLevyProcessInLaw.setLIntegral_prodMk_restart`: the strong Markov property as an
  identity for functions of the past and of the restarted path.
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

open Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'}

/-- **The law of a Lévy process on the Skorokhod space.** A random càdlàg path `Y` is a Lévy process
if and only if the coordinate process is a Lévy process under the law of `Y`. -/
theorem Measurable.isLevyProcess_map_cadlag_iff {Y : Ω → TauCeti.Cadlag ℝ} (hY : Measurable Y) :
    TauCeti.IsLevyProcess (fun t (x : TauCeti.Cadlag ℝ) ↦ x t) (P.map Y) ↔
      TauCeti.IsLevyProcess (fun t ω ↦ Y ω t) P := by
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
  refine Cadlag.measure_ext_of_eval dense_univ fun J _ ↦ ?_
  have hJ := Cadlag.measurable_finsetRestrict_eval (E := ℝ) J
  have hr : Measurable fun (x : ℝ≥0 → ℝ) (t : J) ↦ x t := by fun_prop
  simpa only [Measure.map_map hJ hYm, Measure.map_map hJ hYm',
    Measure.map_map hr (Measurable.of_eval hY.measurable),
    Measure.map_map hr (Measurable.of_eval hY'.measurable), comp_def] using
    congrArg (Measure.map fun (x : ℝ≥0 → ℝ) (t : J) ↦ x t) (hY.map_path_eq hY' h1)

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
  have hYm : Measurable Y := Cadlag.measurable_iff_eval.2 hY.measurable
  let R : Ω → Cadlag ℝ := fun ω ↦ Cadlag.restart (τ ω).untopA (Y ω)
  have hRm : Measurable R := Cadlag.measurable_restart₂.comp (hτ.measurable'.untopA.prodMk hYm)
  obtain ⟨hL, hlaw, hind⟩ : IsLevyProcessInLaw (fun t ω ↦ R ω t) P ∧
      P.map (fun ω t ↦ R ω t) = P.map (fun ω t ↦ Y ω t) ∧
      Indep (.comap (fun ω t ↦ R ω t) inferInstance) hτ.measurableSpace P := by
    simpa only [R, Cadlag.restart_apply] using
      hY.strongMarkov_rightCont
        (Cadlag.measurable_eval₂.comp ((hYm.comp measurable_snd).prodMk measurable_fst))
        (.of_forall fun ω ↦ (Y ω).isCadlag.isRightContinuous) hℱ hindep hτ hfin
  -- These statements concern the values of `R` at all times; pass to `R` as a random path.
  refine ⟨⟨hRm.aemeasurable, hYm.aemeasurable, ?_⟩,
    indep_of_indep_of_le_left hind (Measurable.comap_le ?_)⟩
  · have h1 := (IdentDistrib.mk (Measurable.of_eval hL.measurable).aemeasurable
      (Measurable.of_eval hY.measurable).aemeasurable hlaw).comp (measurable_pi_apply 1)
    exact hL.map_cadlag_eq hY h1.map_eq
  · let _ : MeasurableSpace Ω := .comap (fun ω t ↦ R ω t) inferInstance
    exact Cadlag.measurable_iff_eval.2 (measurable_pi_iff.1 (comap_measurable _))

/-- The strong Markov property on the Skorokhod space at a fixed time, for the natural
filtration. -/
private theorem IsLevyProcessInLaw.identDistrib_restart_and_indepFun_stop {Y : Ω → Cadlag ℝ}
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) (s : ℝ≥0) :
    IdentDistrib (fun ω ↦ Cadlag.restart s (Y ω)) Y P P ∧
      IndepFun (fun ω ↦ Cadlag.stop s (Y ω)) (fun ω ↦ Cadlag.restart s (Y ω)) P := by
  have := hY.isProbabilityMeasure
  let ℱ := Filtration.natural (fun t ω ↦ Y ω t) fun t ↦ (hY.measurable t).stronglyMeasurable
  have hℱ : StronglyAdapted ℱ fun t ω ↦ Y ω t := Filtration.stronglyAdapted_natural _
  have h := hY.strongMarkov_restart hℱ
    (fun _ _ hst ↦ hY.hasIndepIncrements.indep_comap_sub_natural _ hY.ae_eval_zero hst)
    (isStoppingTime_const ℱ.rightCont s) (ae_of_all _ fun _ ↦ WithTop.coe_ne_top)
  simp only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] at h
  refine ⟨h.1, ((IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right h.2 ?_)).symm⟩
  rw [IsStoppingTime.measurableSpace_const]
  exact (hℱ.adapted.measurable_cadlag_stop s).comap_le.trans (ℱ.le_rightCont s)

/-- **Restarting at a fixed time on the Skorokhod space.** Restarted at a fixed time `s`, a random
càdlàg path which is a Lévy process in law keeps its law on `D([0, ∞); ℝ)`. -/
theorem IsLevyProcessInLaw.identDistrib_restart {Y : Ω → Cadlag ℝ}
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) (s : ℝ≥0) :
    IdentDistrib (fun ω ↦ Cadlag.restart s (Y ω)) Y P P :=
  (hY.identDistrib_restart_and_indepFun_stop s).1

/-- **The Markov property at a fixed time on the Skorokhod space.** For a random càdlàg path which
is a Lévy process in law, the path stopped at a fixed time `s` is independent of the path restarted
at `s`. -/
theorem IsLevyProcessInLaw.indepFun_stop_restart {Y : Ω → Cadlag ℝ}
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) (s : ℝ≥0) :
    IndepFun (fun ω ↦ Cadlag.stop s (Y ω)) (fun ω ↦ Cadlag.restart s (Y ω)) P :=
  (hY.identDistrib_restart_and_indepFun_stop s).2

/-- **The strong Markov property on the Skorokhod space, with a parameter from the past.** Let the
random càdlàg path `Y`, adapted to `ℱ`, be a Lévy process in law with every increment `Y t - Y s`,
`s ≤ t`, independent of `ℱ s`, and let `τ` be an almost surely finite stopping time of the
right-continuous hull of `ℱ`, for instance of `ℱ` itself. On an event `A` of the σ-algebra of `τ`
for this hull, the integral of a nonnegative measurable function of the path restarted at `τ` and of
a random variable `Z` measurable for that σ-algebra is computed by replacing the restarted path by
an independent copy of `Y`. Where `τ = ⊤`, the fixed time `(⊤ : WithTop ℝ≥0).untopA` replaces
`τ`. -/
theorem IsLevyProcessInLaw.setLIntegral_prodMk_restart {Y : Ω → Cadlag ℝ}
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ : StronglyAdapted ℱ fun t ω ↦ Y ω t)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (fun ω ↦ Y ω t - Y ω s) inferInstance) (ℱ s) P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ.rightCont τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {S : Type*} [MeasurableSpace S] {Z : Ω → S} (hZ : Measurable[hτ.measurableSpace] Z)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {f : S × Cadlag ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in A, f (Z ω, Cadlag.restart (τ ω).untopA (Y ω)) ∂P =
      ∫⁻ ω in A, ∫⁻ ω', f (Z ω, Y ω') ∂P ∂P := by
  have := hY.isProbabilityMeasure
  have hYm : Measurable Y := Cadlag.measurable_iff_eval.2 hY.measurable
  obtain ⟨hlaw, hind⟩ := hY.strongMarkov_restart hℱ hindep hτ hfin
  rw [Probability.setLIntegral_comp_prodMk_of_indep hτ.measurableSpace_le hZ hlaw.aemeasurable_fst
    hind hA hf, hlaw.map_eq]
  exact lintegral_congr fun ω ↦ lintegral_map (hf.comp measurable_prodMk_left) hYm

/-- If the random càdlàg path `Y` is a Lévy process, then its law is the only measure on
`D([0, ∞); ℝ)` under which the coordinate process is a Lévy process with the law of `Y 1` at time
`1`. -/
theorem IsLevyProcess.eq_map_cadlag_iff {Y : Ω → Cadlag ℝ} (hY : IsLevyProcess (fun t ω ↦ Y ω t) P)
    {Q : Measure (Cadlag ℝ)} :
    Q = P.map Y ↔ IsLevyProcess (fun t (x : Cadlag ℝ) ↦ x t) Q ∧
      Q.map (fun x ↦ x 1) = P.map fun ω ↦ Y ω 1 := by
  have hYm : Measurable Y := Cadlag.measurable_iff_eval.2 hY.measurable
  refine ⟨?_, fun ⟨hQ, hQ1⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨hYm.isLevyProcess_map_cadlag_iff.2 hY, Measure.map_map (Cadlag.measurable_eval 1) hYm⟩
  · simpa only [Measure.map_id'] using
      hQ.toIsLevyProcessInLaw.map_cadlag_eq (Y := fun x ↦ x) hY.toIsLevyProcessInLaw hQ1

/-- **Lévy processes as laws on the Skorokhod space.** For every infinitely divisible law `ν` on `ℝ`
there is exactly one measure on `D([0, ∞); ℝ)` under which the coordinate process is a Lévy process
with law `ν` at time `1`. It is a probability measure, by
`TauCeti.IsLevyProcessInLaw.isProbabilityMeasure`. -/
theorem IsInfinitelyDivisible.existsUnique_levyLaw {ν : Measure ℝ} (hν : IsInfinitelyDivisible ν) :
    ∃! Q : Measure (Cadlag ℝ), IsLevyProcess (fun t (x : Cadlag ℝ) ↦ x t) Q ∧
      Q.map (fun x ↦ x 1) = ν := by
  obtain ⟨T, hT⟩ := hν.exists_hasLevyTriplet
  obtain ⟨P, -, hX, hXT⟩ := exists_isLevyProcessInLaw T
  obtain ⟨Y, -, hY, hYX⟩ := hX.exists_isLevyProcess_modification
  have hν1 : P.map (fun ω ↦ Y ω 1) = ν := (Measure.map_congr (hYX 1)).trans (hXT.measure_eq hT)
  subst hν1
  exact ⟨P.map Y, hY.eq_map_cadlag_iff.1 rfl, fun Q hQ ↦ hY.eq_map_cadlag_iff.2 hQ⟩

end TauCeti
