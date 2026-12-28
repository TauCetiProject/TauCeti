/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Basic
public import TauCeti.Probability.LevyProcesses.StrongMarkov
public import TauCeti.Probability.Process.SkorokhodSpace.Topology
import TauCeti.Probability.InfinitelyDivisible.Representation
import TauCeti.Probability.LevyProcesses.Existence
import TauCeti.Probability.LevyProcesses.PathLaw
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.SkorokhodSpace.Concat
import TauCeti.Probability.Process.SkorokhodSpace.IndepIncrements
import TauCeti.Probability.Process.SkorokhodSpace.Map.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Probability.Process.SkorokhodSpace.Modification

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
* `TauCeti.IsLevyProcessInLaw.identDistrib_cadlag_strongMarkov`: restarted at an almost surely
  finite stopping time, a random càdlàg path which is a Lévy process keeps its law.
* `TauCeti.IsLevyProcess.eq_map_cadlag_iff`: the law of a random càdlàg path `Y` which is a Lévy
  process is the only one under which the coordinate process is a Lévy process with the law of `Y 1`
  at time `1`.
* `TauCeti.IsInfinitelyDivisible.existsUnique_levyLaw`: existence and uniqueness of the law on
  `D([0, ∞); ℝ)` of the Lévy process with a given infinitely divisible law at time `1`.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorems 7.10 and 11.5 and
  Corollary 11.6.
-/

public section

open Function MeasureTheory ProbabilityTheory
open scoped NNReal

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
and let `τ` be an almost surely finite stopping time of the right-continuous hull of `ℱ`. A random
càdlàg path `Z` with `Z t = Y (τ + t) - Y τ` almost surely for every `t` has the law of `Y` on
`D([0, ∞); ℝ)`. The values of `Z` on the null event `{τ = ⊤}` do not matter. -/
theorem IsLevyProcessInLaw.identDistrib_cadlag_strongMarkov {Y Z : Ω → Cadlag ℝ}
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ : StronglyAdapted ℱ fun t ω ↦ Y ω t)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap ((fun ω ↦ Y ω t) - fun ω ↦ Y ω s) inferInstance) (ℱ s) P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ.rightCont τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hZ : ∀ t, ∀ᵐ ω ∂P, Z ω t = Y ω ((τ ω).untopA + t) - Y ω (τ ω).untopA) :
    IdentDistrib Z Y P P := by
  -- The law of the restarted path `Z'` is that of `Y`, and `Z = Z'` almost surely.
  let Z' (ω : Ω) : Cadlag ℝ := ((Y ω).shift (τ ω).untopA).map (· - Y ω (τ ω).untopA)
  have hZ' (ω : Ω) (t : ℝ≥0) : Z' ω t = Y ω ((τ ω).untopA + t) - Y ω (τ ω).untopA := by
    rw [Cadlag.map_apply _ (by fun_prop), Cadlag.shift_apply]
  have hae : Z' =ᵐ[P] Z :=
    dense_univ.cadlag_ae_eq fun t _ ↦ (hZ t).mono fun ω hω ↦ (hZ' ω t).trans hω.symm
  obtain ⟨hL, hlaw, -⟩ := hY.strongMarkov_rightCont (fun ω ↦ (Y ω).isCadlag.isRightContinuous)
    hℱ hindep hτ hfin
  simp only [← hZ'] at hL hlaw
  have h1 := (IdentDistrib.mk (Measurable.of_eval hL.measurable).aemeasurable
    (Measurable.of_eval hY.measurable).aemeasurable hlaw).comp (measurable_pi_apply 1)
  have hZm := (Cadlag.measurable_iff_eval.2 hL.measurable).aemeasurable (μ := P)
  exact ⟨hZm.congr hae, (Cadlag.measurable_iff_eval.2 hY.measurable).aemeasurable,
    (Measure.map_congr hae).symm.trans (hL.map_cadlag_eq hY h1.map_eq)⟩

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
