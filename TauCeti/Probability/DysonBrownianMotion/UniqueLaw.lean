/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.Basic
public import TauCeti.Probability.DysonBrownianMotion.Adapted
import TauCeti.Probability.Process.PathLaw.Continuous

/-!
# Uniqueness in law for the Dyson system

For a fixed parameter `β` and initial configuration `x`, the law of the driving noise determines
the law of any Dyson solution. By local uniform convergence of the truncated trajectories,
each solution agrees almost surely with the measurable `dysonSolutionMap` applied to the
initial configuration and scaled noise. Existence of solutions is not claimed.

## Main results

* `TauCeti.Probability.IsDysonSolution.identDistrib` gives equality in law for solutions with
  the same parameter and initial configuration when the driving noises have the same law.
* `TauCeti.Probability.IsDysonSolution.identDistrib_of_isBrownianVector`: uniqueness in law for
  the Dyson system driven by Brownian motion.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §4.3.1, Lemma 4.3.3 and Proposition 4.3.5.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace TauCeti.Probability

variable {n : ℕ} {x : Fin n → ℝ}

namespace IsDysonSolution

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {β : ℝ}
  {P : Measure Ω} {P' : Measure Ω'} {B : Fin n → ℝ≥0 → Ω → ℝ} {B' : Fin n → ℝ≥0 → Ω' → ℝ}
  {X : ℝ≥0 → Ω → Fin n → ℝ} {X' : ℝ≥0 → Ω' → Fin n → ℝ}

/-- For the same parameter and initial configuration, Dyson solutions whose driving noises
have the same law as processes also have the same law as processes. The two systems may live
on different measure spaces. -/
theorem identDistrib (hX : IsDysonSolution β n x P B X)
    (hX' : IsDysonSolution β n x P' B' X')
    (hB : IdentDistrib (fun ω i t ↦ B i t ω) (fun ω i t ↦ B' i t ω) P P') :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X' t ω) P P' := by
  -- The scaled noise, as a function of the noise.
  let c : (Fin n → ℝ≥0 → ℝ) → ℝ≥0 → Fin n → ℝ := fun b t i ↦ √(2 / (β * n)) * b i t
  have hc : Measurable c := .of_eval fun t ↦ .of_eval fun i ↦ by
    have hit : Measurable fun b : Fin n → ℝ≥0 → ℝ ↦ b i t :=
      (measurable_pi_apply t).comp (measurable_pi_apply i)
    exact hit.const_mul _
  have hcB := hB.comp hc
  obtain ⟨F, hFm, hF⟩ := exists_measurable_continuousMap_ae_eq
    (X := fun t ω ↦ c (fun i t ↦ B i t ω) t)
    (fun t ↦ (measurable_pi_apply t).comp_aemeasurable hcB.aemeasurable_fst)
    (hX.ae_isDysonPath.mono fun _ h ↦ h.continuous_driving)
  obtain ⟨F', hFm', hF'⟩ := exists_measurable_continuousMap_ae_eq
    (X := fun t ω ↦ c (fun i t ↦ B' i t ω) t)
    (fun t ↦ (measurable_pi_apply t).comp_aemeasurable hcB.aemeasurable_snd)
    (hX'.ae_isDysonPath.mono fun _ h ↦ h.continuous_driving)
  have hlaw : IdentDistrib F F' P P' := by
    refine ⟨hFm.aemeasurable, hFm'.aemeasurable, ContinuousMap.measure_ext_of_map_coeFun ?_⟩
    have hcoeF : DFunLike.coe ∘ F =ᵐ[P] c ∘ fun ω i t ↦ B i t ω := hF.mono fun ω hω ↦ funext hω
    have hcoeF' : DFunLike.coe ∘ F' =ᵐ[P'] c ∘ fun ω i t ↦ B' i t ω :=
      hF'.mono fun ω hω ↦ funext hω
    rw [Measure.map_map ContinuousMap.measurable_coeFun hFm,
      Measure.map_map ContinuousMap.measurable_coeFun hFm', Measure.map_congr hcoeF,
      Measure.map_congr hcoeF', hcB.map_eq]
  have hmap : Measurable fun w : C(ℝ≥0, Fin n → ℝ) ↦ dysonSolutionMap n x w :=
    .of_eval fun t ↦ measurable_dysonSolutionMap measurable_const fun s _ ↦
      ContinuousMap.measurable_eval s
  have hsol := hlaw.comp hmap
  refine ((IdentDistrib.of_ae_eq hsol.aemeasurable_fst ?_).symm.trans hsol).trans
    (IdentDistrib.of_ae_eq hsol.aemeasurable_snd ?_)
  · filter_upwards [hX.ae_isDysonPath, hF] with ω hω hFω
    have : IsDysonPath n x (F ω) (X · ω) := (funext hFω : (F ω : ℝ≥0 → Fin n → ℝ) = _) ▸ hω
    exact this.eq_dysonSolutionMap.symm
  · filter_upwards [hX'.ae_isDysonPath, hF'] with ω hω hFω
    have : IsDysonPath n x (F' ω) (X' · ω) := (funext hFω : (F' ω : ℝ≥0 → Fin n → ℝ) = _) ▸ hω
    exact this.eq_dysonSolutionMap.symm

/-- **Uniqueness in law for the Dyson system.** Two solutions with the same parameter and start,
each driven by an `n`-dimensional Brownian motion, have the same law as processes, also when they
live on different probability spaces. -/
theorem identDistrib_of_isBrownianVector (hX : IsDysonSolution β n x P B X)
    (hX' : IsDysonSolution β n x P' B' X') (hB : IsBrownianVector B P)
    (hB' : IsBrownianVector B' P') :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X' t ω) P P' :=
  hX.identDistrib hX' (hB.hasLaw_pi_brownianProjectiveLimit.identDistrib
    hB'.hasLaw_pi_brownianProjectiveLimit)

end IsDysonSolution

end TauCeti.Probability
