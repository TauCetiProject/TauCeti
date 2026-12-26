/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Probability.HasLaw
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Equality of invariant measures from a coupling

Two finite invariant measures agree if each compactly supported continuous test
takes asymptotically equal values on almost every pair of coupled orbits.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace MeasureTheory.MeasurePreserving

variable {X Ω : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [MeasurableSpace Ω] {π : Measure Ω} [IsFiniteMeasure π] {μ ν : Measure X} {f g : Ω → X}

/-- Two stationary marginals coincide if every compactly supported continuous
test has asymptotically equal values on the coupled points. -/
theorem eq_of_coupling_of_tendsto {T : X → X}
    (hμ : MeasurePreserving T μ μ)
    (hν : MeasurePreserving T ν ν) (hf : MeasurePreserving f π μ) (hg : MeasurePreserving g π ν)
    (hclose : ∀ H : CompactlySupportedContinuousMap X ℝ, ∀ᵐ p ∂π,
      Tendsto (fun n : ℕ ↦ H (T^[n] (f p)) - H (T^[n] (g p))) atTop (𝓝 0)) : μ = ν := by
  have : IsFiniteMeasure μ := hf.isFiniteMeasure
  have : IsFiniteMeasure ν := hg.isFiniteMeasure
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro H
  let u (n : ℕ) (p : Ω) := H (T^[n] (f p)) - H (T^[n] (g p))
  have hH : Continuous (H : X → ℝ) := H.continuous
  have h₁ (n : ℕ) : Integrable (fun p ↦ H (T^[n] (f p))) π :=
    ((hμ.iterate n).comp hf).integrable_comp_of_integrable
      (hH.integrable_of_hasCompactSupport H.hasCompactSupport)
  have h₂ (n : ℕ) : Integrable (fun p ↦ H (T^[n] (g p))) π :=
    ((hν.iterate n).comp hg).integrable_comp_of_integrable
      (hH.integrable_of_hasCompactSupport H.hasCompactSupport)
  obtain ⟨C, hC⟩ := H.hasCompactSupport.exists_bound_of_continuous hH
  have hu : Tendsto (fun n ↦ ∫ p, u n p ∂π) atTop (𝓝 (∫ _p, (0 : ℝ) ∂π)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C + C)
      (fun n ↦ ((h₁ n).sub (h₂ n)).aestronglyMeasurable) (integrable_const _) ?_ (hclose H)
    exact fun n ↦ Eventually.of_forall fun p ↦
      (norm_sub_le _ _).trans (add_le_add (hC _) (hC _))
  have hi (n : ℕ) : (∫ p, u n p ∂π) = (∫ x, H x ∂μ) - ∫ x, H x ∂ν := by
    unfold u
    rw [integral_sub (h₁ n) (h₂ n)]
    exact congrArg₂ (· - ·)
      (((hμ.iterate n).comp hf).hasLaw.integral_comp hH.aestronglyMeasurable)
      (((hν.iterate n).comp hg).hasLaw.integral_comp hH.aestronglyMeasurable)
  simp only [hi, integral_zero] at hu
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hu)

end MeasureTheory.MeasurePreserving
