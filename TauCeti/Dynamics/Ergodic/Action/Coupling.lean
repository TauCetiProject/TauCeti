/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Normed.Group.Bounded

public import TauCeti.Dynamics.Ergodic.Action.ExpandingAction
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import TauCeti.Topology.Algebra.GroupAction.CompactSupport
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Uniqueness from a coupling on contracting orbits

Suppose two invariant measures are the marginals of one finite measure.
If the coupled points lie almost surely on one contracting orbit, every
continuous test of compact support has the same integral on both marginals.
-/

public section

open MeasureTheory Filter MulAction
open scoped Topology

namespace TauCeti

variable {X Ω : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [MeasurableSpace Ω] {π : Measure Ω} [IsFiniteMeasure π]
  {μ ν : Measure X} {f g : Ω → X}

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [IsFiniteMeasure π] in
private theorem integral_comp_map {H : X → ℝ} (hh : Continuous H)
    (hf : MeasurePreserving f π μ) : ∫ p, H (f p) ∂π = ∫ x, H x ∂μ := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hh.aestronglyMeasurable]

/-- Two stationary marginals coincide if every compactly supported continuous
test has asymptotically equal values on the coupled points. -/
theorem eq_of_coupling_of_tendsto {T : X → X} (hμ : MeasurePreserving T μ μ)
    (hν : MeasurePreserving T ν ν) (hf : MeasurePreserving f π μ) (hg : MeasurePreserving g π ν)
    (hclose : ∀ H : CompactlySupportedContinuousMap X ℝ, ∀ᵐ p ∂π,
      Tendsto (fun n : ℕ ↦ H (T^[n] (f p)) - H (T^[n] (g p))) atTop (𝓝 0)) :
    μ = ν := by
  have : IsFiniteMeasure μ := hf.map_eq ▸ Measure.isFiniteMeasure_map π f
  have : IsFiniteMeasure ν := hg.map_eq ▸ Measure.isFiniteMeasure_map π g
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro H
  let u (n : ℕ) (p : Ω) := H (T^[n] (f p)) - H (T^[n] (g p))
  have hH : Continuous (H : X → ℝ) := H.continuous
  have h₁ (n : ℕ) : Integrable (fun p ↦ H (T^[n] (f p))) π :=
    (((hμ.iterate n).comp hf).integrable_comp hH.aestronglyMeasurable).mpr
      (hH.integrable_of_hasCompactSupport H.hasCompactSupport)
  have h₂ (n : ℕ) : Integrable (fun p ↦ H (T^[n] (g p))) π :=
    (((hν.iterate n).comp hg).integrable_comp hH.aestronglyMeasurable).mpr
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
    exact congrArg₂ (· - ·) (integral_comp_map hH ((hμ.iterate n).comp hf))
      (integral_comp_map hH ((hν.iterate n).comp hg))
  simp only [hi, integral_zero] at hu
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hu)

variable {V : Type*} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [MulAction V X] [ContinuousSMul V X]

/-- A coupling on the same leaf determines a unique invariant measure. -/
theorem ExpandingAction.eq_of_orbit_coupling (A : ExpandingAction μ V)
    (hν : MeasurePreserving A.T ν ν) (hf : MeasurePreserving f π μ)
    (hg : MeasurePreserving g π ν) (ho : ∀ᵐ p ∂π, g p ∈ orbit V (f p)) :
    μ = ν := by
  apply eq_of_coupling_of_tendsto A.preserving_symm (MeasurePreserving.symm A.T hν) hf hg
  intro H
  filter_upwards [ho] with p hp
  obtain ⟨v, hv⟩ := hp
  rw [← hv]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := H.hasCompactSupport.tendstoUniformly_comp_smul H.continuous (1 : V)
  filter_upwards [(A.contracting v).eventually (Metric.tendstoUniformly_iff.mp ht ε hε)]
    with n hn
  simpa [iterate_smul_of_equivariant A.equivariant_symm, Real.dist_eq, abs_sub_comm] using
    hn (A.T.symm^[n] (f p))

end TauCeti
