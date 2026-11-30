/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.DiscRealTraceGauge
public import TauCeti.Analysis.Sobolev.W1p.Infinity

/-!
# Endpoint checks for the real-trace disc kernel

At exponent one the perturbed equation has a nonzero Sobolev solution with zero imaginary
frontier trace. At exponent two the constant one leaves the kernel under the perturbation.
At exponent infinity the distance to the complement vanishes on the unit circle and gives an
imaginary component outside the required zero-boundary Sobolev submodule.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti.Examples.DiscRealTraceGauge

open TauCeti.DiscRealTraceGauge

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

example : ∃ u : RealTracePair 1, u ≠ 0 ∧ Solves 1 u ∧
    (pairValue u =ᵐ[volume.restrict (unitBallOpens ℂ : Set ℂ)]
      fun z : ℂ ↦ (Real.exp (-2 * z.re) : ℂ)) ∧
    frontierTraceL (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) u.2.val = 0 :=
  exists_nonzero_solves_one_frontier (by norm_num)

example :
    Solves 0 (constantOne (p := 2)) ∧ ¬ Solves 1 (constantOne (p := 2)) :=
  ⟨solves_zero_constantOne, not_solves_one_constantOne⟩

example : ∃ u : W1p volume (unitBallOpens ℂ) (⊤ : ℝ≥0∞),
    (W1p.value u =ᵐ[volume.restrict (unitBallOpens ℂ : Set ℂ)]
      fun z ↦ infDist z (unitBallOpens ℂ : Set ℂ)ᶜ) ∧
    Continuous (fun z ↦ infDist z (unitBallOpens ℂ : Set ℂ)ᶜ) ∧
    (∀ z ∈ frontier (unitBallOpens ℂ : Set ℂ), infDist z (unitBallOpens ℂ : Set ℂ)ᶜ = 0) ∧
    u ∉ w1p0Submodule volume (unitBallOpens ℂ) ⊤ := by
  have hb : Bornology.IsBounded (unitBallOpens ℂ : Set ℂ) := by
    rw [coe_unitBallOpens]
    exact isBounded_ball
  obtain ⟨u, hu⟩ := W1p.exists_value_ae_eq_infDist_compl (mu := volume) hb
  have hproper : (unitBallOpens ℂ : Set ℂ) ≠ univ := by
    intro h
    have hone : (1 : ℂ) ∈ (unitBallOpens ℂ : Set ℂ) := by
      rw [h]
      exact mem_univ _
    have hlt := mem_unitBallOpens.1 hone
    rw [norm_one] at hlt
    exact (lt_irrefl 1) hlt
  refine ⟨u, hu, (lipschitz_infDist_pt _).continuous, ?_,
    W1p.notMem_w1p0Submodule_of_value_ae_eq_infDist_compl
      ⟨0, zero_mem_unitBallOpens ℂ⟩ hproper hu⟩
  intro z hz
  have hs : z ∈ sphere (0 : ℂ) 1 := by
    rwa [coe_unitBallOpens, frontier_ball 0 one_ne_zero] at hz
  apply infDist_zero_of_mem
  rw [mem_compl_iff, coe_unitBallOpens, mem_ball, mem_sphere.1 hs]
  exact lt_irrefl _

end TauCeti.Examples.DiscRealTraceGauge
