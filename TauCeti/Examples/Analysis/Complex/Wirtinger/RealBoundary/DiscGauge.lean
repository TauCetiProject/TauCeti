/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.RealBoundary.DiscGauge
public import TauCeti.Analysis.Sobolev.W1p.Infinity

/-!
# Endpoint checks for the real-trace disc kernel

At exponent one the perturbed equation with `t = 1` has a nonzero Sobolev solution with zero
imaginary frontier trace. At exponent two the constant one leaves the kernel under any nonzero
perturbation.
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
      fun z : ℂ ↦ (Real.exp (-2 * 1 * z.re) : ℂ)) ∧
    frontierTraceL (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) u.2.val = 0 := by
  obtain ⟨u, hu, hs, hv⟩ := exists_nonzero_solves (p := 1) 1
  exact ⟨u, hu, hs, hv, (mem_w1p0Submodule_iff_frontierTraceL_eq_zero _ u.2.val).1 u.2.property⟩

/-- For `t ≠ 0` the constant section one is not a solution: its conjugate derivative is `0`,
not `-t`. -/
theorem not_solves_constantOne {t : ℝ} (ht : t ≠ 0) : ¬ Solves t (constantOne (p := 2)) := by
  intro h
  have he := ((solves_zero_iff _).1 (solves_zero_constantOne (p := 2))).ae_eq ((solves_iff _ _).1 h)
  have hval : ∀ᵐ _ ∂volume.restrict (unitBallOpens ℂ : Set ℂ), (0 : ℂ) = -(t : ℂ) := by
    filter_upwards [he, pairValue_constantOne (p := 2)] with z hz hval
    simpa [hval] using hz
  obtain ⟨_, hz⟩ := hval.exists
  exact ht (by exact_mod_cast neg_eq_zero.1 hz.symm)

example : Solves 0 (constantOne (p := 2)) ∧ ¬ Solves 1 (constantOne (p := 2)) :=
  ⟨solves_zero_constantOne, not_solves_constantOne one_ne_zero⟩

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
