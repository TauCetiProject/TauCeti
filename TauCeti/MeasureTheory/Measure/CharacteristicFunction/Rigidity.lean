/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Moments
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.CramerWold

/-!
# Rigidity of convolution with a probability law

A probability measure on the real line whose characteristic function is one near
zero is concentrated at zero. Consequently, if probability measures on a separable
real normed space satisfy `μ ∗ ν = μ`, then `ν` is the point mass at zero.
No moment or nonvanishing assumption is imposed on either measure.

This identifies possible limits of tail laws of independent sums: when a limiting
head law absorbs a limiting tail law under convolution, the latter must be trivial.
The scalar argument uses `TauCeti.lintegral_ofReal_sq_le_liminf_charFun`; the passage
to normed spaces uses `MeasureTheory.Measure.ext_of_map_dual`.

## References

* K. Itô and M. Nisio, *On the convergence of sums of independent Banach space valued
  random variables*, Osaka J. Math. **5** (1968), 35–48, Proposition 2.3 and the
  proof of Theorem 3.1.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace MeasureTheory.Measure

/-- A probability measure on `ℝ` whose characteristic function is identically one
in a neighborhood of zero is the point mass at zero. No moment assumption is needed. -/
theorem eq_dirac_zero_of_eventually_charFun_eq_one {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h : ∀ᶠ t in 𝓝 (0 : ℝ), charFun μ t = 1) :
    μ = dirac 0 := by
  have hlim : (fun t : ℝ ↦ ENNReal.ofReal
      (2 * (μ.real Set.univ - (charFun μ t).re) / t ^ 2)) =ᶠ[𝓝[≠] 0] 0 := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
    simp [ht]
  have hz : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ = 0 := by
    apply le_antisymm _ (by positivity)
    exact TauCeti.lintegral_ofReal_sq_le_liminf_charFun.trans_eq
      ((liminf_congr hlim).trans (liminf_const _))
  have hae : (fun x : ℝ ↦ x) =ᵐ[μ] fun _ ↦ 0 := by
    have := (lintegral_eq_zero_iff (by fun_prop)).1 hz
    filter_upwards [this] with x hx
    simpa using (ENNReal.ofReal_eq_zero.1 hx : x ^ 2 ≤ 0)
  calc
    μ = μ.map id := (map_id).symm
    _ = μ.map (fun _ ↦ (0 : ℝ)) := map_congr hae
    _ = dirac 0 := by simp

/-- A probability law on a separable real normed space cannot absorb a nontrivial
independent additive perturbation: `μ ∗ ν = μ` forces `ν = dirac 0`. -/
theorem eq_dirac_zero_of_conv_eq_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : μ ∗ ν = μ) :
    ν = dirac 0 := by
  apply ext_of_map_dual
  intro L
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), charFun (μ.map L) t ≠ 0 :=
    continuous_charFun.continuousAt.eventually_ne (by simp [charFun_zero])
  have hν : ν.map L = dirac 0 := eq_dirac_zero_of_eventually_charFun_eq_one (by
    filter_upwards [hne] with t ht
    have heq := congrArg (fun η ↦ charFunDual η (t • L)) h
    rw [charFunDual_conv, ← charFun_map_eq_charFunDual_smul,
      ← charFun_map_eq_charFunDual_smul] at heq
    exact mul_left_cancel₀ ht (heq.trans (mul_one _).symm))
  simpa only [map_dirac' L.measurable, map_zero] using hν

end MeasureTheory.Measure
