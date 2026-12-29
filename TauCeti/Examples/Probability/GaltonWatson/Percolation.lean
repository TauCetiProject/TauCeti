/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.GaltonWatson.GenerationSize
public import TauCeti.Probability.GaltonWatson.Percolation

/-!
# Percolation probabilities of some Bienaymé–Galton–Watson trees

Examples for `TauCeti.Probability.GaltonWatson.Percolation`.

* For the offspring law `¼ δ₀ + ¼ δ₁ + ½ δ₂`, of mean `5 / 4`, the mean of `θ_T(9 / 10)` over the
  tree is `25 / 81`, and at the critical value `p = 4 / 5` almost surely `θ_T(p) = 0`.
* At `p = 1` every edge is open, and the mean of `θ_T(1)` is the survival probability of the tree.
* For `ν = δ₁` the tree is the ray, `m = 1` and `θ_T(1) = 1`, so the hypothesis `ν ≠ δ₁` cannot be
  dropped from the theorem that there is no percolation when `p m ≤ 1`.
* For `ν = δ₀` the tree has one vertex and `θ_T(p) = 0` for every `p`.
* For an offspring law of infinite mean, almost surely `θ_T(p) = 0` only for `p = 0`.
-/

public section

open MeasureTheory Measure TauCeti TauCeti.LocallyFiniteTree TauCeti.Probability unitInterval
open TauCeti.Examples.GaltonWatsonGenerationSize
open scoped ENNReal

namespace TauCeti.Examples.GaltonWatsonPercolation

section Supercritical

/-- For `ν = ¼ δ₀ + ¼ δ₁ + ½ δ₂` and `p = 9 / 10`, the thinned generating function has the fixed
points `56 / 81` and `1`, so the mean of `θ_T(p)` is `25 / 81`. -/
example {p : I} (hp : (p : ℝ) = 9 / 10) :
    ∫ T, T.percolationProb p ∂bgwLaw offspringLaw = 25 / 81 := by
  have h1 : thinLaw p offspringLaw {1} ≠ 1 := fun h ↦ by
    have hp1 := ((thinLaw_singleton_one_eq_one_iff p offspringLaw).1 h).1
    norm_num [hp1] at hp
  have hq := eq_extinctionProb_of_pgf_eq_self h1 (s := 56 / 81) (by norm_num) (by norm_num) (by
    rw [pgf_thinLaw _ _ (by norm_num [abs_le]), pgf_offspringLaw, hp]
    norm_num)
  rw [integral_percolationProb_bgwLaw, ← hq]
  norm_num

/-- For `ν = ¼ δ₀ + ¼ δ₁ + ½ δ₂` and `p = 4 / 5`, the thinned law is critical: `1` is the only fixed
point of its generating function. So almost surely `θ_T(p) = 0`. -/
example {p : I} (hp : (p : ℝ) = 4 / 5) :
    ∀ᵐ T ∂bgwLaw offspringLaw, T.percolationProb p = 0 := by
  have hq : (thinLaw p offspringLaw).extinctionProb = 1 := by
    have h := pgf_extinctionProb (ν := thinLaw p offspringLaw)
    have h0 := extinctionProb_nonneg (ν := thinLaw p offspringLaw)
    rw [pgf_thinLaw _ _ (abs_le.2 ⟨by linarith, extinctionProb_le_one⟩), pgf_offspringLaw, hp] at h
    refine sub_eq_zero.1 (sq_eq_zero_iff.1 ?_)
    linear_combination 25 / 8 * h
  rwa [ae_percolationProb_eq_zero_iff, ← offspringMean_thinLaw,
    ← thinLaw_singleton_one_eq_one_iff, ← ne_eq, ← extinctionProb_eq_one_iff]

end Supercritical

/-- At `p = 1` the mean of `θ_T(1)` is the survival probability of the branching process. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∫ T, T.percolationProb 1 ∂bgwLaw ν = 1 - ν.extinctionProb := by
  simp only [integral_percolationProb_bgwLaw, thinLaw_one]

/-- For `ν = δ₁` and `p = 1` we have `p m = 1`, but the tree is the ray and percolates. -/
example : ENNReal.ofReal (1 : I) * (dirac 1).offspringMean ≤ 1 ∧
    ∀ᵐ T ∂bgwLaw (dirac 1), T.percolationProb 1 = 1 := by
  refine ⟨by simp, ?_⟩
  rw [bgwLaw_dirac, ae_dirac_eq, Filter.eventually_pure]
  exact percolationProb_one_of_not_isFinite (isFinite_prune_const_iff.not.2 one_ne_zero)

/-- For `ν = δ₀` every parameter satisfies `p m ≤ 1`, and `θ_T` vanishes identically. -/
example : ∀ᵐ T ∂bgwLaw (dirac 0), ∀ p : I, T.percolationProb p = 0 := by
  filter_upwards [ae_forall_percolationProb_eq_zero (dirac 0) (by simp)] with T hT p
  exact hT p (by simp)

/-- For an offspring law of infinite mean, almost surely `θ_T(p) = 0` only for `p = 0`. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν : ν.offspringMean = ∞) (p : I) :
    (∀ᵐ T ∂bgwLaw ν, T.percolationProb p = 0) ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hle := ((ae_percolationProb_eq_zero_iff ν p).1 h).1
  by_contra hp
  rw [hν, ENNReal.mul_top (by simpa using unitInterval.pos_iff_ne_zero.2 hp)] at hle
  exact absurd hle (by simp)

end TauCeti.Examples.GaltonWatsonPercolation
