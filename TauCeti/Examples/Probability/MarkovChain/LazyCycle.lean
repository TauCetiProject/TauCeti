/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

import Mathlib.Tactic.NormNum
import TauCeti.Probability.MarkovChain.Cheeger
import TauCeti.Probability.MarkovChain.Examples.LazyCycle.Spectrum

/-!
# Examples for the lazy walk on the cycle

Worked values of the spectral gap and the bottleneck ratio of `TauCeti.Probability.cycleWalk`.

* The spectral gap is `1/2` on the `4`-cycle and `1/4` on the `6`-cycle.
* On a cycle of even length `n` the bottleneck ratio is `1/n`. The bottleneck bound on the mixing
  time then reads `t_mix(1/4) ≥ n/4`, and Cheeger's inequality reads `1/(2n²) ≤ γ ≤ 2/n`. The true
  gap `(1 - cos (2π/n)) / 2` is of the order of the lower bound. On the `6`-cycle the inequality is
  `1/72 ≤ 1/4 ≤ 1/3`.
* The walk on the `6`-cycle that steps by `+1` with probability `9/20` and by `-1` with probability
  `1/20` is not reversible. Its spectral gap is still `1/4`, but `3/4` is not one of its
  eigenvalues: the only real eigenvalue other than `1` is `0`. So reversibility cannot be dropped in
  the description of `1 - γ` as the largest real eigenvalue other than `1`.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval

/-- On the `4`-cycle the spectral gap is `1/2`. -/
example (p : I) : (cycleWalk 4 p).spectralGap (uniformOn Set.univ) = 1 / 2 := by
  have h : 2 * Real.pi / (4 : ℕ) = Real.pi / 2 := by push_cast; ring
  rw [spectralGap_cycleWalk, h, Real.cos_pi_div_two, sub_zero]

/-- On the `6`-cycle the spectral gap is `1/4`. -/
example (p : I) : (cycleWalk 6 p).spectralGap (uniformOn Set.univ) = 1 / 4 := by
  have h : 2 * Real.pi / (6 : ℕ) = Real.pi / 3 := by push_cast; ring
  rw [spectralGap_cycleWalk, h, Real.cos_pi_div_three]
  norm_num

/-- On a cycle of even length `n`, the bottleneck bound on the mixing time is
`t_mix(1/4) ≥ n/4`. -/
example (p : I) {n : ℕ} [NeZero n] (hn : Even n) :
    (⌈(n / 4 : ℝ)⌉₊ : ℕ∞) ≤ (cycleWalk n p).mixingTime (uniformOn Set.univ) (1 / 4) := by
  have h := Kernel.ceil_one_div_four_mul_bottleneckRatio_le_mixingTime
    (cycleWalk_invariant_uniformOn (n := n) p)
  have hΦ : 1 / (4 * (1 / n)) = (n / 4 : ℝ) := by field_simp
  rwa [bottleneckRatio_cycleWalk_of_even hn, hΦ] at h

/-- On a cycle of even length `n`, Cheeger's inequality is `1/(2n²) ≤ γ ≤ 2/n`, with
`γ = (1 - cos (2π/n)) / 2`. -/
example (p : I) {n : ℕ} [NeZero n] (hn : Even n) :
    1 / (2 * n ^ 2 : ℝ) ≤ (1 - Real.cos (2 * Real.pi / n)) / 2 ∧
      (1 - Real.cos (2 * Real.pi / n)) / 2 ≤ 2 / n := by
  have h₁ := (cycleWalk_invariant_uniformOn (n := n) p).bottleneckRatio_sq_div_two_le_spectralGap
  have h₂ := (cycleWalk_invariant_uniformOn (n := n) p).spectralGap_le_two_mul_bottleneckRatio
  rw [spectralGap_cycleWalk, bottleneckRatio_cycleWalk_of_even hn] at h₁ h₂
  exact ⟨le_of_eq_of_le (by ring) h₁, h₂.trans_eq (by ring)⟩

/-- On the `6`-cycle, `Φ⋆ = 1/6`, and Cheeger's inequality `Φ⋆² / 2 ≤ γ ≤ 2 Φ⋆` is
`1/72 ≤ 1/4 ≤ 1/3`. -/
example (p : I) : (cycleWalk 6 p).bottleneckRatio (uniformOn Set.univ) = 1 / 6 ∧
    (cycleWalk 6 p).bottleneckRatio (uniformOn Set.univ) ^ 2 / 2 = 1 / 72 ∧
    2 * (cycleWalk 6 p).bottleneckRatio (uniformOn Set.univ) = 1 / 3 := by
  rw [bottleneckRatio_cycleWalk]
  norm_num

/-- The walk on the `6`-cycle with `p = 9/10`, which steps by `+1` with probability `9/20` and by
`-1` with probability `1/20`, is not reversible, and its only real eigenvalues are `0` and `1`.
Since its spectral gap is `1/4`, the number `1 - γ = 3/4` is not an eigenvalue. -/
example (p : I) (hp : (p : ℝ) = 9 / 10) :
    ¬ (cycleWalk 6 p).IsReversible (uniformOn Set.univ) ∧
      spectrum ℝ (cycleWalk 6 p).transitionMatrix = {0, 1} := by
  have hp' : (p : ℝ) ≠ 2⁻¹ := by norm_num [hp]
  refine ⟨fun h ↦ hp' ((cycleWalk_isReversible_uniformOn_iff (by norm_num) p).1 h), ?_⟩
  rw [spectrum_transitionMatrix_cycleWalk_of_ne hp']
  ext r
  simp [show Even 6 by decide, or_comm]
