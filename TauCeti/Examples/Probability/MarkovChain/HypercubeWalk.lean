/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

import Mathlib.Tactic.NormNum
import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk
import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk.Cutoff
import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk.NearestNeighbor
import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk.Spectrum
import TauCeti.Probability.MarkovChain.LogSobolev.Redraw
import TauCeti.Probability.MarkovChain.Product.LogSobolev
import TauCeti.Probability.MarkovChain.Product.SpectralGap

/-!
# Examples for the random walks on the hypercube

On the square, the bound `n (1 - 1/n) ^ t` for the separation distance is attained after two steps:
the two picks miss a coordinate exactly when they agree, which has probability `1/2`. The bottleneck
ratio of the walk on the square is `1/4` and its spectral gap is `1/2`, so the upper bound
`γ ≤ 2 Φ⋆` of Cheeger's inequality is attained. After two steps the walk on the square is back at
its starting point with probability `3/8`.

On the hypercube of dimension `0`, which is a point, there is no coordinate to pick, so the kernel
is zero: without the hypothesis `n ≥ 1` it is not Markov.

The lazy walk on `{0, 1}^ι` has logarithmic Sobolev constant `1 / (2n)` and spectral gap `1 / n`,
where `n = |ι|`.

The Fourier coefficient of the increment law at the set of all coordinates vanishes. In dimension
`1` this is the only coefficient that enters the upper bound for the distance to stationarity, so
the walk is exactly uniform after one step. On the square, the bound gives `4 d(1) ^ 2 ≤ 1/2`.

The nearest-neighbour walk, which stays put with probability `1/(n + 1)`, agrees with the lazy walk
in dimension `1`. In every dimension `n ≥ 1` its Fourier coefficient at the set of all coordinates
is the opposite of the one at a single coordinate, so both ends of the spectrum limit the speed of
convergence. For the lazy walk the first of the two coefficients is `0`.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel TauCeti.Probability

/-- After two steps on the square, the separation distance is `1/2` from every vertex. -/
example (x : Fin 2 → Bool) : (hypercubeWalk 2).sepDist (uniformOn Set.univ) x 2 = 1 / 2 := by
  rw [sepDist_hypercubeWalk_eq]
  norm_num [Finset.sum_range_succ]

/-- After two steps on the square, the bound for the separation distance is an equality. -/
example (x : Fin 2 → Bool) : (hypercubeWalk 2).sepDist (uniformOn Set.univ) x 2 =
    (2 : ℕ) * (1 - 1 / ((2 : ℕ) : ℝ)) ^ 2 := by
  rw [sepDist_hypercubeWalk_eq]
  norm_num [Finset.sum_range_succ]

/-- On the square, `Φ⋆ = 1/4` and `γ = 1/2`: the upper bound in Cheeger's inequality is attained. -/
example : (hypercubeWalk 2).bottleneckRatio (uniformOn Set.univ) = 1 / 4 ∧
    (hypercubeWalk 2).spectralGap (uniformOn Set.univ) = 1 / 2 ∧
    (hypercubeWalk 2).spectralGap (uniformOn Set.univ) =
      2 * (hypercubeWalk 2).bottleneckRatio (uniformOn Set.univ) := by
  rw [bottleneckRatio_hypercubeWalk, spectralGap_hypercubeWalk]
  norm_num

/-- On the square, the probability of return after two steps is
`(1 + 2 (1/2)² + 0) / 4 = 3/8`. -/
example (x : Fin 2 → Bool) : ((hypercubeWalk 2 ^ 2) x).real {x} = 3 / 8 := by
  rw [measureReal_pow_hypercubeWalk_singleton_self]
  norm_num [Finset.sum_range_succ]

/-- On the hypercube of dimension `0` the kernel is zero, so it is not Markov. -/
example : ¬ IsMarkovKernel (hypercubeWalk 0) := fun h ↦ by
  have h1 := h.isProbabilityMeasure (fun i ↦ i.elim0)
  rw [hypercubeWalk_apply, Set.univ_eq_empty_iff.2 inferInstance, uniformOn_empty_meas,
    Measure.map_zero] at h1
  exact h1.ne_zero _ rfl

/-- The lazy walk on `{0, 1}^ι`, with `n = |ι| ≥ 1`, has `α = 1 / (2n)` and `γ = 1 / n`. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (π : Measure Bool)
    [IsProbabilityMeasure π] (hπ : ∀ b, π.real {b} = 1 / 2) :
    let κ := coordinateKernel (fun _ : ι ↦ (Fintype.card ι : NNReal)⁻¹) fun _ ↦ Kernel.const Bool π
    κ.logSobolevConstant (Measure.pi fun _ ↦ π) = 1 / (2 * Fintype.card ι) ∧
      κ.spectralGap (Measure.pi fun _ ↦ π) = 1 / Fintype.card ι := by
  have h1 (b : Bool) : π.real {b} < 1 := by norm_num [hπ b]
  intro κ
  rw [logSobolevConstant_coordinateKernel _ _ _ fun _ ↦ h1,
    spectralGap_coordinateKernel _ _ _ fun _ ↦ h1, ciInf_const, ciInf_const, spectralGap_const π h1,
    logSobolevConstant_const π fun b ↦ by norm_num [hπ b]]
  simp only [hπ, ciInf_const, Real.twoPointConstant_half, NNReal.coe_inv, NNReal.coe_natCast]
  constructor <;> field_simp

/-- The Fourier coefficient of the increment law at the set of all coordinates is `0`. -/
example (n : ℕ) [NeZero n] :
    ∫ x, TauCeti.walsh Finset.univ x ∂(hypercubeIncrementLaw n) = 0 := by
  simp [NeZero.ne]

/-- In dimension `1` the walk is uniform after one step. -/
example : (hypercubeWalk 1).tvToStationary (uniformOn Set.univ) 1 = 0 := by
  have h := four_mul_sq_tvToStationary_hypercubeWalk_le_sum 1 1
  norm_num at h
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))

/-- After one step on the square, the Fourier bound for the distance to stationarity is `1/2`. -/
example : 4 * (hypercubeWalk 2).tvToStationary (uniformOn Set.univ) 1 ^ 2 ≤ 1 / 2 := by
  refine (four_mul_sq_tvToStationary_hypercubeWalk_le_sum 2 1).trans_eq ?_
  norm_num [Finset.sum_Icc_succ_top]

/-- In dimension `1` the nearest-neighbour walk is uniform after one step. -/
example : (hypercubeNeighborLaw 1).additiveWalk.tvToStationary (uniformOn Set.univ) 1 = 0 := by
  have h := four_mul_sq_tvToStationary_hypercubeNeighborLaw_le_sum 1 1
  norm_num at h
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))

/-- For the nearest-neighbour walk, the Fourier coefficient at the set of all coordinates is the
opposite of the coefficient at a single coordinate. -/
example (n : ℕ) (i : Fin n) : ∫ x, TauCeti.walsh Finset.univ x ∂(hypercubeNeighborLaw n) =
    -∫ x, TauCeti.walsh {i} x ∂(hypercubeNeighborLaw n) := by
  simp only [integral_walsh_hypercubeNeighborLaw, Finset.card_univ, Fintype.card_fin,
    Finset.card_singleton]
  field_simp
  push_cast
  ring
