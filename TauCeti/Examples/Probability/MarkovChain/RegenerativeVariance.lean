/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Examples.Probability.MarkovChain.AsymptoticVariance
public import TauCeti.Probability.CentralLimitTheorem.Regenerative
public import TauCeti.Combinatorics.Enumerative.SuccessorArray
public import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.MarkovChain.Examples.TwoState.Autocovariance
import TauCeti.Probability.MarkovChain.Examples.TwoState.PoissonEquation
import TauCeti.Probability.MarkovChain.RegenerativeVariance.Finite
import TauCeti.Probability.Moments.Variance
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples of regenerative variance

For the two-state chain with switching probabilities `1/3` and `1/2`, the stationary mass
of `false` is `3/5`. The two first-entrance solutions for the indicator of `false`
are `(0, -6/5)` and `(6/5, 0)`. Either choice of return state gives variance `42/125` in the
central limit theorem for the visit count. The stationary autocovariances give the same value,
since `γ₀ = 6/25` and the positive lags sum to `6/125`.

For the four-state chain of period two from
`TauCeti.Examples.Probability.MarkovChain.AsymptoticVariance`, the variance computed there
also gives the regenerative variance at all four states.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval Filter

namespace TauCeti.Examples.AsymptoticVariance

private theorem third_ne_zero : third ≠ 0 := by
  rw [← unitInterval.pos_iff_ne_zero, ← Subtype.coe_lt_coe, coe_third]
  norm_num

local instance : Kernel.IsIrreducible Measure.count (twoStateChain third half) :=
  (twoStateChain_isIrreducible_iff _ _).2 ⟨third_ne_zero, half_ne_zero⟩

-- The first-entrance solution vanishes at the chosen reference state.
example (x y : Bool) :
    (twoStateChain third half).poissonSolution (twoStateEquilibrium third half)
        (fun z => bif z then (0 : ℝ) else 1) x y =
      (bif x then (bif y then 0 else 6 / 5) else (bif y then -6 / 5 else 0)) := by
  rw [poissonSolution_twoStateChain third_ne_zero half_ne_zero, coe_third, coe_half]
  cases x <;> cases y <;> norm_num

/-- From either reference state the regenerative variance of the indicator of `false` is
`42/125`. -/
theorem twoStateChain_third_half_regenerativeVariance (x : Bool) :
    (twoStateChain third half).regenerativeVariance (twoStateEquilibrium third half)
      (fun z => bif z then 0 else 1) x = 42 / 125 := by
  have hπ := twoStateChain_invariant_twoStateEquilibrium third half
  rw [hπ.regenerativeVariance_eq_asymptoticVariance,
    twoStateChain_asymptoticVariance, coe_third, coe_half]
  norm_num

/-- The stationary lag-`k` covariance of the indicator of `false` is `(1/6)^k · 6/25`. -/
theorem covariance_twoStateChain_third_half (k : ℕ) :
    cov[fun w : ℕ → Bool => bif w 0 then (0 : ℝ) else 1, fun w => bif w k then 0 else 1;
        markovChainLaw (twoStateEquilibrium third half) (twoStateChain third half)] =
      (1 / 6) ^ k * (6 / 25) := by
  rw [covariance_twoStateChain third half (fun z => bif z then 0 else 1) k, Measure.variance_bool]
  norm_num [coe_third, coe_half]

-- The positive lags sum to 6/125, giving 6/25 + 2 · 6/125 = 42/125.
example : HasSum (fun k : ℕ =>
    cov[fun w : ℕ → Bool => bif w 0 then (0 : ℝ) else 1, fun w => bif w (k + 1) then 0 else 1;
        markovChainLaw (twoStateEquilibrium third half) (twoStateChain third half)]) (6 / 125) := by
  simp_rw [covariance_twoStateChain_third_half, pow_succ]
  convert ((hasSum_geometric_of_lt_one (r := 1 / 6) (by norm_num) (by norm_num)).mul_right
    (1 / 6)).mul_right (6 / 25) using 1
  norm_num

/-- From every initial law, the number of visits to `false` before time `n`, centred by `3n/5`
and divided by `√n`, converges in law to a centred Gaussian with variance `42/125`. -/
theorem tendstoInDistribution_visitCount_twoStateChain_third_half
    (ν : Measure Bool) [IsProbabilityMeasure ν] :
    TendstoInDistribution
      (fun (n : ℕ) w => (Real.sqrt n)⁻¹ * ((visitCount w false n : ℝ) - n * (3 / 5)))
      atTop id (fun _ => markovChainLaw ν (twoStateChain third half))
      (gaussianReal 0 (42 / 125)) := by
  let f : Bool → ℝ := fun z => bif z then 0 else 1
  have hπ := twoStateChain_invariant_twoStateEquilibrium third half
  have hmean : ∫ z, f z ∂twoStateEquilibrium third half = 3 / 5 := by
    rw [integral_fintype .of_finite]
    norm_num [f, coe_third, coe_half]
  have hcount (w : ℕ → Bool) (n : ℕ) :
      ∑ k ∈ Finset.range n, f (w k) = (visitCount w false n : ℝ) := by
    rw [sum_range_eq_sum_visitCount_smul w f]
    simp [f]
  have hx := (twoStateChain third half).isRecurrent_of_finite false
  have hW := hx.memLp_two_cycleSum_of_finite_support
    (f := fun z => |f z - ∫ y, f y ∂twoStateEquilibrium third half|) (Set.toFinite _)
  have h := hπ.tendstoInDistribution_markovChainLaw_of_memLp_cycleSum (f := f) hW ν .id
  rw [twoStateChain_third_half_regenerativeVariance] at h
  simpa only [hmean, Finset.sum_sub_distrib, hcount, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Real.toNNReal_div (by norm_num : (0 : ℝ) ≤ 42), Real.toNNReal_ofNat] using h

-- The chain has period two, and all four reference states give the same variance.
example (x : Fin 4) :
    periodicChain.regenerativeVariance periodicStationary ![1, -2, 1 / 2, 3] x =
      7552899 / 5180116 := by
  rw [periodicChain_invariant.regenerativeVariance_eq_asymptoticVariance,
    periodicChain_asymptoticVariance.1]

end TauCeti.Examples.AsymptoticVariance
