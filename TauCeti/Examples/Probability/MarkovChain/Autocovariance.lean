/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Autocovariance
public import TauCeti.Probability.MarkovChain.Examples.TwoState.AsymptoticVariance
import Mathlib.Tactic.NormNum
import TauCeti.Probability.Moments.Variance

/-!
# Examples: autocovariances of the two-state chain

For the stationary two-state chain with switching probabilities `a` and `b`, the covariance of
`f (X 0)` and `f (X k)` is `(1 - a - b) ^ k Var_π f`.

For the switching chain `a = b = 1` and `f = (1, -1)` the covariances are `1, -1, 1, -1, …`. Their
series diverges, although the asymptotic variance is defined and equal to `0`: the aperiodicity in
`ProbabilityTheory.Kernel.Invariant.hasSum_covariance` cannot be dropped.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval
open scoped Matrix

namespace TauCeti.Examples.Autocovariance

/-- The autocovariances of the stationary two-state chain decay geometrically at the rate
`1 - a - b`. -/
theorem covariance_twoStateChain (a b : I) (hab : (a : ℝ) + b ≠ 0) (f : Bool → ℝ) (k : ℕ) :
    cov[fun ω : ℕ → Bool ↦ f (ω 0), fun ω ↦ f (ω k);
        markovChainLaw (twoStateEquilibrium a b) (twoStateChain a b)] =
      (1 - a - b) ^ k * Var[f; twoStateEquilibrium a b] := by
  set f₀ : Bool → ℝ := fun x ↦ f x - ∫ y, f y ∂twoStateEquilibrium a b with hf₀
  -- The centred observable is an eigenvector of the transition matrix.
  have hP : (twoStateChain a b).transitionMatrix *ᵥ f₀ = (1 - a - b : ℝ) • f₀ := by
    ext x
    rw [hf₀, integral_fintype .of_finite]
    cases x <;>
      simp [Matrix.mulVec, dotProduct, twoStateEquilibrium_real_false_of_add_ne_zero a b hab] <;>
      field_simp <;> ring
  have hpow : (twoStateChain a b).transitionMatrix ^ k *ᵥ f₀ = ((1 - a - b : ℝ) ^ k) • f₀ := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hP, Matrix.mulVec_smul, ih, smul_smul,
        pow_succ, mul_comm]
  have h := (twoStateChain_invariant_twoStateEquilibrium a b).covariance_markovChainLaw f f 0 k
  rw [zero_add] at h
  rw [h, hpow, variance_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

/-- For the switching chain the series of autocovariances of `f = (1, -1)` diverges, while the
asymptotic variance is `0`. -/
theorem not_summable_covariance_switchingChain :
    ¬ Summable (fun k : ℕ ↦ 2 * cov[fun ω : ℕ → Bool ↦ bif ω 0 then (-1 : ℝ) else 1,
        fun ω ↦ bif ω (k + 1) then (-1 : ℝ) else 1;
        markovChainLaw (twoStateEquilibrium 1 1) (twoStateChain 1 1)]) ∧
      (twoStateChain 1 1).asymptoticVariance (twoStateEquilibrium 1 1)
        (fun x ↦ bif x then -1 else 1) = 0 := by
  constructor
  · intro hs
    have hvar : Var[fun x : Bool ↦ bif x then (-1 : ℝ) else 1; twoStateEquilibrium 1 1] = 1 := by
      rw [variance_fintype, integral_fintype .of_finite]
      simp
      norm_num
    have hterm (k : ℕ) : 2 * cov[fun ω : ℕ → Bool ↦ bif ω 0 then (-1 : ℝ) else 1,
        fun ω ↦ bif ω (k + 1) then (-1 : ℝ) else 1;
        markovChainLaw (twoStateEquilibrium 1 1) (twoStateChain 1 1)] = 2 * (-1) ^ (k + 1) := by
      rw [covariance_twoStateChain 1 1 (by norm_num) (fun x ↦ bif x then (-1 : ℝ) else 1) (k + 1),
        hvar]
      norm_num
    have h0 := (hs.congr hterm).tendsto_atTop_zero.norm
    simp at h0
  · rw [twoStateChain_asymptoticVariance]
    norm_num

end TauCeti.Examples.Autocovariance
