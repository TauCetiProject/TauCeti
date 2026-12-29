/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.TwoState
public import TauCeti.Probability.Process.Markov.Chain
public import Mathlib.Probability.Moments.Covariance
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.Probability.MarkovChain.Autocovariance
import TauCeti.Probability.MarkovChain.Examples.TwoState.AsymptoticVariance
import TauCeti.Probability.Moments.Variance

/-!
# The autocovariances of the two-state chain

For the chain `twoStateChain a b` on `Bool`, which moves from `false` to `true` with probability
`a` and back with probability `b`, started from its equilibrium law `π = twoStateEquilibrium a b`,
the covariance of `f (X 0)` and `f (X k)` is `(1 - a - b) ^ k Var_π f`
(`TauCeti.Probability.covariance_twoStateChain`): the centred function `f - E_π f` is an eigenvector
of the transition matrix for the eigenvalue `1 - a - b`. The covariances decay geometrically when
`|1 - a - b| < 1`. For the switching chain `a = b = 1` they alternate in sign.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace TauCeti.Probability

/-- **The autocovariances of the two-state chain.** For the stationary chain, the covariance of
`f (X 0)` and `f (X k)` is `(1 - a - b) ^ k Var_π f`. -/
theorem covariance_twoStateChain (a b : unitInterval) (f : Bool → ℝ) (k : ℕ) :
    cov[fun ω : ℕ → Bool ↦ f (ω 0), fun ω ↦ f (ω k);
        markovChainLaw (twoStateEquilibrium a b) (twoStateChain a b)] =
      (1 - a - b) ^ k * Var[f; twoStateEquilibrium a b] := by
  set f₀ : Bool → ℝ := fun x ↦ f x - ∫ y, f y ∂twoStateEquilibrium a b with hf₀
  -- The centred observable is an eigenvector of the transition matrix.
  have hP : (twoStateChain a b).transitionMatrix *ᵥ f₀ = (1 - a - b : ℝ) • f₀ := by
    by_cases hab : (a : ℝ) + b = 0
    · -- The identity chain.
      have ha : (a : ℝ) = 0 := by linarith [unitInterval.nonneg a, unitInterval.nonneg b]
      have hb : (b : ℝ) = 0 := by linarith
      ext x
      cases x <;> simp [ha, hb]
    ext x
    rw [hf₀, integral_fintype .of_finite]
    cases x <;> simp [twoStateEquilibrium_real_false_of_add_ne_zero a b hab] <;> field_simp <;> ring
  have h := (twoStateChain_invariant_twoStateEquilibrium a b).covariance_markovChainLaw f f 0 k
  rw [zero_add] at h
  rw [h, Matrix.pow_mulVec_eq_pow_smul hP k, variance_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

end TauCeti.Probability
