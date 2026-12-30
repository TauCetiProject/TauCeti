/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Irreducible
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Process.Markov.Chain
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability
import TauCeti.Probability.MarkovChain.GeometricEntrance

/-!
# The success-run chain

`successRunChain p` is the Markov chain on `ℕ` that moves from `j` to `j + 1` with probability `p`
and back to `0` with probability `1 - p`. Its state is the length of the current run of successes in
independent trials of success probability `p`. For `0 < p < 1` it is an irreducible chain on an
infinite state space with an invariant probability, for which the return to `0` and the invariant
law are explicit.

* The chain is irreducible exactly when `0 < p < 1` (`successRunChain_isIrreducible_iff`).
* For `p ≠ 1` the geometric law `π {j} = (1 - p) p ^ j` is invariant
  (`successRunChain_invariant_geometricMeasure`). In Mathlib's parametrization by the success
  probability it is `geometricMeasure (σ p)`, where `σ p = 1 - p`.
* Every state moves to `0` with the same probability `1 - p`, so for `p ≠ 1` and from every initial
  probability the first positive time at `0` is one more than a geometric variable with that same
  law `geometricMeasure (σ p)` (`hasLaw_hittingAfter_one_successRunChain`).

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §§1.5–1.7.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace TauCeti.Probability

/-- The success-run chain on `ℕ`: from `j` it moves to `j + 1` with probability `p`, and to `0` with
probability `1 - p`. -/
def successRunChain (p : I) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun j => bernoulliMeasure (j + 1) 0 p

/-- A row of the success-run chain is the two-point law of the next state and `0`. -/
theorem successRunChain_apply (p : I) (j : ℕ) :
    successRunChain p j = bernoulliMeasure (j + 1) 0 p := (rfl)

instance (p : I) : IsMarkovKernel (successRunChain p) :=
  ⟨fun j => by rw [successRunChain_apply]; infer_instance⟩

/-- From every state the success-run chain moves to `0` with probability `1 - p`. -/
@[simp]
theorem successRunChain_apply_zero (p : I) (j : ℕ) :
    successRunChain p j {0} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [successRunChain_apply, bernoulliMeasure_apply_of_notMem_of_mem p
    (measurableSet_singleton _) (by simp) (by simp), ← unitInterval.coe_symm_eq p,
    ← unitInterval.coe_toNNReal (σ p), ENNReal.ofReal_coe_nnreal]

/-- The success-run chain reaches a positive state `k + 1` only from `k`, with probability `p`. -/
theorem successRunChain_apply_succ (p : I) (j k : ℕ) :
    successRunChain p j {k + 1} = if j = k then ENNReal.ofReal p else 0 := by
  rw [successRunChain_apply]
  split_ifs with h
  · rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton _) (by simp [h])
      (by simp), ← unitInterval.coe_toNNReal p, ENNReal.ofReal_coe_nnreal]
  · exact bernoulliMeasure_apply_of_notMem_of_notMem p (measurableSet_singleton _)
      (by simpa using h) (by simp)

/-- From `j` the success-run chain moves to `j + 1` with probability `p`. -/
@[simp]
theorem successRunChain_apply_add_one_self (p : I) (j : ℕ) :
    successRunChain p j {j + 1} = ENNReal.ofReal p := by
  rw [successRunChain_apply_succ, ite_eq_left rfl]

variable {p : I}

/-- For `p ≠ 1` the geometric law `π {j} = (1 - p) p ^ j` is invariant for the success-run chain. -/
theorem successRunChain_invariant_geometricMeasure (hp : p ≠ 1) :
    (successRunChain p).Invariant (geometricMeasure (σ p)) := by
  have hσ : σ p ≠ 0 := by simpa using hp
  rw [Kernel.invariant_iff_singleton]
  rintro (_ | k)
  · have hsum : ∑' j, geometricMeasure (σ p) {j} = 1 := by
      simpa using Measure.tsum_indicator_apply_singleton (geometricMeasure (σ p)) Set.univ .univ
    simp_rw [successRunChain_apply_zero]
    rw [ENNReal.tsum_mul_right, hsum]
    simp [geometricMeasure_singleton hσ]
  · simp_rw [successRunChain_apply_succ]
    rw [tsum_eq_single k fun j hj => by simp [hj], ite_eq_left rfl,
      geometricMeasure_singleton_succ hσ, unitInterval.coe_symm_eq, sub_sub_cancel, mul_comm]

/-- The success-run chain is irreducible exactly when `0 < p < 1`. -/
theorem successRunChain_isIrreducible_iff :
    Kernel.IsIrreducible Measure.count (successRunChain p) ↔ p ≠ 0 ∧ p ≠ 1 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h0, h1⟩ => ?_⟩
  · -- For `p = 0` the point mass at `0` is invariant, so `1` is not charged.
    rintro rfl
    have hpos := (successRunChain_invariant_geometricMeasure zero_ne_one).apply_singleton_pos 1
    simp [geometricMeasure_one] at hpos
  · -- For `p = 1` the chain moves up at every step and never returns to `0`.
    rintro rfl
    have hdet : successRunChain 1 = Kernel.deterministic (· + 1) (by fun_prop) := by
      ext1 j
      rw [successRunChain_apply, bernoulliMeasure_one, Kernel.deterministic_apply]
    rw [hdet, Kernel.isIrreducible_count_iff_forall_reaches] at h
    obtain ⟨n, hn⟩ := (Kernel.reaches_deterministic _ _ _).1 (h 1 0)
    simp at hn
  · rw [Kernel.isIrreducible_count_iff_forall_reaches]
    have hup (k : ℕ) : (successRunChain p).Reaches 0 k := by
      induction k with
      | zero => exact .refl 0
      | succ k ih =>
        refine ih.trans (Kernel.reaches_of_pos ?_)
        simpa using unitInterval.pos_iff_ne_zero.2 h0
    refine fun j k => .trans (Kernel.reaches_of_pos ?_) (hup k)
    simpa using unitInterval.lt_one_iff_ne_one.2 h1

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- **The return time to `0`.** For `p ≠ 1`, from every initial probability, the first positive time
at which the success-run chain is at `0` is one more than a geometric variable: it is `n + 1` with
probability `(1 - p) p ^ n`. -/
theorem hasLaw_hittingAfter_one_successRunChain (hp : p ≠ 1) :
    HasLaw (fun w => Function.hittingAfter w {0} 1)
      ((geometricMeasure (σ p)).map fun n : ℕ => ((n + 1 : ℕ) : WithTop ℕ))
      (markovChainLaw ν (successRunChain p)) :=
  Measure.hasLaw_hittingAfter_one_geometricMeasure ν (measurableSet_singleton 0) (by simpa using hp)
    (by simp)

end TauCeti.Probability
