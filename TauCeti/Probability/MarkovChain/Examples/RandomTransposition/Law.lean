/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.Plancherel
public import TauCeti.Probability.MarkovChain.RandomWalk
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.Eigenvalue

/-!
# The exact law of the random transposition walk

Let `P = randomTransposition n` be the law of a random transposition of `n` cards. For a partition
`μ` of `n` let `χ^μ` be the Specht character and `r_μ` the eigenvalue
`TauCeti.Probability.randomTranspositionEigenvalue μ`. Since `P` is constant on conjugacy classes,
Fourier inversion gives the law of the walk after `t` steps from the identity,

`n! P^{*t}(σ) = ∑_μ χ^μ(1) r_μ^t χ^μ(σ)`,

and the term of the trivial character, `μ = (n)`, is the uniform law. This determines the distance
to stationarity exactly, where the upper bound lemma only bounds it:

`d(t) = (1 / (2 n!)) ∑_σ |∑_{μ ≠ (n)} χ^μ(1) r_μ^t χ^μ(σ)|`.

For `n ≥ 3` the eigenvalue `1 - 2/n` of the shape `(n - 1, 1)` is not `0`, so the walk is never
exactly uniform. For `n = 2` it is `0`, and the walk is uniform after one step.

## Main statements

* `TauCeti.Probability.factorial_mul_measureReal_mconvolutionPower_randomTransposition_singleton`:
  the law after `t` steps.
* `TauCeti.Probability.tvToStationary_randomTransposition_eq`: the distance to stationarity.
* `TauCeti.Probability.tvToStationary_randomTransposition_pos`: for `n ≥ 3` it is positive at every
  time.
* `TauCeti.Probability.mixingTime_randomTransposition_eq_top`: hence `t_mix(ε) = ⊤` for `n ≥ 3` and
  `ε ≤ 0`.

## References

* P. Diaconis and M. Shahshahani, *Generating a random permutation with random transpositions*,
  Z. Wahrsch. Verw. Gebiete 57 (1981), 159–179.
* P. Diaconis, *Group representations in probability and statistics*, IMS Lecture Notes 11
  (1988), Chapter 3.
-/

public section

open Finset MeasureTheory Equiv ProbabilityTheory
open scoped Nat

namespace TauCeti.Probability

variable {n : ℕ} [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]

/-- **The law of the random transposition walk.** After `t` steps from the identity, the law
`P^{*t}` of the walk satisfies `n! P^{*t}(σ) = ∑_μ χ^μ(1) r_μ^t χ^μ(σ)`, the sum over all the
partitions `μ` of `n`, with `χ^μ` the Specht character and `r_μ` the eigenvalue
`TauCeti.Probability.randomTranspositionEigenvalue μ`. -/
theorem factorial_mul_measureReal_mconvolutionPower_randomTransposition_singleton (t : ℕ)
    (σ : Perm (Fin n)) :
    (n ! : ℝ) * ((randomTransposition n).mconvolutionPower t).real {σ} =
      ∑ μ : n.Partition,
        (spechtChar μ 1 : ℝ) * randomTranspositionEigenvalue μ ^ t * spechtChar μ σ := by
  have h := Measure.card_mul_measureReal_mconvolutionPower_singleton_eq_sum
    (randomTransposition n) randomTransposition_singleton_conj t σ
  rw [← (partitionEquivIrreducibleIndex n).sum_comp] at h
  simp only [irreducibleCharacter_partitionEquivIrreducibleIndex, spechtChar_inv,
    sum_measureReal_randomTransposition_mul_spechtChar_div, Fintype.card_perm,
    Fintype.card_fin] at h
  exact_mod_cast h

/-- **The exact distance to stationarity of the random transposition walk.** For `n ≥ 1` it is
`(1 / (2 n!)) ∑_σ |∑_{μ ≠ (n)} χ^μ(1) r_μ^t χ^μ(σ)|`, the inner sum over the partitions `μ` of `n`
other than `(n)`. -/
theorem tvToStationary_randomTransposition_eq [NeZero n] (t : ℕ) :
    (randomTransposition n).multiplicativeWalk.tvToStationary (Measure.uniformOfFinset univ) t =
      (∑ σ, |∑ μ with μ ≠ Nat.Partition.indiscrete n,
        (spechtChar μ 1 : ℝ) * randomTranspositionEigenvalue μ ^ t * spechtChar μ σ|) /
          (2 * n !) := by
  classical
  rw [Measure.tvToStationary_multiplicativeWalk, Measure.tvDist_mconvolutionPower_div_two_eq _
    randomTransposition_singleton_conj, Fintype.card_perm, Fintype.card_fin]
  congr 1
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, sum_filter,
    ← (partitionEquivIrreducibleIndex n).sum_comp, ← sum_filter]
  simp only [ne_eq, irreducibleCharacter_partitionEquivIrreducibleIndex_eq_one_iff,
    irreducibleCharacter_partitionEquivIrreducibleIndex, spechtChar_inv,
    sum_measureReal_randomTransposition_mul_spechtChar_div]
  push_cast
  -- The two filtered sums differ only in their decidability instances.
  with_reducible rfl

/-- For `n ≥ 3` the random transposition walk is not exactly uniform at any time. For `n = 2` it is
uniform after one step. -/
theorem tvToStationary_randomTransposition_pos (hn : 3 ≤ n) (t : ℕ) :
    0 < (randomTransposition n).multiplicativeWalk.tvToStationary
      (Measure.uniformOfFinset univ) t := by
  have : NeZero n := ⟨by omega⟩
  rw [Measure.tvToStationary_multiplicativeWalk]
  refine div_pos (lt_of_le_of_ne tvDist_nonneg fun h0 ↦ ?_) two_pos
  -- If the law were uniform, the eigenvalue of the shape `(n - 1, 1)` would vanish.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  have hm : (3 : ℝ) ≤ m + 2 := by exact_mod_cast hn
  have hne : Nat.Partition.singletonSecondRow m ≠ _root_.Nat.Partition.indiscrete (m + 2) :=
    fun h ↦ by simpa using congrArg (fun μ ↦ μ.parts.card) h
  have h := (Measure.mconvolutionPower_eq_uniformOfFinset_univ_iff _
    randomTransposition_singleton_conj t).1 (tvDist_eq_zero_iff.1 h0.symm)
    (partitionEquivIrreducibleIndex _ (Nat.Partition.singletonSecondRow m))
    (irreducibleCharacter_partitionEquivIrreducibleIndex_eq_one_iff.not.2 hne)
  simp only [irreducibleCharacter_partitionEquivIrreducibleIndex,
    sum_measureReal_randomTransposition_mul_spechtChar_div,
    randomTranspositionEigenvalue_singletonSecondRow] at h
  refine pow_ne_zero t (Complex.ofReal_ne_zero.2 (sub_pos.2 ?_).ne') h
  rw [div_lt_one (by linarith)]
  linarith

/-- For `n ≥ 3` and `ε ≤ 0` the mixing time `t_mix(ε)` of the random transposition walk is
infinite. -/
theorem mixingTime_randomTransposition_eq_top (hn : 3 ≤ n) {ε : ℝ} (hε : ε ≤ 0) :
    (randomTransposition n).multiplicativeWalk.mixingTime (Measure.uniformOfFinset univ) ε = ⊤ :=
  Kernel.mixingTime_eq_top_iff.2 fun t ↦
    hε.trans_lt (tvToStationary_randomTransposition_pos hn t)

end TauCeti.Probability
