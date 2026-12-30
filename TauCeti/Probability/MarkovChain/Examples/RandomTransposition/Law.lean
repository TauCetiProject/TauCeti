/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.Plancherel
public import TauCeti.Probability.MarkovChain.RandomWalk
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.Eigenvalue
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow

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
  have hinv (μ : n.Partition) : spechtChar μ σ⁻¹ = spechtChar μ σ :=
    spechtChar_eq_of_isConj μ (Perm.isConj_iff_cycleType_eq.2 (Perm.cycleType_inv σ))
  rw [← (partitionEquivIrreducibleIndex n).sum_comp] at h
  simp only [irreducibleCharacter_partitionEquivIrreducibleIndex, hinv,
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
  have hn : (0 : ℝ) < n ! := by positivity
  have hterm (σ : Perm (Fin n)) : |((randomTransposition n).mconvolutionPower t).real {σ} -
      (Measure.uniformOfFinset (univ : Finset (Perm (Fin n)))).real {σ}| =
        |∑ μ with μ ≠ Nat.Partition.indiscrete n,
          (spechtChar μ 1 : ℝ) * randomTranspositionEigenvalue μ ^ t * spechtChar μ σ| / n ! := by
    have hU : (Measure.uniformOfFinset (univ : Finset (Perm (Fin n)))).real {σ} = (n ! : ℝ)⁻¹ := by
      rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ σ)]
      simp [Fintype.card_perm]
    have h := factorial_mul_measureReal_mconvolutionPower_randomTransposition_singleton t σ
    -- The term of the trivial character is `1`, which is `n!` times the uniform mass.
    rw [← add_sum_erase _ _ (mem_univ (Nat.Partition.indiscrete n)),
      randomTranspositionEigenvalue_indiscrete, spechtChar_indiscrete, spechtChar_indiscrete,
      Int.cast_one, one_pow, mul_one, mul_one] at h
    rw [hU, filter_ne', ← abs_of_pos hn, ← abs_div, abs_of_pos hn]
    congr 1
    field_simp
    linear_combination h
  rw [Measure.tvToStationary_multiplicativeWalk, tvDist_eq_tsum_abs_singleton, tsum_fintype]
  simp_rw [hterm]
  rw [← sum_div, div_div, mul_comm (n ! : ℝ)]

/-- For `n ≥ 3` the random transposition walk is not exactly uniform at any time. For `n = 2` it is
uniform after one step. -/
theorem tvToStationary_randomTransposition_pos (hn : 3 ≤ n) (t : ℕ) :
    0 < (randomTransposition n).multiplicativeWalk.tvToStationary
      (Measure.uniformOfFinset univ) t := by
  have : NeZero n := ⟨by omega⟩
  rw [Measure.tvToStationary_multiplicativeWalk]
  refine div_pos (lt_of_le_of_ne tvDist_nonneg fun h0 ↦ ?_) two_pos
  -- If the law were uniform, every term of Plancherel's identity would vanish.
  have hU := tvDist_eq_zero_iff.1 h0.symm
  have hP := factorial_mul_sum_sq_mconvolutionPower_randomTransposition_sub_inv_eq (n := n) t
  rw [hU, sum_eq_zero fun σ _ ↦ ?_, mul_zero, eq_comm, sum_eq_zero_iff_of_nonneg fun μ _ ↦ ?_] at hP
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    have hm : (3 : ℝ) ≤ m + 2 := by exact_mod_cast hn
    have hne : Nat.Partition.singletonSecondRow m ≠ _root_.Nat.Partition.indiscrete (m + 2) :=
      fun h ↦ by simpa using congrArg (fun μ ↦ μ.parts.card) h
    have h := hP _ (mem_filter.2 ⟨mem_univ _, hne⟩)
    rw [randomTranspositionEigenvalue_singletonSecondRow] at h
    refine mul_ne_zero (pow_ne_zero 2 (Int.cast_ne_zero.2 (spechtChar_one_pos _).ne'))
      (pow_ne_zero _ (sub_pos.2 ?_).ne') h
    rw [div_lt_one (by linarith)]
    linarith
  · rw [pow_mul]
    positivity
  · rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ σ)]
    simp [Fintype.card_perm]

/-- For `n ≥ 3` and `ε ≤ 0` the mixing time `t_mix(ε)` of the random transposition walk is
infinite. -/
theorem mixingTime_randomTransposition_eq_top (hn : 3 ≤ n) {ε : ℝ} (hε : ε ≤ 0) :
    (randomTransposition n).multiplicativeWalk.mixingTime (Measure.uniformOfFinset univ) ε = ⊤ :=
  Kernel.mixingTime_eq_top_iff.2 fun t ↦
    hε.trans_lt (tvToStationary_randomTransposition_pos hn t)

end TauCeti.Probability
