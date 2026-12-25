/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.FiniteGroup.RandomTransposition.Basic
public import TauCeti.Probability.FiniteGroup.RandomTransposition.Eigenvalue
public import TauCeti.Probability.FiniteGroup.ConjInvariant
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character
public import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
import TauCeti.RepresentationTheory.Symmetric.Specht.Transposition

/-!
# The character expansion for random transpositions

For a partition `μ` of `n`, write `d` for its number of standard tableaux and `C` for its
content sum. Frobenius's formula `TauCeti.mul_spechtChar_swap` gives an average character
value of `d (n + 2 C) / n²` after one shuffle. Thus the Fourier scalar is the real number
`r = μ.randomTranspositionEigenvalue`.

For a nonempty deck, the contribution of this shape to the squared relative `L²` distance
after `t` shuffles is `d² r^(2t)` if the shape is nontrivial. The sum over all such shapes
is the exact squared distance and bounds the square of twice the normalized total variation
distance. This reduces estimates of the mixing time to estimates on partitions.

## References

* L. Saloff-Coste, *Random walks on finite groups*, 2004, Theorem 9.1 and §9.2, pp. 326–327.
* P. Diaconis and M. Shahshahani, *Generating a random permutation with random
  transpositions*, 1981.
-/

public section

open Equiv Finset MeasureTheory YoungDiagram

namespace TauCeti.Probability

variable (n : ℕ) [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]

/-- The normalized character average of the shuffle is its content eigenvalue. -/
theorem sum_randomTransposition_real_mul_spechtChar_div (μ : n.Partition) :
    (∑ σ, ((randomTransposition n).real {σ} : ℂ) * spechtChar μ σ) / (spechtChar μ 1 : ℂ) =
      μ.randomTranspositionEigenvalue := by
  have havg := integral_randomTransposition n (fun σ ↦ (spechtChar μ σ : ℂ))
  rw [integral_fintype Integrable.of_finite] at havg
  simp only [Complex.real_smul] at havg
  rw [havg]
  rcases n with _ | _ | m
  · simp [Nat.Partition.randomTranspositionEigenvalue_def]
  · rw [Subsingleton.elim (α := Nat.Partition 1) μ (Nat.Partition.indiscrete 1)]
    simp
  -- Sum Frobenius's formula over the off-diagonal ordered pairs.
  let s := (univ : Finset (Fin (m + 2)))
  have hcard : (s.offDiag.card : ℤ) = ((m + 2 : ℕ) : ℤ) * (((m + 2 : ℕ) : ℤ) - 1) := by
    simp [s, ← Nat.mul_sub_one]
    omega
  have hoff : ∑ p ∈ s.offDiag, spechtChar μ (swap p.1 p.2) =
      2 * (∑ c ∈ (ofPartition μ).cells, cellContent c) * spechtChar μ 1 := by
    have hne : (s.offDiag.card : ℤ) ≠ 0 := by
      rw [hcard]
      apply mul_ne_zero <;> omega
    apply mul_left_cancel₀ hne
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [hcard]
    exact mul_spechtChar_swap μ (mem_offDiag.mp hp).2.2
  have hsum : ∑ p : Fin (m + 2) × Fin (m + 2), spechtChar μ (swap p.1 p.2) =
      (((m + 2 : ℕ) : ℤ) + 2 * ∑ c ∈ (ofPartition μ).cells, cellContent c) * spechtChar μ 1 := by
    rw [← univ_product_univ, ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _),
      hoff, sum_diag, add_mul]
    simp only [swap_eq_one_iff.mpr (Eq.refl _), sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hd : (spechtChar μ 1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (spechtChar_one_pos μ).ne'
  rw [← Int.cast_sum, hsum, Nat.Partition.randomTranspositionEigenvalue_def]
  push_cast
  field_simp
  ring

/-- The expected character after `t` shuffles is the degree times the `t`-th power of the
content eigenvalue. -/
theorem sum_mconvolutionPower_randomTransposition_real_mul_spechtChar (μ : n.Partition)
    (t : ℕ) :
    ∑ σ, (((randomTransposition n).mconvolutionPower t).real {σ} : ℂ) * spechtChar μ σ =
      (spechtChar μ 1 : ℂ) * (μ.randomTranspositionEigenvalue : ℂ) ^ t := by
  have h := Measure.sum_measureReal_mconvolutionPower_mul_irreducibleCharacter
    (randomTransposition n) (randomTransposition_apply_singleton_conj n)
    (partitionEquivIrreducibleIndex n μ) t
  simp only [irreducibleCharacter_partitionEquivIrreducibleIndex,
    sum_randomTransposition_real_mul_spechtChar_div] at h
  exact h

variable [NeZero n]

/-- **The squared relative L² distance for random transpositions**, summed over partitions
other than the one-row shape. The weight of each shape is the square of
its number of standard tableaux. -/
theorem factorial_mul_sum_sq_mconvolutionPower_randomTransposition_sub_inv_factorial_eq (t : ℕ) :
    (n.factorial : ℝ) * ∑ σ, (((randomTransposition n).mconvolutionPower t).real {σ} -
        (n.factorial : ℝ)⁻¹) ^ 2 =
      ∑ μ : n.Partition with μ ≠ Nat.Partition.indiscrete n,
        (standardCount (ofPartition μ) : ℝ) ^ 2 * μ.randomTranspositionEigenvalue ^ (2 * t) := by
  classical
  have h := Measure.card_mul_sum_sq_mconvolutionPower_sub_inv_card_eq (randomTransposition n)
    (randomTransposition_apply_singleton_conj n) t
  rw [Fintype.card_perm, Fintype.card_fin] at h
  refine h.trans (Finset.sum_equiv (partitionEquivIrreducibleIndex n).symm ?_ ?_)
  · intro i
    have htriv : irreducibleCharacter ℂ
        (partitionEquivIrreducibleIndex n (Nat.Partition.indiscrete n)) = 1 := by
      funext σ
      simp
    simp only [mem_filter, mem_univ, true_and, ne_eq, ← htriv,
      (irreducibleCharacter_injective ℂ).eq_iff, Equiv.symm_apply_eq]
  · intro i _
    obtain ⟨μ, rfl⟩ := (partitionEquivIrreducibleIndex n).surjective i
    have hd := irreducibleCharacter_one ℂ (partitionEquivIrreducibleIndex n μ)
    rw [irreducibleCharacter_partitionEquivIrreducibleIndex, spechtChar_one,
      finrank_spechtModule] at hd
    have hdeg : characterDegree ℂ (partitionEquivIrreducibleIndex n μ) =
        standardCount (ofPartition μ) := by exact_mod_cast hd.symm
    simp only [Equiv.symm_apply_apply, hdeg, irreducibleCharacter_partitionEquivIrreducibleIndex,
      sum_randomTransposition_real_mul_spechtChar_div, Complex.norm_real, Real.norm_eq_abs,
      (even_two.mul_right t).pow_abs]

/-- The upper bound lemma for the random transposition shuffle, in terms of the shapes of
standard tableaux. -/
theorem four_mul_sq_tvDist_mconvolutionPower_randomTransposition_div_two_le (t : ℕ) :
    4 * (tvDist ((randomTransposition n).mconvolutionPower t) (Measure.uniformOfFinset univ) /
        2) ^ 2 ≤
      ∑ μ : n.Partition with μ ≠ Nat.Partition.indiscrete n,
        (standardCount (ofPartition μ) : ℝ) ^ 2 * μ.randomTranspositionEigenvalue ^ (2 * t) := by
  have h := Measure.four_mul_sq_tvDist_div_two_le_re_plancherelSum
    ((randomTransposition n).mconvolutionPower t)
  rwa [← Measure.card_mul_sum_sq_sub_inv_card_eq_plancherelSum, Complex.ofReal_re,
    Fintype.card_perm, Fintype.card_fin,
    factorial_mul_sum_sq_mconvolutionPower_randomTransposition_sub_inv_factorial_eq] at h

end TauCeti.Probability
