/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.FiniteGroup.ConjInvariant
public import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis
import TauCeti.RepresentationTheory.Symmetric.Specht.Transposition

/-!
# Plancherel's identity for random transpositions

The law `P = randomTransposition n` of a random transposition of `n` cards gives mass `1/n` to the
identity and `2/n²` to each transposition, so it is constant on conjugacy classes. The irreducible
complex characters of the symmetric group `Sₙ` are the Specht characters `χ^μ`, one for each
partition `μ` of `n`, so the upper bound lemma for measures constant on conjugacy classes
(`MeasureTheory.Measure.card_mul_sum_sq_mconvolutionPower_sub_inv_card_eq`) becomes a sum over the
partitions of `n`. By Frobenius's formula (`TauCeti.mul_spechtChar_swap`) the scalar by which
`∑_σ P(σ) σ` acts on the Specht module `S^μ` is

`r_μ = 1/n + 2 C(μ) / n²`,

where `C(μ) = ∑_{(r, c) ∈ μ} (c - r)` is the sum of the contents of the cells of the Young diagram
of `μ`. Equivalently `r_μ = 1/n + ((n - 1)/n) χ^μ(τ)/χ^μ(1)` for a transposition `τ`
(`TauCeti.Probability.randomTranspositionEigenvalue_eq_spechtChar_swap`). This number is real,
which is why no modulus appears below.

## Main definitions

* `TauCeti.Probability.randomTranspositionEigenvalue`: the number `r_μ`.

## Main statements

* `TauCeti.Probability.randomTranspositionEigenvalue_eq_spechtChar_swap`: the character-ratio
  form of `r_μ`.
* `TauCeti.Probability.sum_measureReal_randomTransposition_mul_spechtChar`: the Fourier coefficient
  `∑_σ P(σ) χ^μ(σ)` is `χ^μ(1) r_μ`.
* `TauCeti.Probability.randomTranspositionEigenvalue_indiscrete` and
  `TauCeti.Probability.randomTranspositionEigenvalue_ones`: `r_μ` is `1` for `μ = (n)` and
  `2/n - 1` for `μ = (1ⁿ)`.
* `TauCeti.Probability.randomTranspositionEigenvalue_conjugate`: `r_ν = 2/n - r_μ` for the conjugate
  partition `ν` of `μ`.
* `TauCeti.Probability.factorial_mul_sum_sq_mconvolutionPower_randomTransposition_sub_inv_eq`:
  **Plancherel's identity** `n! ∑_σ (P^{*t}(σ) - 1/n!)² = ∑_{μ ≠ (n)} (χ^μ(1))² r_μ^(2t)`.
* `TauCeti.Probability.four_mul_sq_tvDist_mconvolutionPower_randomTransposition_div_two_le`: the
  **upper bound lemma** `4 ‖P^{*t} - U‖² ≤ ∑_{μ ≠ (n)} (χ^μ(1))² r_μ^(2t)`, where `U` is the uniform
  law and `‖P^{*t} - U‖ = tvDist P^{*t} U / 2`.

## References

* P. Diaconis and M. Shahshahani, *Generating a random permutation with random transpositions*,
  Z. Wahrsch. Verw. Gebiete 57 (1981), 159–179.
* L. Saloff-Coste, *Random walks on finite groups*, in H. Kesten (ed.), *Probability on discrete
  structures*, Encyclopaedia Math. Sci. 110, Springer, 2004, pp. 263–346: Section 9.2, p. 327.
-/

public section

open Finset MeasureTheory Equiv YoungDiagram
open scoped Nat

namespace TauCeti.Probability

variable {n : ℕ}

/-- The eigenvalue `r_μ = 1/n + 2 C(μ) / n²` of the random transposition walk on the Specht module
of shape `μ`, where `C(μ)` is the sum of the contents `c - r` of the cells `(r, c)` of the Young
diagram of `μ`. -/
noncomputable def randomTranspositionEigenvalue (μ : n.Partition) : ℝ :=
  (n : ℝ)⁻¹ + 2 * ((∑ c ∈ (ofPartition μ).cells, cellContent c : ℤ) : ℝ) / (n : ℝ) ^ 2

/-- The defining formula of `TauCeti.Probability.randomTranspositionEigenvalue`. -/
theorem randomTranspositionEigenvalue_def (μ : n.Partition) :
    randomTranspositionEigenvalue μ =
      (n : ℝ)⁻¹ + 2 * ((∑ c ∈ (ofPartition μ).cells, cellContent c : ℤ) : ℝ) / (n : ℝ) ^ 2 :=
  (rfl)

/-- `TauCeti.sum_sum_spechtChar_swap` read in `ℝ`. -/
private theorem sum_sum_spechtChar_swap_real (μ : n.Partition) :
    ∑ a : Fin n, ∑ b : Fin n, (spechtChar μ (swap a b) : ℝ) =
      (n + 2 * ((∑ c ∈ (ofPartition μ).cells, cellContent c : ℤ) : ℝ)) * spechtChar μ 1 := by
  exact_mod_cast sum_sum_spechtChar_swap μ

/-- The eigenvalue `r_μ` in the character-ratio form
`r_μ = 1/n + ((n - 1)/n) χ^μ(τ)/χ^μ(1)` for a transposition `τ = (i j)`, by Frobenius's formula
(`TauCeti.mul_spechtChar_swap`). -/
theorem randomTranspositionEigenvalue_eq_spechtChar_swap (μ : n.Partition) {i j : Fin n}
    (hij : i ≠ j) :
    randomTranspositionEigenvalue μ =
      (n : ℝ)⁻¹ + (n - 1) / n * spechtChar μ (swap i j) / spechtChar μ 1 := by
  have hfrob : (n : ℝ) * (n - 1) * spechtChar μ (swap i j) =
      2 * ((∑ c ∈ (ofPartition μ).cells, cellContent c : ℤ) : ℝ) * spechtChar μ 1 := by
    exact_mod_cast mul_spechtChar_swap μ hij
  have hn : (n : ℝ) ≠ 0 := by
    have := Fin.pos i
    positivity
  have hχ : (spechtChar μ 1 : ℝ) ≠ 0 := by exact_mod_cast (spechtChar_one_pos μ).ne'
  rw [randomTranspositionEigenvalue_def]
  field_simp
  linear_combination -hfrob

/-- The random transposition walk acts by `r_{(n)} = 1` on the trivial representation. -/
@[simp]
theorem randomTranspositionEigenvalue_indiscrete [NeZero n] :
    randomTranspositionEigenvalue (Nat.Partition.indiscrete n) = 1 := by
  have h := sum_sum_spechtChar_swap_real (Nat.Partition.indiscrete n)
  simp only [spechtChar_indiscrete, Int.cast_one, mul_one, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [randomTranspositionEigenvalue_def]
  field_simp [NeZero.ne n]
  linear_combination -h

/-- The random transposition walk acts by `r_{(1ⁿ)} = 2/n - 1` on the sign representation. -/
@[simp]
theorem randomTranspositionEigenvalue_ones [NeZero n] :
    randomTranspositionEigenvalue (Nat.Partition.ones n) = 2 / n - 1 := by
  have h := sum_sum_spechtChar_swap_real (Nat.Partition.ones n)
  have hsign (a : Fin n) : ∑ b, ((Perm.sign (swap a b) : ℤ) : ℝ) = 2 - n := by
    have hval (b : Fin n) : ((Perm.sign (swap a b) : ℤ) : ℝ) = -1 + if a = b then 2 else 0 := by
      rw [Perm.sign_swap']
      split_ifs <;> norm_num
    simp only [hval, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_eq, mem_univ, ite_true]
    ring
  simp only [spechtChar_ones, map_one, Units.val_one, Int.cast_one, mul_one, hsign, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [randomTranspositionEigenvalue_def]
  field_simp [NeZero.ne n]
  linear_combination -h

/-- Conjugating the partition `μ` replaces the eigenvalue `r_μ` by `2/n - r_μ`. -/
@[simp]
theorem randomTranspositionEigenvalue_conjugate (μ : n.Partition) :
    randomTranspositionEigenvalue μ.conjugate = 2 / n - randomTranspositionEigenvalue μ := by
  rw [randomTranspositionEigenvalue_def, randomTranspositionEigenvalue_def, ofPartition_conjugate,
    sum_cellContent_transpose]
  push_cast
  ring

variable [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]

/-- A weighted sum against the law of a random transposition is the average over all pairs of
positions. -/
private theorem sum_measureReal_randomTransposition_mul (f : Perm (Fin n) → ℝ) :
    ∑ σ, (randomTransposition n).real {σ} * f σ = ((n : ℝ) ^ 2)⁻¹ * ∑ a, ∑ b, f (swap a b) := by
  have h := (integral_fintype (μ := randomTransposition n) (f := f) .of_finite).symm.trans
    (integral_randomTransposition f)
  simpa only [smul_eq_mul] using h

/-- **The Fourier coefficients of a random transposition.** For a partition `μ` of `n`,
`∑_σ P(σ) χ^μ(σ) = χ^μ(1) r_μ`, where `P` is the law of a random transposition, `χ^μ` is the Specht
character and `r_μ = 1/n + 2 C(μ) / n²` (`TauCeti.Probability.randomTranspositionEigenvalue`). -/
theorem sum_measureReal_randomTransposition_mul_spechtChar (μ : n.Partition) :
    ∑ σ, (randomTransposition n).real {σ} * (spechtChar μ σ : ℝ) =
      spechtChar μ 1 * randomTranspositionEigenvalue μ := by
  rw [sum_measureReal_randomTransposition_mul, sum_sum_spechtChar_swap_real,
    randomTranspositionEigenvalue_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · field_simp

/-- The normalized complex character average of the shuffle is its content eigenvalue. -/
theorem sum_measureReal_randomTransposition_mul_spechtChar_div (μ : n.Partition) :
    (∑ σ, ((randomTransposition n).real {σ} : ℂ) * (spechtChar μ σ : ℂ)) /
      (spechtChar μ 1 : ℂ) = (randomTranspositionEigenvalue μ : ℂ) := by
  have h := congrArg ((↑) : ℝ → ℂ) (sum_measureReal_randomTransposition_mul_spechtChar μ)
  push_cast at h
  rw [h, mul_div_cancel_left₀ _ (by exact_mod_cast (spechtChar_one_pos μ).ne')]

/-- The expected character after `t` shuffles is the degree times the `t`-th power of the
content eigenvalue. -/
theorem sum_measureReal_mconvolutionPower_randomTransposition_mul_spechtChar (μ : n.Partition)
    (t : ℕ) :
    ∑ σ, (((randomTransposition n).mconvolutionPower t).real {σ} : ℂ) * spechtChar μ σ =
      (spechtChar μ 1 : ℂ) * (randomTranspositionEigenvalue μ : ℂ) ^ t := by
  have h := Measure.sum_measureReal_mconvolutionPower_mul_irreducibleCharacter
    (randomTransposition n) randomTransposition_singleton_conj
    (partitionEquivIrreducibleIndex n μ) t
  simp only [irreducibleCharacter_partitionEquivIrreducibleIndex,
    sum_measureReal_randomTransposition_mul_spechtChar_div] at h
  exact h

open scoped Classical in
/-- The character sum of the upper bound lemma for the law of a random transposition, read as a sum
over the partitions of `n`: the term of the Specht character `χ^μ` is `(χ^μ(1))² r_μ^(2t)`, and the
trivial character is `χ^{(n)}`. -/
private theorem sum_irreducibleCharacter_randomTransposition_eq (t : ℕ) :
    ∑ i with irreducibleCharacter ℂ i ≠ 1, (characterDegree ℂ i : ℝ) ^ 2 *
        ‖(∑ σ, ((randomTransposition n).real {σ} : ℂ) * irreducibleCharacter ℂ i σ) /
          irreducibleCharacter ℂ i 1‖ ^ (2 * t) =
      ∑ μ with μ ≠ Nat.Partition.indiscrete n,
        (spechtChar μ 1 : ℝ) ^ 2 * randomTranspositionEigenvalue μ ^ (2 * t) := by
  rw [sum_filter, sum_filter, ← (partitionEquivIrreducibleIndex n).sum_comp]
  refine sum_congr rfl fun μ _ ↦ ?_
  have hχ : irreducibleCharacter ℂ (partitionEquivIrreducibleIndex n μ) =
      fun σ ↦ (spechtChar μ σ : ℂ) :=
    funext (irreducibleCharacter_partitionEquivIrreducibleIndex μ)
  -- The trivial character is the Specht character of shape `(n)`.
  have hone : irreducibleCharacter ℂ (partitionEquivIrreducibleIndex n μ) = 1 ↔
      μ = Nat.Partition.indiscrete n := by
    have h1 : irreducibleCharacter ℂ (partitionEquivIrreducibleIndex n
        (Nat.Partition.indiscrete n)) = 1 := by
      funext σ
      simp
    rw [← h1, (irreducibleCharacter_injective ℂ).eq_iff,
      (partitionEquivIrreducibleIndex n).injective.eq_iff]
  simp only [ne_eq, hone]
  simp only [hχ, sum_measureReal_randomTransposition_mul_spechtChar_div,
    characterDegree_partitionEquivIrreducibleIndex, Complex.norm_real, Real.norm_eq_abs,
    pow_mul, sq_abs]
  rw [spechtChar_one, finrank_spechtModule, Int.cast_natCast]

/-- **Plancherel's identity for random transpositions.** For `n ≥ 1`, the law `P` of a random
transposition of `n` cards and every `t`,

`n! ∑_σ (P^{*t}(σ) - 1/n!)² = ∑_{μ ≠ (n)} (χ^μ(1))² r_μ^(2t)`,

the sum over the partitions `μ` of `n` other than `(n)`, with `χ^μ` the Specht character and
`r_μ = 1/n + 2 C(μ) / n²` (`TauCeti.Probability.randomTranspositionEigenvalue`). -/
theorem factorial_mul_sum_sq_mconvolutionPower_randomTransposition_sub_inv_eq [NeZero n] (t : ℕ) :
    (n ! : ℝ) * ∑ σ, (((randomTransposition n).mconvolutionPower t).real {σ} - (n ! : ℝ)⁻¹) ^ 2 =
      ∑ μ with μ ≠ Nat.Partition.indiscrete n,
        (spechtChar μ 1 : ℝ) ^ 2 * randomTranspositionEigenvalue μ ^ (2 * t) := by
  have h := Measure.card_mul_sum_sq_mconvolutionPower_sub_inv_card_eq (randomTransposition n)
    randomTransposition_singleton_conj t
  rwa [sum_irreducibleCharacter_randomTransposition_eq, Fintype.card_perm, Fintype.card_fin] at h

/-- **The upper bound lemma for random transpositions.** For `n ≥ 1`, the law `P` of a random
transposition of `n` cards and every `t`,

`4 ‖P^{*t} - U‖² ≤ ∑_{μ ≠ (n)} (χ^μ(1))² r_μ^(2t)`,

where `U` is the uniform law on the permutations, `‖P^{*t} - U‖ = tvDist P^{*t} U / 2` is the total
variation distance normalized to lie in `[0, 1]`, and the right side is that of
`TauCeti.Probability.factorial_mul_sum_sq_mconvolutionPower_randomTransposition_sub_inv_eq`. -/
theorem four_mul_sq_tvDist_mconvolutionPower_randomTransposition_div_two_le [NeZero n] (t : ℕ) :
    4 * (tvDist ((randomTransposition n).mconvolutionPower t) (Measure.uniformOfFinset univ) / 2)
        ^ 2 ≤
      ∑ μ with μ ≠ Nat.Partition.indiscrete n,
        (spechtChar μ 1 : ℝ) ^ 2 * randomTranspositionEigenvalue μ ^ (2 * t) := by
  have h := Measure.four_mul_sq_tvDist_mconvolutionPower_div_two_le (randomTransposition n)
    randomTransposition_singleton_conj t
  rwa [sum_irreducibleCharacter_randomTransposition_eq] at h

end TauCeti.Probability
