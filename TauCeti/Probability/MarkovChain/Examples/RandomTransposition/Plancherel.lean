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
of `μ`. Equivalently `r_μ = 1/n + ((n - 1)/n) χ^μ(τ)/χ^μ(1)` for a transposition `τ`. This number is
real, which is why no modulus appears below.

## Main definitions

* `TauCeti.Probability.randomTranspositionEigenvalue`: the number `r_μ`.

## Main statements

* `TauCeti.Probability.randomTransposition_singleton_conj`: the law of a random transposition is
  constant on conjugacy classes.
* `TauCeti.Probability.sum_measureReal_randomTransposition_mul_spechtChar`: the Fourier coefficient
  `∑_σ P(σ) χ^μ(σ)` is `χ^μ(1) r_μ`.
* `TauCeti.Probability.randomTranspositionEigenvalue_indiscrete` and
  `TauCeti.Probability.randomTranspositionEigenvalue_ones`: `r_μ` is `1` for `μ = (n)` and
  `2/n - 1` for `μ = (1ⁿ)`.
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

/-- A Young diagram with at most one cell has content sum zero: its only possible cell is
`(0, 0)`. -/
private theorem sum_cellContent_eq_zero_of_card_le_one {D : YoungDiagram} (h : D.card ≤ 1) :
    ∑ c ∈ D.cells, cellContent c = 0 := by
  refine sum_eq_zero fun c hc ↦ ?_
  have h0 : ((0, 0) : ℕ × ℕ) ∈ D.cells := by
    rw [mem_cells] at hc ⊢
    exact D.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc
  rw [card_le_one.mp h c hc _ h0, cellContent_mk, sub_self]

/-- The sum of the values of a Specht character over all pairs of positions `(a, b)`, at the
transposition `(a b)`, which is the identity when `a = b`, is `(n + 2 C(μ)) χ^μ(1)`. -/
private theorem sum_sum_spechtChar_swap (μ : n.Partition) :
    ∑ a : Fin n, ∑ b : Fin n, (spechtChar μ (swap a b) : ℝ) =
      (n + 2 * ((∑ c ∈ (ofPartition μ).cells, cellContent c : ℤ) : ℝ)) * spechtChar μ 1 := by
  rcases lt_or_ge n 2 with hn | hn
  · -- With at most one card every transposition is the identity, and the content sum vanishes.
    have hC : ∑ c ∈ (ofPartition μ).cells, cellContent c = 0 :=
      sum_cellContent_eq_zero_of_card_le_one (by rw [card_ofPartition]; omega)
    have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    simp only [Subsingleton.elim _ (1 : Perm (Fin n)), sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hC, Int.cast_zero, mul_zero, add_zero]
    interval_cases n <;> simp
  · -- Every transposition `(a b)` with `a ≠ b` is conjugate to `τ = (0 1)`.
    set τ : Perm (Fin n) := swap ⟨0, by omega⟩ ⟨1, by omega⟩ with hτ
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have hval (a b : Fin n) : (spechtChar μ (swap a b) : ℝ) =
        spechtChar μ τ + if a = b then (spechtChar μ 1 : ℝ) - spechtChar μ τ else 0 := by
      split_ifs with hab
      · rw [hab, swap_self, ← Perm.one_def]
        ring
      · rw [spechtChar_eq_of_isConj μ (Perm.isConj_swap hab h01), add_zero]
    have hfrob := mul_spechtChar_swap μ h01
    rw [← hτ] at hfrob
    simp only [hval, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_eq, mem_univ, ite_true]
    have hfrob' : (n : ℝ) * (n - 1) * spechtChar μ τ =
        2 * ((∑ c ∈ (ofPartition μ).cells, cellContent c : ℤ) : ℝ) * spechtChar μ 1 := by
      exact_mod_cast hfrob
    linear_combination hfrob'

/-- The random transposition walk acts by `r_{(n)} = 1` on the trivial representation. -/
@[simp]
theorem randomTranspositionEigenvalue_indiscrete [NeZero n] :
    randomTranspositionEigenvalue (Nat.Partition.indiscrete n) = 1 := by
  have h := sum_sum_spechtChar_swap (Nat.Partition.indiscrete n)
  simp only [spechtChar_indiscrete, Int.cast_one, mul_one, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [randomTranspositionEigenvalue_def]
  field_simp [NeZero.ne n]
  linear_combination -h

/-- The random transposition walk acts by `r_{(1ⁿ)} = 2/n - 1` on the sign representation. -/
@[simp]
theorem randomTranspositionEigenvalue_ones [NeZero n] :
    randomTranspositionEigenvalue (Nat.Partition.ones n) = 2 / n - 1 := by
  have h := sum_sum_spechtChar_swap (Nat.Partition.ones n)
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

variable [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]

/-- A weighted sum against the law of a random transposition is the average over all pairs of
positions. -/
private theorem sum_measureReal_randomTransposition_mul (f : Perm (Fin n) → ℝ) :
    ∑ σ, (randomTransposition n).real {σ} * f σ = ((n : ℝ) ^ 2)⁻¹ * ∑ a, ∑ b, f (swap a b) := by
  have h := (integral_fintype (μ := randomTransposition n) (f := f) .of_finite).symm.trans
    (integral_randomTransposition f)
  simpa only [smul_eq_mul] using h

/-- **The law of a random transposition is constant on conjugacy classes**: conjugation permutes
the transpositions and fixes the identity. -/
theorem randomTransposition_singleton_conj (σ τ : Perm (Fin n)) :
    randomTransposition n {τ * σ * τ⁻¹} = randomTransposition n {σ} := by
  by_cases h : ∃ a b, swap a b = σ
  · obtain ⟨a, b, rfl⟩ := h
    rw [← swap_apply_apply]
    rcases eq_or_ne a b with rfl | hab
    · simp only [swap_self]
    · rw [randomTransposition_singleton_swap hab,
        randomTransposition_singleton_swap (τ.injective.ne hab)]
  · have h' : ¬∃ a b, swap a b = τ * σ * τ⁻¹ := by
      rintro ⟨a, b, hab⟩
      refine h ⟨τ⁻¹ a, τ⁻¹ b, ?_⟩
      rw [swap_apply_apply, hab]
      group
    rw [not_ne_iff.mp (mt randomTransposition_singleton_ne_zero_iff.mp h),
      not_ne_iff.mp (mt randomTransposition_singleton_ne_zero_iff.mp h')]

/-- **The Fourier coefficients of a random transposition.** For a partition `μ` of `n`,
`∑_σ P(σ) χ^μ(σ) = χ^μ(1) r_μ`, where `P` is the law of a random transposition, `χ^μ` is the Specht
character and `r_μ = 1/n + 2 C(μ) / n²` (`TauCeti.Probability.randomTranspositionEigenvalue`). -/
theorem sum_measureReal_randomTransposition_mul_spechtChar (μ : n.Partition) :
    ∑ σ, (randomTransposition n).real {σ} * (spechtChar μ σ : ℝ) =
      spechtChar μ 1 * randomTranspositionEigenvalue μ := by
  rw [sum_measureReal_randomTransposition_mul, sum_sum_spechtChar_swap,
    randomTranspositionEigenvalue_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · field_simp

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
  have hdeg : (characterDegree ℂ (partitionEquivIrreducibleIndex n μ) : ℝ) = spechtChar μ 1 := by
    have h := irreducibleCharacter_one ℂ (partitionEquivIrreducibleIndex n μ)
    simp only [hχ] at h
    exact_mod_cast h.symm
  have hr : (∑ σ, ((randomTransposition n).real {σ} : ℂ) * (spechtChar μ σ : ℂ)) /
      (spechtChar μ 1 : ℂ) = (randomTranspositionEigenvalue μ : ℂ) := by
    have h := congrArg ((↑) : ℝ → ℂ) (sum_measureReal_randomTransposition_mul_spechtChar μ)
    push_cast at h
    rw [h, mul_div_cancel_left₀ _ (by exact_mod_cast (spechtChar_one_pos μ).ne')]
  simp only [ne_eq, hone]
  simp only [hχ, hr, hdeg, Complex.norm_real, Real.norm_eq_abs, pow_mul, sq_abs]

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
