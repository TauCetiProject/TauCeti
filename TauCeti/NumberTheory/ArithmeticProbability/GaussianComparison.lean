/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticProbability.Moments
public import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.NumberTheory.ArithmeticProbability.PairedSupports
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.Data.Nat.Factorial.DoubleFactorial

/-!
# Gaussian comparison for finite prime sums

For a finite set of primes `P`, count how many members divide a uniform integer in
`{1, …, m + 1}`. We center the count at the independent model mean `∑ p ∈ P, 1 / p` and
compare its moments with those of a centered Gaussian of variance `V = ∑ p ∈ P, v p`,
where `v p = (1 / p) (1 - 1 / p)`.

The finite bounds separate the counting error from the terms with small support in the
multinomial expansion. At even orders there is an additional collision error from replacing
products of distinct variances by a power of `V`. At odd orders there is no paired term.
Keeping these errors explicit allows the prime cutoff to vary with the moment order in
the method of moments for the Erdős–Kac theorem.

The argument works for pairwise coprime moduli. The modulus `1` contributes zero after
centering, and the bounds also cover the empty set and zero variance.

## References

* A. Granville and K. Soundararajan, *Sieving and the Erdős–Kac theorem*, in Equidistribution in
  Number Theory, An Introduction, Springer (2007), 15–27, proof of Proposition 2.
-/

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Nat

namespace ArithmeticFunction

noncomputable section

variable {P : Finset ℕ}

/-- The summand indexed by the multiplicities `α` in the unit-weight model moment. -/
private def modelTerm (P : Finset ℕ) (α : ℕ → ℕ) : ℝ :=
  (Nat.multinomial P α : ℝ) * ∏ p ∈ P,
    ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p)

/-- Among nonvanishing terms, the unpaired ones are exactly those on small supports. -/
private lemma unpaired_iff_of_modelTerm_ne_zero {k : ℕ} (hk : k ≠ 0) {α : ℕ → ℕ}
    (hα : α ∈ P.piAntidiag k) (hne : modelTerm P α ≠ 0) :
    (¬ ∀ p ∈ P, α p = 0 ∨ α p = 2) ↔ #{p ∈ P | α p ≠ 0} ≤ (k - 1) / 2 := by
  let S := {p ∈ P | α p ≠ 0}
  have htwo (p : ℕ) (hp : p ∈ S) : 2 ≤ α p := by
    obtain ⟨hpP, hp0⟩ := mem_filter.1 hp
    have h1 : α p ≠ 1 := by
      intro h
      exact hne (mul_eq_zero_of_right _ (prod_eq_zero hpP (by rw [h]; ring)))
    omega
  have hsum : ∑ p ∈ S, α p = k := (sum_filter_ne_zero P).trans (mem_piAntidiag.1 hα).1
  have hle := sum_le_sum htwo
  have heq := sum_eq_sum_iff_of_le htwo
  rw [hsum, sum_const, smul_eq_mul] at hle heq
  have hpair : (∀ p ∈ P, α p = 0 ∨ α p = 2) ↔ #S * 2 = k := by
    rw [heq]
    simp only [S, mem_filter]
    grind
  rw [hpair]
  dsimp only [S] at hle ⊢
  omega

/-- The empirical moment differs from the full model moment by the counting error.
We discard the deterministic modulus `1` before applying the weighted comparison. -/
private lemma abs_integral_sub_model_le (hP : (P : Set ℕ).Pairwise Nat.Coprime) (k m : ℕ) :
    |∫ n, (primeDivisibilitySum P (fun _ ↦ 1) n - ∑ p ∈ P, (p : ℝ)⁻¹) ^ k
        ∂(empiricalMeasure (· + 1) m : Measure ℕ) -
      ∑ α ∈ (P.erase 1).piAntidiag k, modelTerm (P.erase 1) α| ≤
        (3 / 2) ^ k * (#P : ℝ) ^ k / (m + 1 : ℝ) := by
  have h := abs_integral_primeDivisibilitySum_sub_pow_empiricalMeasure_add_one_sub_le
    (hP.mono (coe_subset.2 (erase_subset 1 P))) (notMem_erase _ _) (fun _ ↦ 1) k m
  rw [sum_piFinset_prod_mul_prod_image_eq_sum_piAntidiag _ (fun _ ↦ 1) k] at h
  have herase (i : ℕ) :
      primeDivisibilitySum (P.erase 1) (fun _ ↦ 1) (i + 1) -
          (∑ p ∈ P.erase 1, (1 : ℝ) / p) =
        primeDivisibilitySum P (fun _ ↦ 1) (i + 1) - ∑ p ∈ P, (1 : ℝ) / p := by
    rw [primeDivisibilitySum_sub_sum_eq_sum_centered _ _ i.succ_ne_zero,
      primeDivisibilitySum_sub_sum_eq_sum_centered _ _ i.succ_ne_zero]
    exact sum_erase P (by simp)
  rw [integral_empiricalMeasure_add_one] at h ⊢
  simp_rw [herase] at h
  simp only [one_pow, one_mul, abs_one, sum_const, nsmul_eq_mul, mul_one, one_div] at h
  refine h.trans ?_
  gcongr
  exact erase_subset _ _

/-- After discarding the unpaired terms, the error increases by at most the small-support
bound. This works for both parities. -/
private lemma abs_integral_sub_paired_le (hP : (P : Set ℕ).Pairwise Nat.Coprime)
    {k : ℕ} (hk : k ≠ 0) (m : ℕ) :
    |∫ n, (primeDivisibilitySum P (fun _ ↦ 1) n - ∑ p ∈ P, (p : ℝ)⁻¹) ^ k
        ∂(empiricalMeasure (· + 1) m : Measure ℕ) -
      ∑ α ∈ (P.erase 1).piAntidiag k with ∀ p ∈ P.erase 1, α p = 0 ∨ α p = 2,
        modelTerm (P.erase 1) α| ≤
      (3 / 2) ^ k * (#P : ℝ) ^ k / (m + 1 : ℝ) +
        k.factorial * ∑ s ∈ Icc 1 ((k - 1) / 2), ((k - s - 1).choose (s - 1) : ℝ) *
          (∑ p ∈ P, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)) ^ s / (2 ^ s * s.factorial) := by
  let S := P.erase 1
  let paired (α : ℕ → ℕ) := ∀ p ∈ S, α p = 0 ∨ α p = 2
  have hsplit := sum_filter_add_sum_filter_not (S.piAntidiag k) paired (modelTerm S)
  have hrest : (∑ α ∈ S.piAntidiag k with ¬ paired α, modelTerm S α) =
      ∑ α ∈ S.piAntidiag k with #{p ∈ S | α p ≠ 0} ≤ (k - 1) / 2, modelTerm S α := by
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun α hα ↦ ?_
    by_cases h : modelTerm S α = 0
    · simp [h]
    · simp only [paired, unpaired_iff_of_modelTerm_ne_zero hk hα h]
  refine (abs_sub_le _ _ _).trans (add_le_add (abs_integral_sub_model_le hP k m) ?_)
  rw [← hsplit, add_sub_cancel_left, hrest]
  unfold modelTerm
  rw [abs_of_nonneg (sum_multinomial_mul_prod_nonneg S _)]
  have h := sum_filter_piAntidiag_card_filter_ne_zero_le_multinomial_mul_prod_le S hk
  have hv : (∑ p ∈ S, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)) =
      ∑ p ∈ P, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) := sum_erase P (by simp)
  rw [hv] at h
  exact h

/-- In the paired contribution, allowing collisions gives exactly the Gaussian moment.
The error involves the sum of squares of the individual variances. -/
private lemma abs_paired_sub_centralMoment_le (P : Finset ℕ) (r : ℕ) :
    let v := fun p : ℕ ↦ (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)
    |(∑ α ∈ P.piAntidiag (2 * r) with ∀ p ∈ P, α p = 0 ∨ α p = 2, modelTerm P α) -
        centralMoment id (2 * r) (gaussianReal 0 (∑ p ∈ P, v p).toNNReal)| ≤
      ((2 * r - 1)‼ : ℝ) * r.choose 2 * (∑ p ∈ P, v p ^ 2) * (∑ p ∈ P, v p) ^ (r - 2) := by
  intro v
  have hv (p : ℕ) (_ : p ∈ P) : 0 ≤ v p :=
    mul_nonneg (by positivity) (sub_nonneg.2 (Nat.cast_inv_le_one p))
  have hfac : ((2 * r).factorial : ℝ) / 2 ^ r = ((2 * r - 1)‼ : ℝ) * r.factorial := by
    rw [div_eq_iff (by positivity), Nat.factorial_two_mul_eq_mul_doubleFactorial]
    push_cast
    ring
  unfold modelTerm
  rw [sum_filter_piAntidiag_multinomial_mul_prod_eq_factorial_div_mul_sum_powersetCard,
    hfac, mul_assoc]
  rw [centralMoment_id_two_mul_gaussianReal, Real.coe_toNNReal _ (sum_nonneg hv),
    mul_comm ((∑ p ∈ P, v p) ^ r)]
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hle := factorial_mul_sum_powersetCard_prod_le_sum_pow P hv r
  rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [sub_le_iff_le_add', ← mul_assoc]
  exact sum_pow_le_factorial_mul_sum_powersetCard_prod_add P hv r

public section

/-- **Finite odd prime moment bound.** For pairwise coprime moduli the absolute value of
the moment of order `2r + 1` about the model mean is bounded by the counting error and the
small-support bound. The empirical odd moment itself may have either sign. -/
theorem abs_integral_primeDivisibilitySum_sub_pow_two_mul_add_one_empiricalMeasure_add_one_le
    (hP : (P : Set ℕ).Pairwise Nat.Coprime) (r m : ℕ) :
    let k := 2 * r + 1
    let V := ∑ p ∈ P, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)
    |∫ n, (primeDivisibilitySum P (fun _ ↦ 1) n - ∑ p ∈ P, (p : ℝ)⁻¹) ^ k
        ∂(empiricalMeasure (· + 1) m : Measure ℕ)| ≤
      (3 / 2) ^ k * (#P : ℝ) ^ k / (m + 1 : ℝ) +
        k.factorial * ∑ s ∈ Icc 1 r, ((k - s - 1).choose (s - 1) : ℝ) *
          V ^ s / (2 ^ s * s.factorial) := by
  intro k _
  have h := abs_integral_sub_paired_le hP (k := k) (by omega) m
  have hzero : (∑ α ∈ (P.erase 1).piAntidiag k with ∀ p ∈ P.erase 1, α p = 0 ∨ α p = 2,
      modelTerm (P.erase 1) α) = 0 := by
    apply sum_eq_zero
    intro α hα
    obtain ⟨hmem, hp⟩ := mem_filter.1 hα
    have he : 2 ∣ k := by
      rw [← (mem_piAntidiag.1 hmem).1]
      exact dvd_sum fun p h ↦ by have := hp p h; omega
    omega
  rw [hzero, sub_zero, show (k - 1) / 2 = r by omega] at h
  exact h

/-- **Finite even Gaussian moment bound.** For pairwise coprime moduli, compare the
moment of order `2r` about the model mean to the corresponding Gaussian central moment.
The three errors account for counting, collisions of pairs and smaller supports, respectively.
The Gaussian variance `V` may vanish. -/
theorem abs_integral_primeDivisibilitySum_sub_pow_two_mul_sub_centralMoment_gaussianReal_le
    (hP : (P : Set ℕ).Pairwise Nat.Coprime) (r m : ℕ) :
    let k := 2 * r
    let v := fun p : ℕ ↦ (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)
    let V := ∑ p ∈ P, v p
    |∫ n, (primeDivisibilitySum P (fun _ ↦ 1) n - ∑ p ∈ P, (p : ℝ)⁻¹) ^ k
        ∂(empiricalMeasure (· + 1) m : Measure ℕ) -
      centralMoment id k (gaussianReal 0 V.toNNReal)| ≤
        (3 / 2) ^ k * (#P : ℝ) ^ k / (m + 1 : ℝ) +
        ((k - 1)‼ : ℝ) * r.choose 2 * (∑ p ∈ P, v p ^ 2) * V ^ (r - 2) +
        k.factorial * ∑ s ∈ Icc 1 ((k - 1) / 2), ((k - s - 1).choose (s - 1) : ℝ) *
          V ^ s / (2 ^ s * s.factorial) := by
  intro k v V
  by_cases hk : k = 0
  · have hr : r = 0 := by omega
    dsimp only [k]
    rw [centralMoment_id_two_mul_gaussianReal, hr]
    simp only [mul_zero, pow_zero, integral_const, probReal_univ, one_smul]
    norm_num
    positivity
  have h := abs_paired_sub_centralMoment_le (P.erase 1) r
  dsimp only at h
  have hv : (∑ p ∈ P.erase 1, v p) = V := sum_erase P (by simp [v])
  have hq : (∑ p ∈ P.erase 1, v p ^ 2) = ∑ p ∈ P, v p ^ 2 := sum_erase P (by simp [v])
  rw [hv, hq] at h
  rw [add_right_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add (abs_integral_sub_paired_le hP hk m) h)

end

end

end ArithmeticFunction
