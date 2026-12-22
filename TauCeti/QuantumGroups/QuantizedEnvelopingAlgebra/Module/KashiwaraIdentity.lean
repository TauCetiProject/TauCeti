/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
public import TauCeti.QuantumGroups.QuantumInteger.Binomial
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Antipode
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString
import TauCeti.QuantumGroups.QuantumInteger.StringIdentity

/-!
# Kashiwara's identity on a weight space of negative weight at `i`

Let `M` be a module over `U = QuantizedEnvelopingAlgebra D q`, fix an index `i` for which
`qᵢ = q^(dᵢ)` is generic, and let `u` be a vector of a type-1 weight space `M_λ` on which `Eᵢ` and
`Fᵢ` act nilpotently. If `n₀ = -⟨λ, hᵢ⟩` is not negative, then

`u = ∑ (k ≥ n₀), (-1)^(k - n₀) [k - 1 choose k - n₀]ᵢ Fᵢ^(k) Eᵢ^(k) u`.

So `u` is recovered from the vectors `Eᵢ^(k) u` with `k ≥ n₀`. For `n₀ = 0` only the term `k = 0`
has a nonzero coefficient, and the formula says nothing. The formula is the same for
Kashiwara's generators `eᵢ = Kᵢ⁻¹Eᵢ` and `fᵢ = FᵢKᵢ`, because `fᵢ^(k) eᵢ^(k) = Fᵢ^(k) Eᵢ^(k)`.

By the string decomposition `u = ∑ Fᵢ^(n) uₙ` it is enough to compare the coefficients of
`Fᵢ^(n) uₙ`, and this is the identity
`TauCeti.sum_neg_one_pow_mul_quantumBinomial_mul_mul_eq_one` of Gaussian binomials.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_normalizedF_mul_normalizedE`:
  `fᵢ^(k) eᵢ^(k) = Fᵢ^(k) Eᵢ^(k)`.
* `TauCeti.QuantizedEnvelopingAlgebra.eq_sum_quantumDividedPower_f_smul_e_smul`: the identity for
  `Fᵢ` and `Eᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.eq_sum_quantumDividedPower_normalizedF_smul_normalizedE_smul`:
  the identity for `fᵢ` and `eᵢ`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455--485,
  Section 4.1.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

open Finset

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

/-- `fᵢ^(k) eᵢ^(k) = Fᵢ^(k) Eᵢ^(k)` for Kashiwara's generators `eᵢ = Kᵢ⁻¹Eᵢ`, `fᵢ = FᵢKᵢ`. -/
theorem quantumDividedPower_normalizedF_mul_normalizedE (i : ι) (k : ℕ) :
    quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) k *
        quantumDividedPower (q ^ D.symmetrizer i) (normalizedE D q i) k =
      quantumDividedPower (q ^ D.symmetrizer i) (f D q i) k *
        quantumDividedPower (q ^ D.symmetrizer i) (e D q i) k := by
  rcases eq_or_ne (q ^ D.symmetrizer i) 0 with hq | hq
  · -- Here every quantum integer is zero, and so is every divided power with `k ≠ 0`.
    cases k with
    | zero => simp
    | succ k => simp [quantumDividedPower_def, hq, quantumFactorial_succ, quantumInteger_def]
  have hK : simpleK D q i ^ k * simpleKInv D q i ^ k = 1 := by
    rw [← (commute_simpleK_simpleKInv (D := D) (q := q) i i).mul_pow, simpleK_mul_simpleKInv,
      one_pow]
  rw [quantumDividedPower_normalizedF, quantumDividedPower_normalizedE, smul_mul_smul_comm,
    ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_smul, mul_assoc, ← mul_assoc (_ ^ k), hK, one_mul]

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] (i : ι) {lam : X}

private theorem quantumFactorial_add_eq_mul_prod (p : K) (b k : ℕ) :
    quantumFactorial p (b + k) =
      quantumFactorial p b * ∏ j ∈ range k, quantumInteger p (b + j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, quantumFactorial_succ, ih, prod_range_succ, mul_assoc, Nat.cast_add]

private theorem quantumFactorial_add_eq_mul_prod_sub (p : K) (r k : ℕ) :
    quantumFactorial p (r + k) =
      quantumFactorial p r * ∏ j ∈ range k, quantumInteger p ((r + k : ℤ) - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, quantumFactorial_succ, ih, prod_range_succ', mul_assoc]
    push_cast
    simp only [add_sub_add_right_eq_sub, ← add_assoc, sub_zero]

/-- On `w` with `Eᵢw = 0` and `⟨wt w, hᵢ⟩ = 2(b + k) - n₀`, where `b + k = n₀ + m`,
`Fᵢ^(k) Eᵢ^(k) Fᵢ^(b + k) w = [m + k choose k]ᵢ [b + k choose k]ᵢ Fᵢ^(b + k) w`. -/
private theorem f_smul_e_smul_f_smul (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    {w : M} (hw : w ∈ weightSpace D q M lam) (he : e D q i • w = 0) {b k m : ℕ}
    (hp : D.pairing lam (D.coroot i) = b + k + m) :
    quantumDividedPower (q ^ D.symmetrizer i) (f D q i) k •
        quantumDividedPower (q ^ D.symmetrizer i) (e D q i) k •
          quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (b + k) • w =
      (quantumBinomial (q ^ D.symmetrizer i) (m + k) k *
        quantumBinomial (q ^ D.symmetrizer i) (b + k) k) •
          quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (b + k) • w := by
  have hF := quantumFactorial_ne_zero hgen
  have h := e_pow_smul_f_pow_add_smul i hw he k b
  have hprod : ∏ j ∈ range k, quantumInteger (q ^ D.symmetrizer i) (b + j + 1) *
      quantumInteger (q ^ D.symmetrizer i) (D.pairing lam (D.coroot i) - (b + j)) =
        (quantumFactorial (q ^ D.symmetrizer i) (b + k) /
          quantumFactorial (q ^ D.symmetrizer i) b) *
        (quantumFactorial (q ^ D.symmetrizer i) (m + k) /
          quantumFactorial (q ^ D.symmetrizer i) m) := by
    rw [quantumFactorial_add_eq_mul_prod, quantumFactorial_add_eq_mul_prod_sub _ m,
      mul_div_cancel_left₀ _ (hF b), mul_div_cancel_left₀ _ (hF m), ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [hp, show (b + k + m : ℤ) - (b + j) = m + k - j by ring]
  rw [hprod] at h
  simp only [quantumDividedPower_def, smul_assoc]
  rw [smul_comm (e D q i ^ k), h, smul_comm (f D q i ^ k), smul_comm (f D q i ^ k),
    smul_comm (f D q i ^ k), ← mul_smul (f D q i ^ k), ← pow_add, add_comm k b]
  simp only [smul_smul]
  congr 1
  rw [quantumBinomial_eq_div (hF _) (Nat.le_add_left k m),
    quantumBinomial_eq_div (hF _) (Nat.le_add_left k b), Nat.add_sub_cancel, Nat.add_sub_cancel]
  have := hF b
  have := hF k
  have := hF m
  have := hF (b + k)
  field_simp

/-- The identity on one term `Fᵢ^(n) w` of a string decomposition. -/
private theorem sum_smul_f_smul_eq_self (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    {w : M} {n n₀ N : ℕ} (hn₀ : 0 < n₀) (hw : w ∈ weightSpace D q M lam) (he : e D q i • w = 0)
    (hp : D.pairing lam (D.coroot i) = 2 * n - n₀) (hn : n₀ ≤ n) (hN : n < N) :
    ∑ k ∈ Ico n₀ N, ((-1) ^ (k - n₀) * quantumBinomial (q ^ D.symmetrizer i) (k - 1) (k - n₀)) •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) k •
          quantumDividedPower (q ^ D.symmetrizer i) (e D q i) k •
            quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • w =
      quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • w := by
  obtain ⟨c, rfl⟩ : ∃ c, n₀ = c + 1 := ⟨n₀ - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = c + 1 + m := ⟨n - (c + 1), by omega⟩
  rw [← sum_subset (Ico_subset_Ico_right (Nat.succ_le_of_lt hN)) fun k hk hk' => ?_,
    sum_Ico_eq_sum_range]
  · trans (∑ j ∈ range (m + 1), (-1) ^ j * quantumBinomial (q ^ D.symmetrizer i) (c + j) j *
        quantumBinomial (q ^ D.symmetrizer i) (m + c + 1 + j) (c + 1 + j) *
          quantumBinomial (q ^ D.symmetrizer i) (c + 1 + m) (c + 1 + j)) •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (c + 1 + m) • w
    · rw [sum_smul, show (c + 1 + m).succ - (c + 1) = m + 1 by omega]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨b, rfl⟩ : ∃ b, m = b + j :=
        ⟨m - j, by have := mem_range.mp hj; omega⟩
      have h := f_smul_e_smul_f_smul i hgen hw he (b := b) (k := c + 1 + j) (m := b + j)
        (by rw [hp]; push_cast; ring)
      rw [show c + 1 + (b + j) = b + (c + 1 + j) by omega, h, smul_smul,
        show c + 1 + j - (c + 1) = j by omega, show c + 1 + j - 1 = c + j by omega,
        show b + j + c + 1 + j = b + j + (c + 1 + j) by omega, ← mul_assoc]
    · rw [sum_neg_one_pow_mul_quantumBinomial_mul_mul_eq_one hgen.ne_zero, one_smul]
  · have hlt : c + 1 + m < k := by simp only [mem_Ico, not_and, not_lt] at hk hk'; omega
    rw [quantumDividedPower_def _ (e D q i), quantumDividedPower_def _ (f D q i) (c + 1 + m),
      smul_assoc, smul_assoc, smul_comm (e D q i ^ k), e_pow_smul_f_pow_smul_eq_zero i he hlt]
    simp only [smul_zero]

/-- **Kashiwara's identity** for `Eᵢ` and `Fᵢ`: let `qᵢ` be generic and let `u ∈ M_λ` with
`n₀ = -⟨λ, hᵢ⟩ ≥ 0`. If `Eᵢ^N u = 0` and `Fᵢ` acts nilpotently on `u`, then
`u = ∑ (n₀ ≤ k < N), (-1)^(k - n₀) [k - 1 choose k - n₀]ᵢ Fᵢ^(k) Eᵢ^(k) u`. -/
theorem eq_sum_quantumDividedPower_f_smul_e_smul
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {u : M} {n₀ N : ℕ}
    (hu : u ∈ weightSpace D q M lam) (hp : D.pairing lam (D.coroot i) = -n₀)
    (hE : e D q i ^ N • u = 0) (hF : ∃ N : ℕ, f D q i ^ N • u = 0) :
    u = ∑ k ∈ Ico n₀ N,
      ((-1) ^ (k - n₀) * quantumBinomial (q ^ D.symmetrizer i) (k - 1) (k - n₀)) •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) k •
          quantumDividedPower (q ^ D.symmetrizer i) (e D q i) k • u := by
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀
  · -- Only the term `k = 0`, which is `u`, has a nonzero coefficient.
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa using hE
    · rw [sum_eq_single_of_mem 0 (mem_Ico.mpr ⟨le_rfl, hN⟩) fun k _ hk => ?_]
      · simp
      · simp [quantumBinomial_eq_zero_of_lt _ (show k - 1 < k by omega)]
  obtain ⟨us, hus⟩ := exists_isStringDecomposition_f i hgen hu ⟨N, hE⟩ hF
  obtain ⟨B, hNB, hB⟩ : ∃ B, N ≤ B ∧ ∀ n ∈ us.support, n < B :=
    ⟨max N (us.support.sup id + 1), le_max_left _ _, fun n hn =>
      lt_max_of_lt_right (Nat.lt_succ_of_le (le_sup (f := id) hn))⟩
  rw [sum_subset (Ico_subset_Ico_right hNB) fun k hk hk' => ?_]
  · calc u = us.sum fun n w => quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • w :=
          hus.eq_sum
      _ = us.sum fun n w => ∑ k ∈ Ico n₀ B,
          ((-1) ^ (k - n₀) * quantumBinomial (q ^ D.symmetrizer i) (k - 1) (k - n₀)) •
            quantumDividedPower (q ^ D.symmetrizer i) (f D q i) k •
              quantumDividedPower (q ^ D.symmetrizer i) (e D q i) k •
                quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • w := by
        refine Finsupp.sum_congr fun n hn => ?_
        have hpair := D.pairing_add_nsmul_root_coroot_self lam i n
        have hle := hus.le_pairing (Finsupp.mem_support_iff.mp hn)
        exact (sum_smul_f_smul_eq_self i hgen hn₀ (hus.mem_weightSpace n) (hus.e_smul_eq_zero n)
          (by rw [hpair, hp]; ring) (by omega) (hB n hn)).symm
      _ = _ := by
        simp only [Finsupp.sum]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [← smul_sum, ← smul_sum, ← smul_sum]
        congr 3
        exact hus.eq_sum.symm
  · have hNk : N ≤ k := by simp only [mem_Ico, not_and, not_lt] at hk hk'; omega
    rw [quantumDividedPower_def _ (e D q i), smul_assoc, pow_smul_eq_zero_of_le hNk hE]
    simp only [smul_zero]

/-- **Kashiwara's identity** for `eᵢ = Kᵢ⁻¹Eᵢ` and `fᵢ = FᵢKᵢ`: let `qᵢ` be generic and let
`u ∈ M_λ` with `n₀ = -⟨λ, hᵢ⟩ ≥ 0`. If `Eᵢ^N u = 0` and `Fᵢ` acts nilpotently on `u`, then
`u = ∑ (n₀ ≤ k < N), (-1)^(k - n₀) [k - 1 choose k - n₀]ᵢ fᵢ^(k) eᵢ^(k) u`. -/
theorem eq_sum_quantumDividedPower_normalizedF_smul_normalizedE_smul
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {u : M} {n₀ N : ℕ}
    (hu : u ∈ weightSpace D q M lam) (hp : D.pairing lam (D.coroot i) = -n₀)
    (hE : e D q i ^ N • u = 0) (hF : ∃ N : ℕ, f D q i ^ N • u = 0) :
    u = ∑ k ∈ Ico n₀ N,
      ((-1) ^ (k - n₀) * quantumBinomial (q ^ D.symmetrizer i) (k - 1) (k - n₀)) •
        quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) k •
          quantumDividedPower (q ^ D.symmetrizer i) (normalizedE D q i) k • u := by
  simp only [← mul_smul (quantumDividedPower _ (normalizedF D q i) _),
    quantumDividedPower_normalizedF_mul_normalizedE]
  simpa only [mul_smul (quantumDividedPower _ (f D q i) _)] using
    eq_sum_quantumDividedPower_f_smul_e_smul i hgen hu hp hE hF

end TauCeti.QuantizedEnvelopingAlgebra
