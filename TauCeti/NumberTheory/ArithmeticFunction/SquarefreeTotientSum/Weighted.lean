/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.Moebius.Basic

/-!
# Removing the prime factors of a modulus from a weighted diagonal sum

For a nonnegative decreasing weight `w` on the positive integers up to `Q`, removing the
integers not coprime to a nonzero modulus `k` from `∑ μ(q)² w(q) / φ(q)` loses at most a factor
`k / φ(k)`. In particular this applies to Montgomery–Vaughan's weight
`w(q) = 1 / (N + (3 / 2) q Q)` in the weighted large sieve.

The comparison groups a squarefree integer `q` by `d = gcd(q, k)` and `m = q / d`.
Then `d ∣ k`, `m` is coprime to `k`, and the reciprocal-totient coefficient factors.
Decreasing the argument of the weight from `d m` to `m` leaves a product of the coprime
diagonal sum and `∑_{d ∣ k} μ(d)² / φ(d) = k / φ(k)`.

`weightedSieveDiagonal k Q N` is the diagonal sum with denominators at most `Q`, coprime to
`k`, and interval length `N`. The main comparison `weightedSieveDiagonal_one_le_mul` bounds
the unrestricted sum in terms of this coprime sum. The reciprocal comparison
`inv_weightedSieveDiagonal_le` is the form used to bound the mass of a sifted sequence.

## References

* H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika 20 (1973), Theorem 2.
* H. L. Montgomery, *The analytic principle of the large sieve*, Bull. Amer. Math. Soc.
  84 (1978), §8.
-/

public section

open Finset
open scoped ArithmeticFunction.Moebius Nat

namespace TauCeti

private theorem sum_squarefree_div_totient_mul_le {k Q : ℕ} (hk : k ≠ 0)
    {w : ℕ → ℝ} (hw : AntitoneOn w (Set.Icc 1 Q))
    (hw₀ : ∀ n ∈ Icc 1 Q, 0 ≤ w n) :
    ∑ n ∈ Icc 1 Q with Squarefree n, (μ n : ℝ) ^ 2 / φ n * w n ≤
      ∑ p ∈ k.divisors ×ˢ ((Icc 1 Q).filter (·.Coprime k)),
        (μ p.1 : ℝ) ^ 2 / φ p.1 * ((μ p.2 : ℝ) ^ 2 / φ p.2) * w p.2 := by
  classical
  let e (n : ℕ) := (n.gcd k, n / n.gcd k)
  have hmul (n : ℕ) : (e n).1 * (e n).2 = n :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hmem {n : ℕ} (hn : n ∈ (Icc 1 Q).filter Squarefree) :
      e n ∈ k.divisors ×ˢ ((Icc 1 Q).filter (·.Coprime k)) := by
    obtain ⟨hnI, hsq⟩ := mem_filter.mp hn
    have hn₀ : 0 < n := (mem_Icc.mp hnI).1
    have hg₀ := Nat.gcd_pos_of_pos_left k hn₀
    have hm₀ := Nat.div_pos (Nat.le_of_dvd hn₀ (Nat.gcd_dvd_left n k)) hg₀
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n k, hk⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hm₀, (Nat.div_le_self _ _).trans (mem_Icc.mp hnI).2⟩,
        Nat.coprime_div_gcd_of_squarefree hsq⟩⟩
  refine sum_le_sum_of_injOn e (fun a _ b _ hab ↦ ?_)
    (by simpa only [image_subset_iff] using fun n hn ↦ hmem hn) (fun n hn ↦ ?_)
    (fun p hp _ ↦ mul_nonneg (by positivity)
      (hw₀ p.2 (mem_filter.mp (mem_product.mp hp).2).1))
  · simpa only [hmul] using congrArg (fun p : ℕ × ℕ ↦ p.1 * p.2) hab
  · have hm := mem_filter.mp (mem_product.mp (hmem hn)).2
    have hcop := hm.2.of_dvd_right (Nat.gcd_dvd_right n k)
    have hfactor := hcop.symm.moebius_sq_div_totient_mul (K := ℝ)
    rw [hmul] at hfactor
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left
      (hw (mem_Icc.mp hm.1) (mem_Icc.mp (mem_filter.mp hn).1) (Nat.div_le_self _ _))
      (by positivity)

/-- Restricting a squarefree reciprocal-totient sum with a nonnegative decreasing weight to
integers coprime to `k ≠ 0` loses at most the factor `k / φ(k)`. Only the values of the weight
on `1, …, Q` need to be nonnegative and decreasing. -/
theorem sum_moebius_sq_div_totient_mul_le_coprime {k Q : ℕ} (hk : k ≠ 0)
    {w : ℕ → ℝ} (hw : AntitoneOn w (Set.Icc 1 Q))
    (hw₀ : ∀ n ∈ Icc 1 Q, 0 ≤ w n) :
    ∑ n ∈ Icc 1 Q, (μ n : ℝ) ^ 2 / φ n * w n ≤
      (k : ℝ) / φ k * ∑ n ∈ Icc 1 Q with n.Coprime k, (μ n : ℝ) ^ 2 / φ n * w n := by
  classical
  have hfilter : ∑ n ∈ Icc 1 Q with Squarefree n, (μ n : ℝ) ^ 2 / φ n * w n =
      ∑ n ∈ Icc 1 Q, (μ n : ℝ) ^ 2 / φ n * w n := by
    apply sum_subset (filter_subset _ _)
    intro n hn hnsq
    have hsq : ¬Squarefree n := by simpa [hn] using hnsq
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  rw [← hfilter]
  refine (sum_squarefree_div_totient_mul_le hk hw hw₀).trans_eq ?_
  rw [sum_product, Nat.div_totient_eq_sum_divisors_moebius_sq_div_totient,
    sum_mul]
  exact sum_congr rfl fun d _ ↦ by rw [mul_sum]; congr 1; funext n; ring

/-- Montgomery–Vaughan's weighted diagonal sum over squarefree denominators coprime to `k`:
`∑_{1 ≤ q ≤ Q, (q, k) = 1} μ(q)² / (φ(q) (N + (3 / 2) q Q))`.
The factor involving the interval length is written as an inverse. -/
noncomputable def weightedSieveDiagonal (k Q N : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q with q.Coprime k,
    (μ q : ℝ) ^ 2 / φ q * ((N : ℝ) + 3 / 2 * q * Q)⁻¹

theorem weightedSieveDiagonal_def (k Q N : ℕ) :
    weightedSieveDiagonal k Q N = ∑ q ∈ Icc 1 Q with q.Coprime k,
      (μ q : ℝ) ^ 2 / φ q * ((N : ℝ) + 3 / 2 * q * Q)⁻¹ := (rfl)

@[simp]
theorem weightedSieveDiagonal_zero_cutoff (k N : ℕ) : weightedSieveDiagonal k 0 N = 0 := by
  simp [weightedSieveDiagonal_def]

/-- At modulus one the coprimality restriction disappears. -/
@[simp]
theorem weightedSieveDiagonal_one (Q N : ℕ) :
    weightedSieveDiagonal 1 Q N =
      ∑ q ∈ Icc 1 Q, (μ q : ℝ) ^ 2 / φ q * ((N : ℝ) + 3 / 2 * q * Q)⁻¹ := by
  simp [weightedSieveDiagonal_def]

theorem weightedSieveDiagonal_nonneg (k Q N : ℕ) : 0 ≤ weightedSieveDiagonal k Q N := by
  exact sum_nonneg fun q _ ↦ by positivity

/-- The denominator-one term gives a lower bound independent of the modulus. -/
theorem inv_le_weightedSieveDiagonal (k N : ℕ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ((N : ℝ) + 3 / 2 * Q)⁻¹ ≤ weightedSieveDiagonal k Q N := by
  have h := single_le_sum (f := fun q : ℕ ↦
    (μ q : ℝ) ^ 2 / φ q * ((N : ℝ) + 3 / 2 * q * Q)⁻¹)
    (s := (Icc 1 Q).filter (·.Coprime k)) (fun q _ ↦ by positivity)
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hQ⟩, Nat.coprime_one_left k⟩)
  simpa only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_pow, Nat.totient_one,
    Nat.cast_one, div_one, mul_one, one_mul, weightedSieveDiagonal_def] using h

/-- The weighted diagonal is positive as soon as the cutoff includes one, even for an
interval length of zero. -/
theorem weightedSieveDiagonal_pos (k N : ℕ) {Q : ℕ} (hQ : 1 ≤ Q) :
    0 < weightedSieveDiagonal k Q N := by
  have : (0 : ℝ) < Q := by exact_mod_cast hQ
  exact lt_of_lt_of_le (by positivity) (inv_le_weightedSieveDiagonal k N hQ)

/-- Increasing the interval length decreases the diagonal sum. -/
theorem antitone_weightedSieveDiagonal (k Q : ℕ) : Antitone (weightedSieveDiagonal k Q) := by
  intro N M hNM
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  have : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ)
  apply sum_le_sum
  intro q hq
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).1
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity) (by gcongr))
    (by positivity)

/-- Removing the denominators that share a prime factor with `k ≠ 0` costs at most
`k / φ(k)` in Montgomery–Vaughan's weighted diagonal sum. -/
theorem weightedSieveDiagonal_one_le_mul {k : ℕ} (hk : k ≠ 0) (Q N : ℕ) :
    weightedSieveDiagonal 1 Q N ≤ (k : ℝ) / φ k * weightedSieveDiagonal k Q N := by
  rw [weightedSieveDiagonal_one, weightedSieveDiagonal_def]
  apply sum_moebius_sq_div_totient_mul_le_coprime hk
  · intro a ha b _ hab
    have ha₀ : (0 : ℝ) < a := by exact_mod_cast ha.1
    have hQ₀ : (0 : ℝ) < Q := by exact_mod_cast ha.1.trans ha.2
    exact inv_anti₀ (by positivity) (by gcongr)
  · intro q _
    positivity

/-- The reciprocal coprime diagonal is at most `k / φ(k)` times the unrestricted reciprocal
diagonal. This turns the diagonal comparison into a sieve upper bound. -/
theorem inv_weightedSieveDiagonal_le {k : ℕ} (hk : k ≠ 0) (Q N : ℕ) :
    (weightedSieveDiagonal k Q N)⁻¹ ≤
      (k : ℝ) / φ k * (weightedSieveDiagonal 1 Q N)⁻¹ := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  have hQ : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQ
  have h₁ := weightedSieveDiagonal_pos 1 N hQ
  have hk₁ := weightedSieveDiagonal_pos k N hQ
  have h := weightedSieveDiagonal_one_le_mul hk Q N
  apply (mul_le_mul_iff_left₀ hk₁).mp
  apply (mul_le_mul_iff_right₀ h₁).mp
  convert h using 1 <;> field_simp

end TauCeti
