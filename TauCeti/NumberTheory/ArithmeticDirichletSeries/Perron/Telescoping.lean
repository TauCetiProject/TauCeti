/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.NumberTheory.Chebyshev
import TauCeti.Analysis.SpecialFunctions.Pow.EndpointGap

/-!
# Telescoping half-interval Perron formulas

The arithmetic blocks end at integers `k j = ⌊X⌋ / 2 ^ j`, whereas the zero kernels in
half-interval Perron inversion have real lower endpoints `k j / 2`. The normalized difference
of powers across each rounding gap is bounded by the length of the gap, uniformly in the zero.
Thus the full-range formula keeps the two endpoint powers together, even for zeros near zero.
The accumulation of rounding errors costs at most `(J / 2 + 1)` times the total multiplicity,
where `J` is the number of blocks. This keeps the small zeros in the same finite sum as the
other zeros, without introducing a separate `1 / ‖ρ‖` error.

For the character prime number theorem to which these estimates contribute, see Iwaniec and
Kowalski, *Analytic Number Theory*, Theorem 5.27.
-/

public section

open Finset Complex
open scoped ArithmeticFunction.vonMangoldt

namespace TauCeti

private theorem norm_sum_zero_kernels_sub_le (S : Finset ℂ) (m : ℂ → ℕ)
    (hS : ∀ ρ ∈ S, ρ.re ≤ 1) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ‖∑ ρ ∈ S, (m ρ : ℂ) * (((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)‖ ≤
      (b - a) * ∑ ρ ∈ S, (m ρ : ℝ) := by
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ρ hρ ↦ ?_)
  rw [norm_mul, norm_natCast, mul_comm (b - a)]
  gcongr
  exact norm_cpow_sub_div_le ha hab (hS ρ hρ)

private theorem norm_sum_sub_perron_kernel_le (S : Finset ℂ) (m : ℂ → ℕ)
    (hS : ∀ ρ ∈ S, ρ.re ≤ 1) {J : ℕ} {k : ℕ → ℕ}
    (hpos : ∀ j < J, 1 ≤ k (j + 1)) (hnext : ∀ j < J, k (j + 1) = k j / 2) :
    ‖(∑ j ∈ range J, ∑ ρ ∈ S, (m ρ : ℂ) *
        ((((k j : ℝ) : ℂ) ^ ρ - ((k j / 2 : ℝ) : ℂ) ^ ρ) / ρ)) -
      ∑ ρ ∈ S, (m ρ : ℂ) * ((((k 0 : ℝ) : ℂ) ^ ρ - ((k J : ℝ) : ℂ) ^ ρ) / ρ)‖ ≤
        (J : ℝ) / 2 * ∑ ρ ∈ S, (m ρ : ℝ) := by
  let F (a : ℝ) : ℂ := ∑ ρ ∈ S, (m ρ : ℂ) * ((a : ℂ) ^ ρ / ρ)
  have hdiff (b a : ℝ) :
      (∑ ρ ∈ S, (m ρ : ℂ) * (((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)) = F b - F a := by
    simp only [F, ← sum_sub_distrib, sub_div, mul_sub]
  simp only [hdiff]
  have htel : (∑ j ∈ range J, (-F (k (j + 1)) - -F (k j))) = F (k 0) - F (k J) := by
    simpa only [neg_sub_neg] using sum_range_sub (fun j ↦ -F (k j)) J
  rw [← htel, ← sum_sub_distrib]
  have heq (j : ℕ) : F (k j) - F (k j / 2) - (-F (k (j + 1)) - -F (k j)) =
      -(F (k j / 2) - F (k (j + 1))) := by abel
  simp only [heq]
  calc
    _ ≤ ∑ j ∈ range J, ‖-(F (k j / 2) - F (k (j + 1)))‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ range J, (1 / 2 : ℝ) * ∑ ρ ∈ S, (m ρ : ℝ) := by
      refine sum_le_sum fun j hj ↦ ?_
      have hj' := mem_range.mp hj
      have ha : (1 : ℝ) ≤ k (j + 1) := by exact_mod_cast hpos j hj'
      have hn : k j = 2 * k (j + 1) + k j % 2 := by rw [hnext j hj', Nat.div_add_mod]
      have hn' : (k j : ℝ) = 2 * (k (j + 1) : ℝ) + (k j % 2 : ℕ) := by exact_mod_cast hn
      have hm : ((k j % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show k j % 2 ≤ 1 by omega)
      rw [norm_neg, ← hdiff]
      refine (norm_sum_zero_kernels_sub_le S m hS ha (by linarith)).trans ?_
      gcongr
      linarith
    _ = _ := by simp [div_mul_eq_mul_div]; ring

private theorem norm_sum_Ioc_add_sum_dyadic_le (f : ℕ → ℂ) (n J : ℕ) (Z : ℕ → ℂ)
    {A B : ℝ} (hA : 0 ≤ A)
    (hblock : ∀ j ∈ range J,
      ‖(∑ r ∈ Ioc (n / 2 ^ (j + 1)) (n / 2 ^ j), f r) + Z j‖ ≤ A * (n / 2 ^ j : ℕ) + B) :
    ‖(∑ r ∈ Ioc (n / 2 ^ J) n, f r) + ∑ j ∈ range J, Z j‖ ≤ 2 * A * n + J * B := by
  -- The arithmetic intervals tile the range between the initial and terminal cutoffs.
  have htile (L : ℕ) : (∑ j ∈ range L, ∑ r ∈ Ioc (n / 2 ^ (j + 1)) (n / 2 ^ j), f r) =
      ∑ r ∈ Ioc (n / 2 ^ L) n, f r := by
    induction L with
    | zero => simp
    | succ L ih =>
      have h : n / 2 ^ (L + 1) ≤ n / 2 ^ L :=
        Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity)
      rw [sum_range_succ, ih, add_comm, sum_Ioc_consecutive f h (Nat.div_le_self ..)]
  have hgeom : (∑ j ∈ range J, (1 / 2 : ℝ) ^ j) ≤ 2 := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := J) (x := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)
    rwa [← range_eq_Ico, pow_zero, show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num] at h
  have hlength : (∑ j ∈ range J, (n / 2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) * 2 := by
    calc
      _ ≤ ∑ j ∈ range J, (n : ℝ) * (1 / 2 : ℝ) ^ j := by
        refine sum_le_sum fun j _ ↦ ?_
        simpa only [div_pow, one_pow, ← mul_div_assoc, mul_one, Nat.cast_pow, Nat.cast_ofNat] using
          (Nat.cast_div_le (α := ℝ) (m := n) (n := 2 ^ j))
      _ ≤ _ := by rw [← mul_sum]; gcongr
  rw [← htile J, ← sum_add_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum hblock).trans ?_)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hlength hA]

/-- Assemble half-interval Perron estimates from a positive terminal cutoff up to `X`. The block
at `k j` has arithmetic lower endpoint `k (j + 1)` but analytic lower endpoint `k j / 2`.
If each block error is at most `A * k j + B`, their sum is at most `2 * A * X + J * B`. Rounding
costs at most `(J / 2 + 1)` times the total multiplicity. The sum below the terminal cutoff is
not included. -/
theorem norm_sum_Ioc_add_sum_perron_zero_terms_le_of_dyadic (f : ℕ → ℂ) (S : Finset ℂ) (m : ℂ → ℕ)
    (hS : ∀ ρ ∈ S, ρ.re ≤ 1) {X A B : ℝ} (hA : 0 ≤ A) {J : ℕ}
    (hcut : 1 ≤ ⌊X⌋₊ / 2 ^ J)
    (hblock : let k := fun j : ℕ ↦ ⌊X⌋₊ / 2 ^ j
      ∀ j ∈ range J, ‖(∑ r ∈ Ioc (k (j + 1)) (k j), f r) +
        ∑ ρ ∈ S, (m ρ : ℂ) * (((k j : ℂ) ^ ρ - ((k j / 2 : ℝ) : ℂ) ^ ρ) / ρ)‖ ≤
          A * k j + B) :
    ‖(∑ r ∈ Ioc (⌊X⌋₊ / 2 ^ J) ⌊X⌋₊, f r) +
      ∑ ρ ∈ S, (m ρ : ℂ) * (((X : ℂ) ^ ρ - ((⌊X⌋₊ / 2 ^ J : ℕ) : ℂ) ^ ρ) / ρ)‖ ≤
      2 * A * X + J * B + (J / 2 + 1 : ℝ) * ∑ ρ ∈ S, (m ρ : ℝ) := by
  let n := ⌊X⌋₊
  let k (j : ℕ) := n / 2 ^ j
  let Z (b a : ℝ) : ℂ := ∑ ρ ∈ S, (m ρ : ℂ) * (((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)
  let E := ∑ j ∈ range J, Z (k j) (k j / 2)
  have hk0 : k 0 = n := by simp [k]
  have hn : 1 ≤ n := hcut.trans (Nat.div_le_self ..)
  have hX : 1 ≤ X := by simpa using (Nat.le_floor_iff' one_ne_zero).mp hn
  have hfloor := Nat.floor_le (zero_le_one.trans hX)
  have hsum : ‖(∑ r ∈ Ioc (k J) n, f r) + E‖ ≤ 2 * A * X + J * B := by
    refine (norm_sum_Ioc_add_sum_dyadic_le f n J (fun j ↦ Z (k j) (k j / 2)) hA hblock).trans ?_
    gcongr
  have hE : ‖E - Z n (k J)‖ ≤ (J : ℝ) / 2 * ∑ ρ ∈ S, (m ρ : ℝ) := by
    have hpos (j : ℕ) (hj : j < J) : 1 ≤ k (j + 1) :=
      hcut.trans (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity))
    have hnext (j : ℕ) (_ : j < J) : k (j + 1) = k j / 2 := by
      simp only [k, pow_succ, Nat.div_div_eq_div_mul]
    simpa only [E, Z, hk0] using norm_sum_sub_perron_kernel_le S m hS hpos hnext
  have hround : ‖Z X n‖ ≤ ∑ ρ ∈ S, (m ρ : ℝ) := by
    refine (norm_sum_zero_kernels_sub_le S m hS (by exact_mod_cast hn) hfloor).trans ?_
    have := Nat.lt_floor_add_one X
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show X - (n : ℝ) ≤ 1 by linarith) (by positivity :
        0 ≤ ∑ ρ ∈ S, (m ρ : ℝ))
  have hadd : Z X (k J) = Z X n + Z n (k J) := by
    simp only [Z, ← sum_add_distrib, ← mul_add, ← add_div, sub_add_sub_cancel]
  -- Use the local names for the zero terms to split off both rounding corrections.
  change ‖(∑ r ∈ Ioc (k J) n, f r) + Z X (k J)‖ ≤ _
  have heq : (∑ r ∈ Ioc (k J) n, f r) + Z X (k J) =
      ((∑ r ∈ Ioc (k J) n, f r) + E) + (-(E - Z n (k J)) + Z X n) := by
    rw [hadd]; abel
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  have he := (norm_add_le (-(E - Z n (k J))) (Z X n)).trans (by
    simpa only [norm_neg] using add_le_add hE hround)
  linarith [add_le_add hsum he]

/-- If half-interval Perron estimates are available at integer cutoffs `k ≥ K`, assemble a
formula for the whole sum up to `X`. The terminal cutoff `⌊X⌋₊ / 2 ^ J` is the first one below
`K`. For coefficients bounded by the von Mangoldt function, adding the omitted initial sum costs
at most `(log 4 + 4) * (K - 1)`. No bound for the individual reciprocal zeros is needed. -/
theorem exists_norm_sum_Ioc_add_sum_perron_zero_terms_le (f : ℕ → ℂ) (S : Finset ℂ) (m : ℂ → ℕ)
    (hS : ∀ ρ ∈ S, ρ.re ≤ 1) {X A B : ℝ} (hX : 1 ≤ X) (hA : 0 ≤ A) {K : ℕ} (hK : 2 ≤ K)
    (hf : ∀ n, 0 < n → n < K → ‖f n‖ ≤ Λ n)
    (hblock : ∀ k : ℕ, K ≤ k → k ≤ ⌊X⌋₊ →
      ‖(∑ r ∈ Ioc (k / 2) k, f r) +
        ∑ ρ ∈ S, (m ρ : ℂ) * ((((k : ℝ) : ℂ) ^ ρ - ((k / 2 : ℝ) : ℂ) ^ ρ) / ρ)‖ ≤
          A * k + B) :
    ∃ J : ℕ, 1 ≤ ⌊X⌋₊ / 2 ^ J ∧ ⌊X⌋₊ / 2 ^ J < K ∧
      (∀ j < J, K ≤ ⌊X⌋₊ / 2 ^ j) ∧ J ≤ Nat.log 2 ⌊X⌋₊ ∧
      ‖(∑ r ∈ Ioc 0 ⌊X⌋₊, f r) +
        ∑ ρ ∈ S, (m ρ : ℂ) * (((X : ℂ) ^ ρ - ((⌊X⌋₊ / 2 ^ J : ℕ) : ℂ) ^ ρ) / ρ)‖ ≤
        2 * A * X + J * B + (J / 2 + 1 : ℝ) * (∑ ρ ∈ S, (m ρ : ℝ)) +
          (Real.log 4 + 4) * (K - 1) := by
  let n := ⌊X⌋₊
  have hn : 1 ≤ n := (Nat.le_floor_iff (zero_le_one.trans hX)).mpr (by simpa using hX)
  have hn₀ := Nat.one_le_iff_ne_zero.mp hn
  have hterminal : n / 2 ^ Nat.log 2 n < 2 := by
    have hz : Nat.log 2 (n / 2 ^ Nat.log 2 n) = 0 := by rw [Nat.log_div_base_pow, Nat.sub_self]
    exact (Nat.log_eq_zero_iff.mp hz).resolve_right (by decide)
  have hex : ∃ j, n / 2 ^ j < K := ⟨Nat.log 2 n, hterminal.trans_le hK⟩
  let J := Nat.find hex
  have hJ := Nat.find_min' hex (hterminal.trans_le hK)
  have hJK := Nat.find_spec hex
  have hpre (j : ℕ) (hj : j < J) : K ≤ n / 2 ^ j := Nat.le_of_not_gt (Nat.find_min hex hj)
  have hcut : 1 ≤ n / 2 ^ J := by
    rw [Nat.le_div_iff_mul_le (by positivity), one_mul]
    exact (Nat.le_log_iff_pow_le (by decide) hn₀).mp hJ
  refine ⟨J, hcut, hJK, hpre, hJ, ?_⟩
  have hb := norm_sum_Ioc_add_sum_perron_zero_terms_le_of_dyadic (B := B) f S m hS hA hcut (by
    dsimp only
    intro j hj
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact hblock _ (hpre _ (mem_range.mp hj)) (Nat.div_le_self ..))
  have htail : ‖∑ r ∈ Ioc 0 (n / 2 ^ J), f r‖ ≤ (Real.log 4 + 4) * (K - 1) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun i ↦ Λ i) fun i hi ↦ ?_).trans ?_)
    · obtain ⟨hi₀, hiJ⟩ := mem_Ioc.mp hi
      exact hf i hi₀ (hiJ.trans_lt hJK)
    · have hψ := Chebyshev.psi_le_const_mul_self (x := (n / 2 ^ J : ℕ)) (by positivity)
      rw [Chebyshev.psi, Nat.floor_natCast] at hψ
      refine hψ.trans ?_
      have h : (n / 2 ^ J : ℕ) + 1 ≤ K := hJK
      have h' : ((n / 2 ^ J : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- Reattach the initial sum without separating the two powers in the zero kernel.
  rw [← sum_Ioc_consecutive f (Nat.zero_le _) (Nat.div_le_self n (2 ^ J)), add_assoc]
  exact (norm_add_le _ _).trans ((add_le_add htail hb).trans_eq (by ring))

end TauCeti
