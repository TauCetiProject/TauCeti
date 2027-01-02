/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Real and imaginary parts of sums of roots of unity

For a positive natural number `n` and an integer `d`, the numbers `exp (2πi k d / n)`,
`0 ≤ k < n`, run through the `d`-th powers of the `n`-th roots of unity. Their sum is `n` when
`n ∣ d` and `0` otherwise. This file records the real and imaginary parts of this identity,
the discrete orthogonality relations

`∑_{k < n} cos (2π k d / n) = n · [n ∣ d]` and `∑_{k < n} sin (2π k d / n) = 0`,

which diagonalize real circulant matrices such as the adjacency matrix of a cycle graph. It
also records the extreme real parts of the `n`-th roots of unity: `cos (2π / n)` is the largest
one for a root other than `1` and is less than `1` for `n ≥ 2`, and for odd `n` every
`cos (2π k / n)` is at least `-cos (π / n)`, the value at `k = (n ± 1) / 2`. For `n = 7` the number
`cos (π / n)` is a root of an explicit cubic.

## Main results

* `Real.sum_range_cos_two_pi_mul_mul_div`: `∑_{k < n} cos (2π k d / n)` is `n` if `n ∣ d` and
  `0` otherwise.
* `Real.sum_range_sin_two_pi_mul_mul_div`: `∑_{k < n} sin (2π k d / n) = 0`.
* `Real.cos_two_pi_div_lt_one`: `cos (2π / n) < 1` for `n ≥ 2`.
* `Real.cos_two_pi_mul_div_le_cos_two_pi_div`: `cos (2π k / n) ≤ cos (2π / n)` unless `n ∣ k`.
* `Real.neg_cos_pi_div_le_cos_two_pi_mul_div`: for odd `n`, `-cos (π / n) ≤ cos (2π k / n)`.
* `Real.cubic_root_cos_pi_div_seven`: `cos (π / 7)` is a root of `8 x ^ 3 - 4 x ^ 2 - 4 x + 1`.
* `Real.sum_range_ite_mul_cos_mul_pi_div`: the weighted cosine sum over a half period,
  `∑_{k=0}^{n} c_k cos (r k π / n) = 2n · [2n ∣ r]` with `c_0 = c_n = 1` and `c_k = 2` otherwise.
-/

public section

open Finset

namespace Real

/-- If `n` does not divide `d`, then `2π d / n` is not an integer multiple of `2π`. -/
private theorem two_pi_mul_div_ne_int_mul_two_pi {n : ℕ} (hn : 0 < n) {d : ℤ}
    (hd : ¬(n : ℤ) ∣ d) (q : ℤ) : 2 * π * d / n ≠ q * (2 * π) := by
  intro h
  refine hd ⟨q, ?_⟩
  have h' : (d : ℝ) = n * q := by
    field_simp at h
    linarith
  exact_mod_cast h'

/-- The half-angle `n * (2π d / n) / 2` in `Real.sum_cos` and `Real.sum_sin` is `d π`. -/
private theorem nat_mul_two_pi_mul_div_div_two {n : ℕ} (hn : 0 < n) (d : ℝ) :
    n * (2 * π * d / n) / 2 = d * π := by
  field_simp

/-- **Discrete orthogonality of cosines.** For a natural number `n` and an integer `d`,
`∑_{k < n} cos (2π k d / n)` is `n` when `n ∣ d` and `0` otherwise. -/
theorem sum_range_cos_two_pi_mul_mul_div (n : ℕ) (d : ℤ) :
    ∑ k ∈ range n, cos (2 * π * k * d / n) = if (n : ℤ) ∣ d then (n : ℝ) else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd
    have (k : ℕ) : cos (2 * π * k * ((n : ℝ) * q) / n) = 1 := by
      rw [show 2 * π * k * ((n : ℝ) * q) / n = ((k * q : ℤ) : ℝ) * (2 * π) by
        push_cast
        field_simp]
      exact cos_int_mul_two_pi _
    simp [this]
  · have h := sum_cos n (two_pi_mul_div_ne_int_mul_two_pi hn hd) 0
    rw [nat_mul_two_pi_mul_div_div_two hn, sin_int_mul_pi, zero_mul, zero_div] at h
    rw [← h]
    exact sum_congr rfl fun k _ ↦ by ring_nf

/-- **Discrete orthogonality of sines.** For a natural number `n` and an integer `d`,
`∑_{k < n} sin (2π k d / n) = 0`. -/
theorem sum_range_sin_two_pi_mul_mul_div (n : ℕ) (d : ℤ) :
    ∑ k ∈ range n, sin (2 * π * k * d / n) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  by_cases hd : (n : ℤ) ∣ d
  · obtain ⟨q, rfl⟩ := hd
    refine sum_eq_zero fun k _ ↦ ?_
    rw [show 2 * π * k * ((n * q : ℤ) : ℝ) / n = ((2 * k * q : ℤ) : ℝ) * π by
      push_cast
      field_simp]
    exact sin_int_mul_pi _
  · have h := sum_sin n (two_pi_mul_div_ne_int_mul_two_pi hn hd) 0
    rw [nat_mul_two_pi_mul_div_div_two hn, sin_int_mul_pi, zero_mul, zero_div] at h
    rw [← h]
    exact sum_congr rfl fun k _ ↦ by ring_nf

/-- **The smallest real part of an odd root of unity.** For odd `n` and every integer `k`,
`-cos (π / n) ≤ cos (2π k / n)`; equality holds at `k = (n ± 1) / 2`. -/
theorem neg_cos_pi_div_le_cos_two_pi_mul_div {n : ℕ} (hn : Odd n) (k : ℤ) :
    -cos (π / n) ≤ cos (2 * π * k / n) := by
  have hn0 : 0 < n := hn.pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  -- Reduce `k` modulo `n` to `r ∈ [0, n)`.
  set r := k % n with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrn : r < n := Int.emod_lt_of_pos _ (by omega)
  have hk : cos (2 * π * k / n) = cos (2 * π * r / n) := by
    rw [← Int.emod_add_mul_ediv k n, ← hr]
    rw [show 2 * π * ((r + n * (k / n) : ℤ) : ℝ) / n = 2 * π * r / n + ((k / n : ℤ) : ℝ) * (2 * π)
      by push_cast; field_simp]
    exact cos_add_int_mul_two_pi _ _
  rw [hk]
  -- `2r ≠ n` as `n` is odd; compare `2π r / n` with `π`.
  have hrn' : 2 * r ≠ n := by
    obtain ⟨m, rfl⟩ := hn
    omega
  rcases lt_or_gt_of_ne hrn' with h | h
  · -- Here `π - 2π r / n ∈ [π / n, π]`.
    have h' : (2 * r + 1 : ℝ) ≤ n := by exact_mod_cast (show 2 * r + 1 ≤ n by omega)
    rw [show cos (2 * π * r / n) = -cos (π - 2 * π * r / n) by rw [cos_pi_sub, neg_neg],
      neg_le_neg_iff]
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · have : 0 ≤ 2 * π * r / n :=
        div_nonneg (mul_nonneg (by positivity) (by exact_mod_cast hr0)) hnR.le
      linarith
    · rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hnR]
      nlinarith [pi_pos]
  · -- Here `2π r / n - π ∈ [π / n, π)`.
    have h' : (n + 1 : ℝ) ≤ 2 * r := by exact_mod_cast (show n + 1 ≤ 2 * r by omega)
    have hrn'' : (r : ℝ) < n := by exact_mod_cast hrn
    rw [show cos (2 * π * r / n) = -cos (2 * π * r / n - π) by rw [cos_sub_pi, neg_neg],
      neg_le_neg_iff]
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · rw [sub_le_iff_le_add, div_le_iff₀ hnR]
      nlinarith [pi_pos]
    · rw [le_sub_iff_add_le, div_add' _ _ _ hnR.ne', div_le_div_iff_of_pos_right hnR]
      nlinarith [pi_pos]

/-- `cos (π / 7)` is a root of `8 x ^ 3 - 4 x ^ 2 - 4 x + 1`. This is the analogue for `7` of
`Real.quadratic_root_cos_pi_div_five`. -/
theorem cubic_root_cos_pi_div_seven :
    8 * cos (π / 7) ^ 3 - 4 * cos (π / 7) ^ 2 - 4 * cos (π / 7) + 1 = 0 := by
  have hpos : 0 < cos (π / 7) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  -- With `θ = π / 7`, `cos (4 θ) = -cos (3 θ)`, a quartic equation with the factor `x + 1`.
  have h : cos (2 * (2 * (π / 7))) = -cos (3 * (π / 7)) := by
    rw [← cos_pi_sub]
    congr 1
    ring
  rw [cos_two_mul, cos_two_mul, cos_three_mul] at h
  refine (mul_eq_zero.1 ?_).resolve_left (by positivity : cos (π / 7) + 1 ≠ 0)
  linear_combination h

/-- For `n ≥ 2`, the primitive `n`-th root of unity `exp (2πi / n)` has real part less than `1`. -/
theorem cos_two_pi_div_lt_one {n : ℕ} (hn : 2 ≤ n) : cos (2 * π / n) < 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← cos_zero]
  refine cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pi_pos]

/-- **The largest real part of a nontrivial root of unity.** Unless `n` divides the integer `k`,
`cos (2π k / n) ≤ cos (2π / n)`. -/
theorem cos_two_pi_mul_div_le_cos_two_pi_div {n : ℕ} {k : ℤ} (hk : ¬(n : ℤ) ∣ k) :
    cos (2 * π * k / n) ≤ cos (2 * π / n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- Replace `k` by its residue `r` of least absolute value; the cosine is even.
  set r := k.bmod n
  obtain ⟨q, hq⟩ : (n : ℤ) ∣ k - r := Int.dvd_self_sub_bmod
  have hr0 : 1 ≤ |r| := Int.one_le_abs fun h ↦ hk ⟨q, by rw [← hq, h, sub_zero]⟩
  have hrn : 2 * |r| ≤ n := by
    have h₁ := Int.le_bmod (x := k) hn
    have h₂ := Int.bmod_lt (x := k) hn
    rcases abs_cases r with h | h <;> omega
  have hcos : cos (2 * π * k / n) = cos (2 * π * |(r : ℝ)| / n) := by
    have hk' : (k : ℝ) = r + n * q := by exact_mod_cast sub_eq_iff_eq_add'.1 hq
    have hangle : 2 * π * (r + n * q) / n = 2 * π * r / n + q * (2 * π) := by field_simp
    rw [hk', hangle, cos_add_int_mul_two_pi, ← cos_abs, abs_div, abs_mul, abs_of_pos two_pi_pos,
      abs_of_pos hnR]
  have hr0' : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast hr0
  have hrn' : 2 * |(r : ℝ)| ≤ n := by exact_mod_cast hrn
  rw [hcos]
  refine cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right two_pi_pos.le hr0') hnR.le)
  rw [div_le_iff₀ hnR]
  nlinarith [pi_pos]

/-- **Discrete orthogonality of cosines over a half period.** For `n ≠ 0` and an integer `r`,
`∑_{k=0}^{n} c_k cos (r k π / n)` is `2n` if `2n ∣ r` and `0` otherwise, where `c_k = 1` for
`k = 0, n` and `c_k = 2` for `0 < k < n`: the even-symmetric form of
`Real.sum_range_cos_two_pi_mul_mul_div` for `2n`. -/
theorem sum_range_ite_mul_cos_mul_pi_div {n : ℕ} (hn : n ≠ 0) (r : ℤ) :
    ∑ k ∈ range (n + 1), (if k = 0 ∨ k = n then (1 : ℝ) else 2) * cos (r * k * π / n) =
      if (2 * n : ℤ) ∣ r then 2 * (n : ℝ) else 0 := by
  set g : ℕ → ℝ := fun k ↦ cos (r * k * π / n) with hg
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfull : ∑ k ∈ range (2 * n), g k = if (2 * n : ℤ) ∣ r then 2 * (n : ℝ) else 0 := by
    have h := sum_range_cos_two_pi_mul_mul_div (2 * n) r
    push_cast at h
    rw [← h]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [hg]
    congr 1
    field_simp
  -- The second half of the period reflects onto the first.
  have hrefl (k : ℕ) (hk : k < n) : g (n + k) = g (n - 1 - k + 1) := by
    simp only [hg]
    have hindex : n - 1 - k + 1 = n - k := by omega
    have hangle : (r : ℝ) * (n + k) * π / n = r * (2 * π) - r * (n - k) * π / n := by
      field_simp
      ring
    rw [hindex, Nat.cast_sub hk.le, Nat.cast_add, hangle, cos_int_mul_two_pi_sub]
  have hc (k : ℕ) (hk : k ∈ range (n + 1)) : (if k = 0 ∨ k = n then (1 : ℝ) else 2) * g k =
      (if k < n then g k else 0) + (if k = 0 then 0 else g k) := by
    have := mem_range.mp hk
    split_ifs <;> first | (exfalso; omega) | ring
  have h1 : ∑ k ∈ range (n + 1), (if k < n then g k else 0) = ∑ k ∈ range n, g k :=
    sum_range_ite_lt g (Nat.le_succ n)
  have h2 : ∑ k ∈ range (n + 1), (if k = 0 then 0 else g k) = ∑ k ∈ range n, g (k + 1) := by
    simp [sum_range_succ']
  rw [sum_congr rfl hc, sum_add_distrib, h1, h2, ← hfull, two_mul, sum_range_add,
    sum_congr rfl fun k hk ↦ hrefl k (mem_range.mp hk), sum_range_reflect (fun k ↦ g (k + 1)) n]

end Real
