/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
public import TauCeti.InformationTheory.Coding.Krawtchouk.Basic
import Mathlib.Algebra.Polynomial.Expand
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.Data.Nat.Choose.Vandermonde
import TauCeti.InformationTheory.Coding.Krawtchouk.Symmetry

/-!
# Binary Krawtchouk values and the middle-degree bound

For binary words of length `N`, the Krawtchouk value `K_w(j) = krawtchouk 2 N w j` is the
coefficient of `z^w` in `(1 + z)^(N - j) (1 - z)^j`, that is
`K_w(j) = Σ_i (-1)^i C(j, i) C(N - j, w - i)`. It is the sum of the Walsh characters of weight `w`
on the binary cube, evaluated at a point of weight `j` (`TauCeti.sum_powersetCard_prod_spin`).

Substituting `-z` for `z` exchanges the two factors of the generating polynomial, so
`K_w(N - j) = (-1)ʷ K_w(j)` (`TauCeti.krawtchouk_two_sub_right`). Combined with the symmetry
`C(N, j) K_w(j) = C(N, w) K_j(w)` (`TauCeti.choose_mul_krawtchouk_two_comm`) this gives the
reversal of the degree, `K_(N - w)(j) = (-1)ʲ K_w(j)` (`TauCeti.krawtchouk_two_sub_left`). At the
two degrees next to the middle of an even length `N = 2n` it says
`K_(n + 1)(j) = (-1)ʲ K_(n - 1)(j)` (`TauCeti.krawtchouk_two_add_one_eq_neg_one_pow_mul`).

The main result is the bound `n |K_(n - 1)(j)| ≤ C(2n, n - 1)` for `0 < j < 2n`
(`TauCeti.natCast_mul_abs_krawtchouk_two_sub_one_le`), attained at `j = 1`
(`TauCeti.natCast_mul_krawtchouk_two_sub_one_one`). By the symmetry it is equivalent to
`n |K_j(n - 1)| ≤ C(2n, j)` (`TauCeti.natCast_mul_abs_krawtchouk_two_le_choose`). The values
`K_j(n - 1)` are the coefficients of `(1 + z)^(n + 1) (1 - z)^(n - 1) = (1 - z²)^(n - 1) (1 + z)²`,
namely `2 (-1)^m C(n - 1, m)` at `j = 2m + 1` and `(-1)^m (C(n - 1, m) - C(n - 1, m - 1))` at
`j = 2m` with `m ≥ 1`. These values are stated at length `2n + 2` and argument `n`, to avoid
truncated subtraction (`TauCeti.krawtchouk_two_two_mul_add_two_two_mul_add_one`,
`TauCeti.krawtchouk_two_two_mul_add_two_two_mul_add_two`), and each is compared with one or two
terms of Vandermonde's identity for `C(2n, j)`.

Bounds of this kind on the Walsh layer sums of the cube enter the trace estimates in Enflo's
construction of a separable reflexive Banach space without the approximation property.

## References

* P. Enflo, *A counterexample to the approximation problem in Banach spaces*, Acta Math. 130
  (1973), 309–317.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
  North-Holland (1977), Chapter 5, §7.
-/

public section

namespace TauCeti

open Finset Polynomial

/-- The sum of the products of `k` spins of a configuration `x` is the value of the binary
Krawtchouk polynomial of degree `k` at the number of sites where `x` is `true`. -/
theorem sum_powersetCard_prod_spin {ι : Type*} [Fintype ι] (k : ℕ) (x : ι → Bool) :
    ∑ S ∈ univ.powersetCard k, ∏ i ∈ S, spin x i =
      krawtchouk 2 (Fintype.card ι) k #{i | x i = true} := by
  have hdist : hammingDist x (fun _ ↦ false) = #{i | x i = true} := by simp [hammingDist]
  rw [← hdist, krawtchouk_hammingDist_eq_sum]
  push_cast
  refine sum_congr rfl fun S _ ↦ prod_congr rfl fun i _ ↦ ?_
  cases hi : x i <;> norm_num [spin_def, hi]

/-- **Reversal of the argument** of a binary Krawtchouk value: `K_w(N - j) = (-1)ʷ K_w(j)` for
`j ≤ N`. -/
theorem krawtchouk_two_sub_right {N j : ℕ} (hj : j ≤ N) (w : ℕ) :
    krawtchouk 2 N w (N - j) = (-1) ^ w * krawtchouk 2 N w j := by
  simp only [krawtchouk_def, Nat.cast_ofNat, show (2 - 1 : ℤ) = 1 by norm_num, one_pow, mul_one,
    Nat.sub_sub_self hj, mul_sum]
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun a ha ↦ ?_
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 ha))
  rw [show a + b + 1 - 1 - a = b by omega, Nat.add_sub_cancel_left, Nat.add_sub_cancel, pow_add]
  have h : ((-1 : ℤ) ^ a) * (-1) ^ a = 1 := by rw [← mul_pow]; simp
  linear_combination -((-1 : ℤ) ^ b * ((N - j).choose b * j.choose a : ℤ)) * h

/-- **Reversal of the degree** of a binary Krawtchouk value: `K_(N - w)(j) = (-1)ʲ K_w(j)` for
`w ≤ N` and `j ≤ N`. -/
theorem krawtchouk_two_sub_left {N w j : ℕ} (hw : w ≤ N) (hj : j ≤ N) :
    krawtchouk 2 N (N - w) j = (-1) ^ j * krawtchouk 2 N w j := by
  have hc : (N.choose j : ℤ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  refine mul_left_cancel₀ hc ?_
  rw [choose_mul_krawtchouk_two_comm, Nat.choose_symm hw, krawtchouk_two_sub_right hw,
    mul_left_comm, choose_mul_krawtchouk_two_comm]
  ring

/-- At even length `2n`, the binary Krawtchouk values of degrees `n + 1` and `n - 1` agree up to
sign: `K_(n + 1)(j) = (-1)ʲ K_(n - 1)(j)` for `0 < n` and `j ≤ 2n`. -/
theorem krawtchouk_two_add_one_eq_neg_one_pow_mul {n j : ℕ} (hn : 0 < n) (hj : j ≤ 2 * n) :
    krawtchouk 2 (2 * n) (n + 1) j = (-1) ^ j * krawtchouk 2 (2 * n) (n - 1) j := by
  rw [← krawtchouk_two_sub_left (by omega) hj, show 2 * n - (n - 1) = n + 1 by omega]

/-- The binary generating polynomial of the values `K_•(n)` at length `2n + 2`,
`(1 + X)^(n + 2) (1 - X)^n = (1 - X²)^n (1 + X)²`, split into its even and odd parts. -/
private theorem generating_two_two_mul_add_two (n : ℕ) :
    ((1 + ((2 : ℕ) - 1 : ℤ[X]) * X) ^ (2 * n + 2 - n) * (1 - X) ^ n : ℤ[X]) =
      expand ℤ 2 ((1 - X) ^ n * (1 + X)) + C 2 * (X * expand ℤ 2 ((1 - X) ^ n)) := by
  have h : (1 - X ^ 2 : ℤ[X]) = (1 + X) * (1 - X) := by ring
  rw [show 2 * n + 2 - n = n + 2 by omega]
  simp only [map_mul, map_pow, map_sub, map_add, map_one, expand_X, h, mul_pow, C_ofNat]
  push_cast
  ring

/-- The odd-degree binary Krawtchouk values at the argument `n` and length `2n + 2`:
`K_(2m + 1)(n) = 2 (-1)^m C(n, m)`. -/
theorem krawtchouk_two_two_mul_add_two_two_mul_add_one (n m : ℕ) :
    krawtchouk 2 (2 * n + 2) (2 * m + 1) n = 2 * (-1) ^ m * n.choose m := by
  have hodd : ¬2 ∣ 2 * m + 1 := by omega
  rw [← coeff_krawtchouk_generating, generating_two_two_mul_add_two]
  simp only [coeff_add, coeff_C_mul, coeff_X_mul, coeff_expand two_pos, hodd, dvd_mul_right,
    ite_false, ite_true, Nat.mul_div_cancel_left m two_pos, coeff_one_sub_X_pow]
  ring

/-- The even-degree binary Krawtchouk values at the argument `n` and length `2n + 2`:
`K_(2m + 2)(n) = (-1)^(m + 1) (C(n, m + 1) - C(n, m))`. -/
theorem krawtchouk_two_two_mul_add_two_two_mul_add_two (n m : ℕ) :
    krawtchouk 2 (2 * n + 2) (2 * m + 2) n =
      (-1) ^ (m + 1) * (n.choose (m + 1) - n.choose m) := by
  have hodd : ¬2 ∣ 2 * m + 1 := by omega
  have heven : 2 ∣ 2 * m + 2 := ⟨m + 1, by ring⟩
  have hdiv : (2 * m + 2) / 2 = m + 1 := by omega
  rw [← coeff_krawtchouk_generating, generating_two_two_mul_add_two]
  simp only [coeff_add, coeff_C_mul, coeff_X_mul, coeff_expand two_pos, hodd, heven, hdiv,
    ite_false, ite_true, mul_add, mul_one, coeff_mul_X, coeff_one_sub_X_pow]
  ring

/-- The odd case of `TauCeti.natCast_mul_abs_krawtchouk_two_le_choose`:
`2 (n + 1) C(n, m) ≤ C(2n + 2, 2m + 1)`, from two terms of Vandermonde's identity. -/
private theorem two_mul_succ_mul_choose_le (n m : ℕ) :
    2 * (n + 1) * n.choose m ≤ (2 * n + 2).choose (2 * m + 1) := by
  have h1 := Nat.choose_mul_succ_eq n m
  have h2 := Nat.le_add_choose_succ (n + 1) m
  have h3 := Nat.choose_mul_choose_add_choose_mul_choose_le_add_choose
    (Nat.ne_add_one m) (n + 1) (n + 1)
  rw [show n + 1 + (n + 1) = 2 * n + 2 by ring, show m + (m + 1) = 2 * m + 1 by ring] at h3
  calc 2 * (n + 1) * n.choose m = 2 * ((n + 1).choose m * (n + 1 - m)) := by rw [← h1]; ring
    _ ≤ 2 * ((n + 1).choose m * (n + 1).choose (m + 1)) := by gcongr; omega
    _ ≤ _ := by linarith

/-- The even case of `TauCeti.natCast_mul_abs_krawtchouk_two_le_choose`: for `m < n`, both
`(n + 1) C(n, m + 1)` and `(n + 1) C(n, m)` are at most `C(n + 1, m + 1)² ≤ C(2n + 2, 2m + 2)`. -/
private theorem succ_mul_choose_le_and_succ_mul_choose_le {n m : ℕ} (hm : m < n) :
    (n + 1) * n.choose (m + 1) ≤ (2 * n + 2).choose (2 * m + 2) ∧
      (n + 1) * n.choose m ≤ (2 * n + 2).choose (2 * m + 2) := by
  have hsq : (n + 1).choose (m + 1) * (n + 1).choose (m + 1) ≤
      (2 * n + 2).choose (2 * m + 2) := by
    have h := Nat.choose_mul_choose_le_add_choose (n + 1) (n + 1) (m + 1) (m + 1)
    rwa [show n + 1 + (n + 1) = 2 * n + 2 by ring, show m + 1 + (m + 1) = 2 * m + 2 by ring] at h
  -- `n - m ≤ C(n + 1, m + 1)`, and `m + 1 ≤ C(n + 1, m + 1) = C(n + 1, n - m)` by symmetry
  have hle₁ := Nat.le_add_choose_succ (n + 1) m
  have hle₂ := Nat.le_add_choose_succ (n + 1) (n - m - 1)
  rw [show n - m - 1 + 1 = n - m by omega,
    Nat.choose_symm_of_eq_add (show n + 1 = (n - m) + (m + 1) by omega)] at hle₂
  constructor
  · calc (n + 1) * n.choose (m + 1) = (n + 1).choose (m + 1) * (n - m) := by
          rw [mul_comm, Nat.choose_mul_succ_eq, show n + 1 - (m + 1) = n - m by omega]
      _ ≤ (n + 1).choose (m + 1) * (n + 1).choose (m + 1) := by gcongr; omega
      _ ≤ _ := hsq
  · calc (n + 1) * n.choose m = (n + 1).choose (m + 1) * (m + 1) := Nat.add_one_mul_choose_eq n m
      _ ≤ (n + 1).choose (m + 1) * (n + 1).choose (m + 1) := by gcongr; omega
      _ ≤ _ := hsq

/-- The bound `n |K_j(n - 1)| ≤ C(2n, j)` on the binary Krawtchouk values at the argument
`n - 1` and length `2n`, for `0 < j < 2n`. By the symmetry
`TauCeti.choose_mul_krawtchouk_two_comm` it is equivalent to
`TauCeti.natCast_mul_abs_krawtchouk_two_sub_one_le`. -/
theorem natCast_mul_abs_krawtchouk_two_le_choose {n j : ℕ} (hj₀ : 0 < j) (hj : j < 2 * n) :
    (n : ℤ) * |krawtchouk 2 (2 * n) j (n - 1)| ≤ (2 * n).choose j := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, show 2 * (k + 1) = 2 * k + 2 by ring]
  obtain ⟨m, rfl | rfl⟩ : ∃ m, j = 2 * m + 1 ∨ j = 2 * m + 2 := ⟨(j - 1) / 2, by omega⟩
  · simp only [krawtchouk_two_two_mul_add_two_two_mul_add_one, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, mul_one, abs_two, Nat.abs_cast]
    have h := two_mul_succ_mul_choose_le k m
    push_cast at h ⊢
    linarith
  · obtain ⟨h₁, h₂⟩ := succ_mul_choose_le_and_succ_mul_choose_le (show m < k by omega)
    simp only [krawtchouk_two_two_mul_add_two_two_mul_add_two, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul]
    zify at h₁ h₂
    push_cast at h₁ h₂ ⊢
    rcases abs_cases ((k.choose (m + 1) : ℤ) - k.choose m) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      nlinarith [Nat.cast_nonneg (α := ℤ) (k.choose m), Nat.cast_nonneg (α := ℤ) (k.choose (m + 1))]

/-- **The middle-degree Krawtchouk bound**: for `0 < j < 2n`, the binary Krawtchouk value of
degree `n - 1` and length `2n` satisfies `n |K_(n - 1)(j)| ≤ C(2n, n - 1)`. -/
theorem natCast_mul_abs_krawtchouk_two_sub_one_le {n j : ℕ} (hj₀ : 0 < j) (hj : j < 2 * n) :
    (n : ℤ) * |krawtchouk 2 (2 * n) (n - 1) j| ≤ (2 * n).choose (n - 1) := by
  have hc : (0 : ℤ) < (2 * n).choose j := by exact_mod_cast Nat.choose_pos hj.le
  refine le_of_mul_le_mul_left ?_ hc
  have h := natCast_mul_abs_krawtchouk_two_le_choose hj₀ hj
  calc ((2 * n).choose j : ℤ) * (n * |krawtchouk 2 (2 * n) (n - 1) j|)
      = n * |((2 * n).choose j : ℤ) * krawtchouk 2 (2 * n) (n - 1) j| := by
        rw [abs_mul, Nat.abs_cast]
        ring
    _ = (2 * n).choose (n - 1) * (n * |krawtchouk 2 (2 * n) j (n - 1)|) := by
        rw [choose_mul_krawtchouk_two_comm, abs_mul, Nat.abs_cast]
        ring
    _ ≤ (2 * n).choose (n - 1) * (2 * n).choose j := by gcongr
    _ = _ := mul_comm _ _

/-- The middle-degree Krawtchouk bound `TauCeti.natCast_mul_abs_krawtchouk_two_sub_one_le` is
attained at `j = 1`: `n K_(n - 1)(1) = C(2n, n - 1)` for `0 < n`. -/
theorem natCast_mul_krawtchouk_two_sub_one_one {n : ℕ} (hn : 0 < n) :
    (n : ℤ) * krawtchouk 2 (2 * n) (n - 1) 1 = (2 * n).choose (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := choose_mul_krawtchouk_two_comm (2 * (k + 1)) (k + 1 - 1) 1
  rw [Nat.add_sub_cancel, show 2 * (k + 1) = 2 * k + 2 by ring] at h ⊢
  -- `K_1(k) = 2` at length `2k + 2`, the case `m = 0` of the odd-degree values
  have h1 := krawtchouk_two_two_mul_add_two_two_mul_add_one k 0
  norm_num at h1
  rw [h1, Nat.choose_one_right] at h
  push_cast at h ⊢
  linarith

end TauCeti
