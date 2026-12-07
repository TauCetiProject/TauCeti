/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.Quadratic.Truncation
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.PSeries
import TauCeti.Analysis.Real.SumInvSqrt
import TauCeti.Data.Nat.Interval
import TauCeti.Data.Nat.Periodic.Card
import TauCeti.NumberTheory.LSeries.Totient

/-!
# The mean value of `L(1, χ_D)` over all positive discriminants

For a nonsquare discriminant `D ≡ 0, 1 (mod 4)` let `χ_D = (D / ·)` be its Kronecker character,
which is primitive only when `D` is fundamental. This file proves

`∑_{0 < D ≤ T} L(1, χ_D) = ζ(2) / (2 ζ(3)) · T + O(√T log T)`,

the sum running over the nonsquare discriminants, with the explicit error `22 √T (1 + log T)`.
Through the class number formula for quadratic orders, `h_D log ε_D = √D L(1, χ_D)` for
`D > 0`, partial summation turns it into Siegel's mean value of the class numbers of indefinite
binary quadratic forms weighted by their regulators.

The proof is elementary. Each `L(1, χ_D)` is truncated at `T`
(`TauCeti.norm_LFunction_kroneckerChar_one_sub_sum_Icc_div_le`), and the order of summation is
exchanged, so that the main step is the sum of `(D / n)` over the discriminants `0 < D ≤ T`, for
each fixed `n`:

* for `n` not a square, `(D / n)` cancels: on `D = 4E` it is `(n* / E)` with
  `n* = (-1) ^ ((n - 1) / 2) n` when `n` is odd and `0` when `n` is even, and on `D ≡ 1 (mod 4)` it
  is the average of `(4n / D)` and `(-4n / D)`, by quadratic reciprocity. Pólya–Vinogradov for
  these Kronecker characters bounds the sum by `3 √n (1 + log 4n)`
  (`TauCeti.abs_sum_kroneckerSym_le_of_not_isSquare`);
* for `n = m²` it counts the discriminants prime to `m`, which have density `φ(m) / (2m)`
  (`TauCeti.abs_sum_kroneckerSym_sq_sub_le`).

The main term is therefore `T / 2 · ∑_m φ(m) / m³ = ζ(2) / (2 ζ(3)) · T`
(`TauCeti.ofReal_tsum_totient_div_cube`). The square discriminants, the truncation of the
diagonal series and the error terms all contribute `O(√T log T)`. Since `L(1, χ_D)` depends on
proofs that `D` is a discriminant, the sum is stated through `TauCeti.kroneckerLFunction`, which
is `L(s, χ_D)` at discriminants and `0` elsewhere.

## Main definitions

* `TauCeti.kroneckerLFunction D s`: `L(s, χ_D)` for a discriminant `D ≠ 0`, and `0` otherwise.

## Main results

* `TauCeti.abs_sum_kroneckerSym_le_of_not_isSquare`: for `n` not a square,
  `|∑_{0 < D ≤ T} (D / n)| ≤ 3 √n (1 + log 4n)`.
* `TauCeti.abs_sum_kroneckerSym_sq_sub_le`: for `m ≠ 0`,
  `|∑_{0 < D ≤ T} (D / m²) - T φ(m) / (2m)| ≤ 2m (1 + log 4m²)`.
* `TauCeti.norm_sum_kroneckerLFunction_one_sub_le`: the mean value of `L(1, χ_D)`.

## References

* C. L. Siegel, *The average measure of quadratic forms with given determinant and signature*,
  Ann. of Math. (2) 45 (1944), 667–685.
* D. Goldfeld, J. Hoffstein, *Eisenstein series of 1/2-integral weight and the mean value of
  real Dirichlet L-series*, Invent. Math. 80 (1985), 185–208: the mean value over all
  discriminants, with a sharper error term, and the order class number convention.
* M. Bhargava, A. Shankar, *Binary quartic forms having bounded invariants, and the boundedness
  of the average rank of elliptic curves*, Ann. of Math. (2) 181 (2015), 191–242, Theorem 1.4:
  Siegel's count in this normalization.
-/

public section

open Finset

namespace TauCeti

/-- For `n ≠ 0`, `2 [D ≡ 1 (mod 4)] (D / n) = (4n / D) + (-4n / D)`: at odd `D` the two
symbols are `(n / D)` and `χ₄(D) (n / D)`, and `(D / n) = (n / D)` for `D ≡ 1 (mod 4)`. -/
private theorem two_mul_ite_kroneckerSym_eq (D n : ℕ) (hn : n ≠ 0) :
    2 * (if D % 4 = 1 then kroneckerSym D n else 0) =
      kroneckerSym (4 * n) D + kroneckerSym (-4 * n) D := by
  rcases Nat.even_or_odd D with hD | hD
  · have h2 : (2 : ℤ) ∣ D := by exact_mod_cast even_iff_two_dvd.mp hD
    rw [kroneckerSym_eq_zero_of_two_dvd (dvd_mul_of_dvd_left (by norm_num) _) h2,
      kroneckerSym_eq_zero_of_two_dvd (dvd_mul_of_dvd_left (by norm_num) _) h2,
      ite_eq_right_iff.mpr fun h ↦ absurd (even_iff_two_dvd.mp hD) (by omega)]
    simp
  · have hDo : Odd (D : ℤ) := by exact_mod_cast hD
    rw [kroneckerSym_four_mul_left_of_odd _ hDo, neg_mul,
      neg_eq_neg_one_mul (4 * (n : ℤ)),
      kroneckerSym_mul_left (by norm_num) (mul_ne_zero four_ne_zero (by exact_mod_cast hn)),
      kroneckerSym_four_mul_left_of_odd _ hDo, kroneckerSym_neg_one_left_of_odd hDo,
      ZMod.χ₄_int_eq_if_mod_four]
    have h2 : (D : ℤ) % 2 = 1 := Int.odd_iff.mp hDo
    rcases (by omega : D % 4 = 1 ∨ D % 4 = 3) with h4 | h4
    · have h4' : (D : ℤ) % 4 = 1 := by omega
      simp only [h4, h4', h2, ite_true, one_ne_zero, ite_false,
        kroneckerSym_quadratic_reciprocity_one_mod_four h4]
      ring
    · have h4' : (D : ℤ) % 4 = 3 := by omega
      simp only [h4, h4', h2, one_ne_zero, ite_false, (by norm_num : (3 : ℤ) ≠ 1),
        (by norm_num : (3 : ℕ) ≠ 1)]
      ring


private theorem sum_filter_mod_four_eq_zero_or_one (T n : ℕ) :
    ∑ D ∈ {D ∈ Icc 1 T | D % 4 = 0 ∨ D % 4 = 1}, kroneckerSym D n =
      ∑ E ∈ Icc 1 (T / 4), kroneckerSym (4 * E) n +
        ∑ D ∈ {D ∈ Icc 1 T | D % 4 = 1}, kroneckerSym D n := by
  rw [filter_or, sum_union (disjoint_filter.mpr fun _ _ h ↦ by omega),
    filter_congr fun D _ ↦ Nat.dvd_iff_mod_eq_zero.symm, Nat.sum_Icc_filter_dvd_eq]
  push_cast
  rfl

private theorem two_mul_sum_filter_mod_four_eq_one (T : ℕ) {n : ℕ} (hn : n ≠ 0) :
    2 * ∑ D ∈ {D ∈ Icc 1 T | D % 4 = 1}, kroneckerSym D n =
      ∑ D ∈ Icc 1 T, kroneckerSym (4 * n) D + ∑ D ∈ Icc 1 T, kroneckerSym (-4 * n) D := by
  rw [sum_filter, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun D _ ↦ two_mul_ite_kroneckerSym_eq D n hn

private theorem abs_sum_Icc_kroneckerSym_le {D : ℤ} (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4])
    (hD₀ : D ≠ 0) (hsq : ¬ IsSquare D) (K : ℕ) :
    |((∑ n ∈ Icc 1 K, kroneckerSym D n : ℤ) : ℝ)| ≤
      Real.sqrt D.natAbs * (1 + Real.log D.natAbs) := by
  have h := norm_sum_Icc_kroneckerChar_le hD hD₀ hsq K
  simp only [kroneckerChar_natCast] at h
  rwa [← Int.cast_sum, Complex.norm_intCast] at h


private theorem not_isSquare_four_mul {n : ℤ} (hn : ¬ IsSquare n) : ¬ IsSquare (4 * n) := by
  rintro ⟨r, hr⟩
  obtain ⟨s, rfl⟩ : Even r := by
    have : Even (r * r) := hr ▸ ⟨2 * n, by ring⟩
    simpa [Int.even_mul] using this
  exact hn ⟨s, by linarith⟩

/-- Pólya–Vinogradov for the discriminant `4 d`, in terms of `|d|`. -/
private theorem abs_sum_Icc_kroneckerSym_four_mul_le {d : ℤ} (hd : d ≠ 0)
    (hsq : ¬ IsSquare (4 * d)) (K : ℕ) :
    |((∑ D ∈ Icc 1 K, kroneckerSym (4 * d) D : ℤ) : ℝ)| ≤
      2 * Real.sqrt d.natAbs * (1 + Real.log (4 * d.natAbs)) := by
  have h := abs_sum_Icc_kroneckerSym_le (D := 4 * d)
    (.inl (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right 4 _))) (by simp [hd]) hsq K
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Int.natAbs_mul, Nat.cast_mul, Real.sqrt_mul (by positivity)] at h
  simpa only [show (((4 : ℤ).natAbs : ℕ) : ℝ) = 4 by norm_num, h4] using h

/-- The discriminants `D ≡ 0 (mod 4)`: for odd `n`, `(4 E / n) = (n* / E)` with
`n* = (-1) ^ ((n - 1) / 2) n`. -/
private theorem abs_sum_four_mul_kroneckerSym_le {n : ℕ} (hn : ¬ IsSquare n) (T : ℕ) :
    |((∑ E ∈ Icc 1 (T / 4), kroneckerSym (4 * E) n : ℤ) : ℝ)| ≤
      Real.sqrt n * (1 + Real.log n) := by
  have hn₀ : n ≠ 0 := by rintro rfl; exact hn ⟨0, rfl⟩
  rcases Nat.even_or_odd n with he | ho
  · have h2 : (2 : ℤ) ∣ n := by exact_mod_cast even_iff_two_dvd.mp he
    rw [sum_eq_zero fun E _ ↦
      kroneckerSym_eq_zero_of_two_dvd (dvd_mul_of_dvd_left (by norm_num) _) h2]
    simp only [Int.cast_zero, abs_zero]
    positivity
  rw [sum_congr rfl fun E _ ↦ by
    rw [kroneckerSym_four_mul_left_of_odd _ (by exact_mod_cast ho),
      kroneckerSym_natCast_right_of_odd ho]]
  have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by have := Nat.odd_iff.mp ho; omega
  have habs : ((-1) ^ (n / 2) * (n : ℤ)).natAbs = n := by simp [Int.natAbs_mul]
  have hD : (-1) ^ (n / 2) * (n : ℤ) ≡ 0 [ZMOD 4] ∨ (-1) ^ (n / 2) * (n : ℤ) ≡ 1 [ZMOD 4] := by
    right
    rcases hn4 with h | h
    · rw [Even.neg_one_pow (Nat.even_iff.mpr (by omega)), one_mul, Int.ModEq]; omega
    · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), Int.ModEq]; omega
  have hsq : ¬ IsSquare ((-1) ^ (n / 2) * (n : ℤ)) := by
    rcases hn4 with h | h
    · rwa [Even.neg_one_pow (Nat.even_iff.mpr (by omega)), one_mul, Int.isSquare_natCast_iff]
    · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), neg_one_mul]
      exact not_isSquare_of_neg (by have := Nat.pos_of_ne_zero hn₀; omega)
  have h := abs_sum_Icc_kroneckerSym_le hD (by simp [hn₀]) hsq (T / 4)
  rwa [habs] at h

/-- The discriminants `D ≡ 1 (mod 4)`, through
`2 [D ≡ 1 (mod 4)] (D / n) = (4n / D) + (-4n / D)`. -/
private theorem abs_sum_mod_four_eq_one_kroneckerSym_le {n : ℕ} (hn : ¬ IsSquare n) (T : ℕ) :
    |((∑ D ∈ {D ∈ Icc 1 T | D % 4 = 1}, kroneckerSym D n : ℤ) : ℝ)| ≤
      2 * Real.sqrt n * (1 + Real.log (4 * n)) := by
  have hn₀ : n ≠ 0 := by rintro rfl; exact hn ⟨0, rfl⟩
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn₀
  have hP := abs_sum_Icc_kroneckerSym_four_mul_le hn'
    (not_isSquare_four_mul (Int.isSquare_natCast_iff.not.mpr hn)) T
  have hM := abs_sum_Icc_kroneckerSym_four_mul_le (neg_ne_zero.mpr hn')
    (not_isSquare_of_neg (by have := Nat.pos_of_ne_zero hn₀; omega)) T
  simp only [Int.natAbs_neg, Int.natAbs_natCast, mul_neg, ← neg_mul] at hP hM
  have h2 : 2 * |((∑ D ∈ {D ∈ Icc 1 T | D % 4 = 1}, kroneckerSym D n : ℤ) : ℝ)| =
      |((∑ D ∈ Icc 1 T, kroneckerSym (4 * n) D : ℤ) : ℝ) +
        ((∑ D ∈ Icc 1 T, kroneckerSym (-4 * n) D : ℤ) : ℝ)| := by
    rw [← abs_two, ← abs_mul, ← Int.cast_two (R := ℝ), ← Int.cast_mul,
      two_mul_sum_filter_mod_four_eq_one T hn₀, Int.cast_add]
  linarith [abs_add_le ((∑ D ∈ Icc 1 T, kroneckerSym (4 * n) D : ℤ) : ℝ)
    ((∑ D ∈ Icc 1 T, kroneckerSym (-4 * n) D : ℤ) : ℝ)]

/-- For `n` not a square, the Kronecker symbols `(D / n)` over the positive discriminants
`D ≤ T`, `D ≡ 0, 1 (mod 4)`, cancel: their sum is `O(√n log n)` uniformly in `T`. -/
theorem abs_sum_kroneckerSym_le_of_not_isSquare {n : ℕ} (hn : ¬ IsSquare n) (T : ℕ) :
    |((∑ D ∈ {D ∈ Icc 1 T | D % 4 = 0 ∨ D % 4 = 1}, kroneckerSym D n : ℤ) : ℝ)| ≤
      3 * Real.sqrt n * (1 + Real.log (4 * n)) := by
  have hn₀ : n ≠ 0 := by rintro rfl; exact hn ⟨0, rfl⟩
  have hlog : Real.log n ≤ Real.log (4 * n) :=
    Real.log_le_log (by positivity) (by linarith [(by positivity : (0 : ℝ) ≤ n)])
  rw [sum_filter_mod_four_eq_zero_or_one, Int.cast_add]
  refine (abs_add_le _ _).trans ?_
  have hA := abs_sum_four_mul_kroneckerSym_le hn T
  have hB := abs_sum_mod_four_eq_one_kroneckerSym_le hn T
  have : Real.sqrt n * (1 + Real.log n) ≤ Real.sqrt n * (1 + Real.log (4 * n)) := by
    gcongr
  linarith

/-- The count of `E ≤ X` coprime to `q`, in the form used below. -/
private theorem abs_sum_Icc_ite_gcd_sub_le {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : 0 ≤ x) :
    |((∑ E ∈ Icc 1 ⌊x⌋₊, if (E : ℤ).gcd q = 1 then 1 else 0 : ℤ) : ℝ) - x * q.totient / q| ≤
      q.totient := by
  have h := Nat.abs_card_filter_coprime_Ioc_floor_sub_le hq hx
  rw [← Icc_add_one_left_eq_Ioc, zero_add] at h
  convert h using 4
  rw [sum_boole, Int.cast_natCast]
  congr 2
  exact filter_congr fun E _ ↦ by rw [Int.gcd_natCast_natCast, Nat.coprime_comm, Nat.Coprime]


private theorem abs_sum_four_mul_kroneckerSym_sq_sub_le {m : ℕ} (hm : Odd m) (T : ℕ) :
    |((∑ E ∈ Icc 1 (T / 4), kroneckerSym (4 * E) ((m : ℤ) ^ 2) : ℤ) : ℝ) -
        T / 4 * m.totient / m| ≤ m.totient := by
  have hodd : Odd ((m : ℤ) ^ 2) := by exact_mod_cast hm.pow
  have hx : ⌊(T : ℝ) / 4⌋₊ = T / 4 := by exact_mod_cast Nat.floor_div_eq_div (K := ℝ) T 4
  rw [sum_congr rfl fun E _ ↦ by rw [kroneckerSym_four_mul_left_of_odd _ hodd,
    kroneckerSym_sq_right]]
  have h := abs_sum_Icc_ite_gcd_sub_le hm.pos (x := (T : ℝ) / 4) (by positivity)
  rwa [hx] at h

private theorem abs_two_mul_sum_mod_four_eq_one_sq_sub_le {m : ℕ} (hm : m ≠ 0) (T : ℕ) :
    |2 * ((∑ D ∈ {D ∈ Icc 1 T | D % 4 = 1}, kroneckerSym D ((m : ℤ) ^ 2) : ℤ) : ℝ) -
        T * (2 * m).totient / (2 * m : ℕ)| ≤
      (2 * m).totient + 2 * m * (1 + Real.log (4 * m ^ 2)) := by
  have h2 := two_mul_sum_filter_mod_four_eq_one T (n := m ^ 2) (pow_ne_zero 2 hm)
  simp only [Nat.cast_pow] at h2
  have hsq : ∀ D ∈ Icc 1 T, kroneckerSym (4 * (m : ℤ) ^ 2) D =
      if (D : ℤ).gcd ((2 * m : ℕ) : ℤ) = 1 then 1 else 0 := fun D _ ↦ by
    rw [show (4 : ℤ) * m ^ 2 = (2 * m) ^ 2 by ring, kroneckerSym_sq_left, Int.gcd_comm,
      Nat.cast_mul, Nat.cast_two]
  rw [sum_congr rfl hsq] at h2
  have hC := abs_sum_Icc_ite_gcd_sub_le (q := 2 * m) (by omega) (x := (T : ℝ)) (by positivity)
  rw [Nat.floor_natCast] at hC
  have hM := abs_sum_Icc_kroneckerSym_four_mul_le (d := -m ^ 2) (by simp [hm])
    (not_isSquare_of_neg (by simp only [mul_neg, neg_neg_iff_pos]; positivity)) T
  simp only [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast, mul_neg, ← neg_mul,
    Nat.cast_pow] at hM
  rw [Real.sqrt_sq (by positivity)] at hM
  rw [← Int.cast_two (R := ℝ), ← Int.cast_mul, h2, Int.cast_add, add_sub_right_comm]
  refine (abs_add_le _ _).trans (add_le_add hC (hM.trans_eq ?_))
  ring


private theorem half_le_log_four_mul_sq {m : ℕ} (hm : m ≠ 0) : 1 / 2 ≤ Real.log (4 * m ^ 2) := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have h4 : (4 : ℝ) ≤ 4 * m ^ 2 := by nlinarith
  have := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 4 * m ^ 2)
  have : (4 * (m : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) h4
  linarith

/-- For `n = m²` a nonzero square, the Kronecker symbols `(D / m²)` over the positive discriminants
`D ≤ T` count the `D` prime to `m`, which have density `φ(m) / (2 m)`. -/
theorem abs_sum_kroneckerSym_sq_sub_le {m : ℕ} (hm : m ≠ 0) (T : ℕ) :
    |((∑ D ∈ {D ∈ Icc 1 T | D % 4 = 0 ∨ D % 4 = 1}, kroneckerSym D ((m : ℤ) ^ 2) : ℤ) : ℝ) -
        T * m.totient / (2 * m)| ≤ 2 * m * (1 + Real.log (4 * m ^ 2)) := by
  have hdec := sum_filter_mod_four_eq_zero_or_one T (m ^ 2)
  simp only [Nat.cast_pow] at hdec
  rw [hdec, Int.cast_add]
  have hB := abs_two_mul_sum_mod_four_eq_one_sq_sub_le hm T
  have hφ : (m.totient : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
  have hL := half_le_log_four_mul_sq hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  set B := ((∑ D ∈ {D ∈ Icc 1 T | D % 4 = 1}, kroneckerSym D ((m : ℤ) ^ 2) : ℤ) : ℝ)
  rcases Nat.even_or_odd m with he | ho
  · -- for even `m`, only `D ≡ 1 (mod 4)` contributes, and `φ(2m) = 2 φ(m)`
    have h2 : (2 : ℤ) ∣ (m : ℤ) ^ 2 :=
      dvd_pow (by exact_mod_cast even_iff_two_dvd.mp he) two_ne_zero
    rw [sum_eq_zero fun E _ ↦
        kroneckerSym_eq_zero_of_two_dvd (dvd_mul_of_dvd_left (by norm_num) _) h2,
      Int.cast_zero, zero_add]
    rw [Nat.totient_mul_of_dvd (even_iff_two_dvd.mp he)] at hB
    push_cast at hB
    have : |2 * B - T * (2 * m.totient) / (2 * m)| = 2 * |B - T * m.totient / (2 * m)| := by
      rw [← abs_two, ← abs_mul]; congr 1; ring
    rw [this] at hB
    nlinarith
  · -- for odd `m`, both classes contribute `T φ(m) / (4 m)`, and `φ(2m) = φ(m)`
    have hA := abs_sum_four_mul_kroneckerSym_sq_sub_le ho T
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr ho), Nat.totient_two, one_mul] at hB
    push_cast at hB
    have : |2 * B - T * m.totient / (2 * m)| = 2 * |B - T * m.totient / (4 * m)| := by
      rw [← abs_two, ← abs_mul]; congr 1; field_simp; ring
    rw [this] at hB
    calc _ = |(((∑ E ∈ Icc 1 (T / 4), kroneckerSym (4 * E) ((m : ℤ) ^ 2) : ℤ) : ℝ) -
          T / 4 * m.totient / m) + (B - T * m.totient / (4 * m))| := by
            congr 1; field_simp; ring
      _ ≤ _ := (abs_add_le _ _).trans (by nlinarith)



private theorem abs_tsum_totient_div_cube_sub_le (M : ℕ) :
    |∑' m : ℕ, (m.totient : ℝ) / m ^ 3 - ∑ m ∈ Icc 1 M, (m.totient : ℝ) / m ^ 3| ≤ 2 / (M + 1) := by
  have hs := summable_totient_div_cube
  have hrange : ∑ m ∈ Icc 1 M, (m.totient : ℝ) / m ^ 3 =
      ∑ m ∈ range (M + 1), (m.totient : ℝ) / m ^ 3 := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos M), Nat.succ_eq_add_one,
      Ico_add_one_right_eq_Icc]
    simp
  rw [hrange, ← hs.sum_add_tsum_nat_add (M + 1), add_sub_cancel_left,
    abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun n ↦ ?_
  calc ∑ i ∈ range n, ((i + (M + 1)).totient : ℝ) / ((i + (M + 1) : ℕ) : ℝ) ^ 3
      ≤ ∑ i ∈ range n, (((i + (M + 1) : ℕ) : ℝ) ^ 2)⁻¹ :=
        sum_le_sum fun i _ ↦ by
          have : (((i + (M + 1)).totient : ℕ) : ℝ) ≤ ((i + (M + 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.totient_le _
          rw [div_le_iff₀ (by positivity)]
          calc _ ≤ ((i + (M + 1) : ℕ) : ℝ) := this
            _ = _ := by field_simp
    _ = ∑ k ∈ (range n).map (addRightEmbedding (M + 1)), ((k : ℝ) ^ 2)⁻¹ := by
        rw [sum_map]; rfl
    _ ≤ 2 / (M + 1) := sum_inv_sq_le_two_div_of_forall_lt fun k hk ↦ by
        obtain ⟨i, -, rfl⟩ := mem_map.mp hk
        simp only [addRightEmbedding_apply]
        omega


private theorem log_four_mul_le {k : ℝ} (hk : 1 ≤ k) {N : ℕ} (hkN : k ≤ N) :
    Real.log (4 * k) ≤ Real.log (4 * N) :=
  Real.log_le_log (by positivity) (by linarith)

/-- The square terms `n = m²` of the averaged truncated series. -/
private theorem abs_sum_isSquare_div_sub_le (N T : ℕ) :
    |∑ n ∈ {n ∈ Icc 1 N | IsSquare n},
        ((∑ D ∈ {D ∈ Icc 1 T | D % 4 = 0 ∨ D % 4 = 1}, kroneckerSym D n : ℤ) : ℝ) / n -
      T / 2 * ∑ m ∈ Icc 1 (Nat.sqrt N), (m.totient : ℝ) / m ^ 3| ≤
      ∑ n ∈ {n ∈ Icc 1 N | IsSquare n}, 3 * (1 + Real.log (4 * N)) * (Real.sqrt n)⁻¹ := by
  rw [Nat.sum_Icc_filter_isSquare_eq, Nat.sum_Icc_filter_isSquare_eq, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ ?_)
  obtain ⟨hm1, hmN⟩ := mem_Icc.mp hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmN' : (m : ℝ) ^ 2 ≤ N := by exact_mod_cast Nat.le_sqrt'.mp hmN
  have h := abs_sum_kroneckerSym_sq_sub_le (by omega : m ≠ 0) T
  have hl := log_four_mul_le (k := (m : ℝ) ^ 2) (by nlinarith) hmN'
  have hL : 0 ≤ 1 + Real.log (4 * N) := by
    have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ 4 * N); linarith
  set S := ((∑ D ∈ {D ∈ Icc 1 T | D % 4 = 0 ∨ D % 4 = 1}, kroneckerSym D ((m : ℤ) ^ 2) : ℤ) : ℝ)
  simp only [Nat.cast_pow, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ m)]
  have heq : S / m ^ 2 - T / 2 * (m.totient / m ^ 3) =
      (S - T * m.totient / (2 * m)) / m ^ 2 := by
    field_simp
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < m ^ 2), div_le_iff₀ (by positivity)]
  calc _ ≤ 2 * m * (1 + Real.log (4 * m ^ 2)) := h
    _ ≤ 2 * m * (1 + Real.log (4 * N)) := by gcongr
    _ ≤ 3 * m * (1 + Real.log (4 * N)) := by nlinarith
    _ = _ := by field_simp

/-- The nonsquare terms of the averaged truncated series. -/
private theorem abs_sum_not_isSquare_div_le (N T : ℕ) :
    |∑ n ∈ {n ∈ Icc 1 N | ¬ IsSquare n},
        ((∑ D ∈ {D ∈ Icc 1 T | D % 4 = 0 ∨ D % 4 = 1}, kroneckerSym D n : ℤ) : ℝ) / n| ≤
      ∑ n ∈ {n ∈ Icc 1 N | ¬ IsSquare n}, 3 * (1 + Real.log (4 * N)) * (Real.sqrt n)⁻¹ := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn ↦ ?_)
  obtain ⟨hnI, hns⟩ := mem_filter.mp hn
  obtain ⟨hn1, hnN⟩ := mem_Icc.mp hnI
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have h := abs_sum_kroneckerSym_le_of_not_isSquare hns T
  have hl := log_four_mul_le hn' hnN'
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < n), div_le_iff₀ (by linarith)]
  calc _ ≤ 3 * Real.sqrt n * (1 + Real.log (4 * n)) := h
    _ ≤ 3 * Real.sqrt n * (1 + Real.log (4 * N)) := by gcongr
    _ = _ := by
      have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
      field_simp
      linear_combination (1 + Real.log (4 * N)) * hsn

/-- The truncated Dirichlet series averaged over all positive discriminants: only the square
`n = m²` contribute a main term. -/
private theorem abs_sum_Icc_sum_kroneckerSym_div_sub_le (N T : ℕ) :
    |∑ n ∈ Icc 1 N,
        ((∑ D ∈ {D ∈ Icc 1 T | D % 4 = 0 ∨ D % 4 = 1}, kroneckerSym D n : ℤ) : ℝ) / n -
      T / 2 * ∑ m ∈ Icc 1 (Nat.sqrt N), (m.totient : ℝ) / m ^ 3| ≤
      6 * Real.sqrt N * (1 + Real.log (4 * N)) := by
  rw [← sum_filter_add_sum_filter_not (Icc 1 N) IsSquare, add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sum_isSquare_div_sub_le N T)
    (abs_sum_not_isSquare_div_le N T)).trans ?_)
  rw [sum_filter_add_sum_filter_not, ← mul_sum]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hL : 0 ≤ 1 + Real.log (4 * N) := by
    have := Real.log_nonneg (by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith : (1 : ℝ) ≤ 4 * N)
    linarith
  calc _ ≤ 3 * (1 + Real.log (4 * N)) * (2 * Real.sqrt N) := by
        gcongr
        exact Real.sum_Icc_inv_sqrt_le N
    _ = _ := by ring

open DirichletCharacter in
/-- `L(s, χ_D)` for the Kronecker character `χ_D = (D / ·)` of a discriminant `D ≡ 0, 1 (mod 4)`,
`D ≠ 0`, and `0` for every other integer `D`. -/
noncomputable def kroneckerLFunction (D : ℤ) (s : ℂ) : ℂ :=
  if h : (D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) ∧ D ≠ 0 then
    have : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr h.2⟩
    LFunction (kroneckerChar ℂ D h.1 h.2) s
  else 0

open DirichletCharacter in
/-- At a discriminant `D ≡ 0, 1 (mod 4)`, `D ≠ 0`, `kroneckerLFunction D` is the `L`-function of
the Kronecker character `χ_D`. -/
theorem kroneckerLFunction_eq {D : ℤ} [NeZero D.natAbs] (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4])
    (hD₀ : D ≠ 0) (s : ℂ) : kroneckerLFunction D s = LFunction (kroneckerChar ℂ D hD hD₀) s :=
  dite_eq_left ⟨hD, hD₀⟩

/-- Away from the discriminants, `kroneckerLFunction D` vanishes. -/
theorem kroneckerLFunction_of_not {D : ℤ} (h : ¬ ((D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) ∧ D ≠ 0))
    (s : ℂ) : kroneckerLFunction D s = 0 :=
  dite_eq_right h

private theorem norm_kroneckerLFunction_one_sub_sum_le {T D : ℕ}
    (hD : D ∈ {D ∈ Icc 1 T | (D % 4 = 0 ∨ D % 4 = 1) ∧ ¬ IsSquare D}) :
    ‖kroneckerLFunction D 1 - ((∑ n ∈ Icc 1 T, (kroneckerSym D n : ℝ) / n : ℝ) : ℂ)‖ ≤
      2 * (Real.sqrt T * (1 + Real.log T)) / (T + 1) := by
  obtain ⟨hDI, h4, hsq⟩ := mem_filter.mp hD
  obtain ⟨hD1, hDT⟩ := mem_Icc.mp hDI
  have hDZ : (D : ℤ) ≡ 0 [ZMOD 4] ∨ (D : ℤ) ≡ 1 [ZMOD 4] := by
    simp only [Int.ModEq]; omega
  have hD0 : (D : ℤ) ≠ 0 := by omega
  have : NeZero (D : ℤ).natAbs := ⟨by omega⟩
  have h := norm_LFunction_kroneckerChar_one_sub_sum_Icc_div_le hDZ hD0
    (Int.isSquare_natCast_iff.not.mpr hsq) T
  simp only [kroneckerChar_natCast hDZ hD0, Int.natAbs_natCast] at h
  rw [kroneckerLFunction_eq hDZ hD0]
  push_cast
  refine h.trans ?_
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hDT' : (D : ℝ) ≤ T := by exact_mod_cast hDT
  have := Real.log_nonneg hD1'
  gcongr

/-- Truncating each `L(1, χ_D)` at `T` costs `O(√T log T)` in total. -/
private theorem norm_sum_kroneckerLFunction_one_sub_sum_le (T : ℕ) :
    ‖∑ D ∈ {D ∈ Icc 1 T | (D % 4 = 0 ∨ D % 4 = 1) ∧ ¬ IsSquare D},
        (kroneckerLFunction D 1 - ((∑ n ∈ Icc 1 T, (kroneckerSym D n : ℝ) / n : ℝ) : ℂ))‖ ≤
      2 * Real.sqrt T * (1 + Real.log T) := by
  refine (norm_sum_le _ _).trans ?_
  have hlog : 0 ≤ 1 + Real.log T := by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · have := Real.log_nonneg (by exact_mod_cast hT : (1 : ℝ) ≤ T); linarith
  calc _ ≤ ∑ D ∈ {D ∈ Icc 1 T | (D % 4 = 0 ∨ D % 4 = 1) ∧ ¬ IsSquare D},
        2 * (Real.sqrt T * (1 + Real.log T)) / (T + 1) :=
        sum_le_sum fun D hD ↦ norm_kroneckerLFunction_one_sub_sum_le hD
    _ ≤ T * (2 * (Real.sqrt T * (1 + Real.log T)) / (T + 1)) := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (card_le_card (filter_subset _ _)).trans (by simp)
    _ ≤ _ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg (Real.sqrt_nonneg (T : ℝ)) hlog]

/-- Each truncated series `∑_{n ≤ T} (D / n) / n` is at most `1 + log T` in absolute value, so
the square discriminants `D ≤ T` contribute at most `√T (1 + log T)`. -/
private theorem abs_sum_isSquare_sum_kroneckerSym_div_le (T : ℕ) :
    |∑ D ∈ {D ∈ Icc 1 T | (D % 4 = 0 ∨ D % 4 = 1) ∧ IsSquare D},
        ∑ n ∈ Icc 1 T, (kroneckerSym D n : ℝ) / n| ≤ Real.sqrt T * (1 + Real.log T) := by
  have ha : ∀ D : ℕ, |∑ n ∈ Icc 1 T, (kroneckerSym D n : ℝ) / n| ≤ 1 + Real.log T := fun D ↦ by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ n ∈ Icc 1 T, ((n : ℝ))⁻¹ := sum_le_sum fun n _ ↦ by
          rw [abs_div, Nat.abs_cast, div_eq_mul_inv]
          refine mul_le_of_le_one_left (by positivity) ?_
          rcases kroneckerSym_trichotomy D n with h | h | h <;> simp [h]
      _ ≤ 1 + Real.log T := by
          have := harmonic_le_one_add_log T
          rw [harmonic_eq_sum_Icc] at this
          push_cast at this
          exact this
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun D _ ↦ ha D).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans (ha 0))
  calc (#{D ∈ Icc 1 T | (D % 4 = 0 ∨ D % 4 = 1) ∧ IsSquare D} : ℝ) ≤ Nat.sqrt T := by
        rw [← Nat.card_Icc_filter_isSquare]
        exact_mod_cast card_le_card fun D hD ↦ by
          simp only [mem_filter] at hD ⊢
          exact ⟨hD.1, hD.2.2⟩
    _ ≤ Real.sqrt T := Real.nat_sqrt_le_real_sqrt

/-- Truncating the diagonal series `∑ φ(m) / m³` at `⌊√T⌋` costs at most `√T` after
multiplication by `T / 2`. -/
private theorem abs_mul_sum_totient_div_cube_sub_le (T : ℕ) :
    |T / 2 * ∑ m ∈ Icc 1 (Nat.sqrt T), (m.totient : ℝ) / m ^ 3 -
      (∑' m : ℕ, (m.totient : ℝ) / m ^ 3) / 2 * T| ≤ Real.sqrt T := by
  have ht := abs_tsum_totient_div_cube_sub_le (Nat.sqrt T)
  have hlt := Real.real_sqrt_lt_nat_sqrt_succ (a := T)
  have hM : (0 : ℝ) < Nat.sqrt T + 1 := by positivity
  rw [← neg_sub, abs_neg, ← mul_comm (T : ℝ), mul_div_assoc', div_mul_eq_mul_div,
    ← sub_div, ← mul_sub, abs_div, abs_mul, abs_two, Nat.abs_cast]
  calc _ ≤ (T : ℝ) * (2 / (Nat.sqrt T + 1)) / 2 := by gcongr
    _ = (T : ℝ) / (Nat.sqrt T + 1) := by field_simp
    _ ≤ Real.sqrt T := by
        rw [div_le_iff₀ hM]
        have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) T)
        have := mul_le_mul_of_nonneg_left hlt.le (Real.sqrt_nonneg (T : ℝ))
        linarith

/-- **The mean value of `L(1, χ_D)` over all quadratic orders.** Summed over the nonsquare
discriminants `0 < D ≤ T`, `D ≡ 0, 1 (mod 4)`, the values `L(1, χ_D)` of the possibly imprimitive
Kronecker characters `χ_D = (D / ·)` are `ζ(2) / (2 ζ(3)) · T + O(√T log T)`, with an error of at
most `22 √T (1 + log T)`. -/
theorem norm_sum_kroneckerLFunction_one_sub_le (T : ℕ) :
    ‖∑ D ∈ {D ∈ Icc 1 T | (D % 4 = 0 ∨ D % 4 = 1) ∧ ¬ IsSquare D}, kroneckerLFunction D 1 -
        riemannZeta 2 / (2 * riemannZeta 3) * T‖ ≤ 22 * Real.sqrt T * (1 + Real.log T) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  set Q := {D ∈ Icc 1 T | D % 4 = 0 ∨ D % 4 = 1}
  set a : ℕ → ℝ := fun D ↦ ∑ n ∈ Icc 1 T, (kroneckerSym D n : ℝ) / n
  set c : ℝ := ∑' m : ℕ, (m.totient : ℝ) / m ^ 3
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hζ : riemannZeta 2 / (2 * riemannZeta 3) * T = ((c / 2 * T : ℝ) : ℂ) := by
    have hc : (c : ℂ) = riemannZeta 2 / riemannZeta 3 := ofReal_tsum_totient_div_cube
    push_cast
    rw [hc]
    ring
  -- the sum over all discriminants, of which the squares are a small part
  have hsplit := sum_filter_add_sum_filter_not Q IsSquare a
  simp only [Q, filter_filter] at hsplit
  have h3 : ∑ D ∈ Q, a D = ∑ n ∈ Icc 1 T, ((∑ D ∈ Q, kroneckerSym D n : ℤ) : ℝ) / n := by
    simp only [a]
    rw [sum_comm]
    push_cast
    simp_rw [sum_div]
  have hlog4 : Real.log (4 * T) ≤ 2 + Real.log T := by
    rw [Real.log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    push_cast
    linarith
  have h6 : |∑ D ∈ {D ∈ Icc 1 T | (D % 4 = 0 ∨ D % 4 = 1) ∧ ¬ IsSquare D}, a D - c / 2 * T| ≤
      Real.sqrt T * (1 + Real.log T) + (6 * Real.sqrt T * (1 + Real.log (4 * T)) +
        Real.sqrt T) := by
    rw [show ∑ D ∈ {D ∈ Icc 1 T | (D % 4 = 0 ∨ D % 4 = 1) ∧ ¬ IsSquare D}, a D - c / 2 * T =
      -(∑ D ∈ {D ∈ Icc 1 T | (D % 4 = 0 ∨ D % 4 = 1) ∧ IsSquare D}, a D) +
        ((∑ D ∈ Q, a D - T / 2 * ∑ m ∈ Icc 1 (Nat.sqrt T), (m.totient : ℝ) / m ^ 3) +
          (T / 2 * ∑ m ∈ Icc 1 (Nat.sqrt T), (m.totient : ℝ) / m ^ 3 - c / 2 * T)) by
      rw [← hsplit]; ring, h3]
    exact (abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le
      (abs_sum_isSquare_sum_kroneckerSym_div_le T)) ((abs_add_le _ _).trans
        (add_le_add (abs_sum_Icc_sum_kroneckerSym_div_sub_le T T)
          (abs_mul_sum_totient_div_cube_sub_le T))))
  rw [hζ]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((∑ D ∈ {D ∈ Icc 1 T | (D % 4 = 0 ∨ D % 4 = 1) ∧ ¬ IsSquare D}, a D : ℝ) : ℂ) _).trans ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_sum,
    ← sum_sub_distrib]
  have h1 : ‖∑ D ∈ {D ∈ Icc 1 T | (D % 4 = 0 ∨ D % 4 = 1) ∧ ¬ IsSquare D},
      (kroneckerLFunction D 1 - (a D : ℂ))‖ ≤ 2 * Real.sqrt T * (1 + Real.log T) :=
    norm_sum_kroneckerLFunction_one_sub_sum_le T
  have := add_le_add h1 h6
  have := mul_le_mul_of_nonneg_left hlog4 (Real.sqrt_nonneg (T : ℝ))
  nlinarith [mul_nonneg (Real.sqrt_nonneg (T : ℝ)) hlogT]

end TauCeti
