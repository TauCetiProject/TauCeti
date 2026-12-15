/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind.Basic
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.Analysis.SpecialFunctions.Legendre.GeneratingFunction
import TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind.Nat
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# Legendre functions of the second kind of integer degree

For `n : ℕ` the Legendre function of the second kind `Qₙ` on `(1, ∞)` (`Complex.legendreQ`,
Heine's integral) is `Qₙ(x) = Pₙ(x) Q₀(x) - W_{n-1}(x)`, where `Q₀(x) = ½ log((x + 1)/(x - 1))`
and `W_{n-1}` is the polynomial of degree `n - 1` (DLMF 14.7.3)
`W_{n-1}(x) = ∑_{k=0}^{⌊(n-1)/2⌋} (2n - 4k - 1)/((2k + 1)(n - k)) P_{n-2k-1}(x)`,
`W_{-1} = 0`. This is the analogue on `(1, ∞)` of DLMF 14.7.2 for the Ferrers function.

The polynomial `W_{n-1}` is defined over any field of characteristic zero (`TauCeti.legendreW`),
so that it serves both the complex identity here and real forms such as the Ferrers one.

The proof: `W_{n-1}` satisfies Bonnet's recurrence
`(n + 2) W_{n+1} = (2n + 3) x W_n - (n + 1) W_{n-1}` with `W_{-1} = 0`, `W_0 = 1`; so does
`Pₙ Q₀ - Qₙ`, by the recurrences of `Pₙ` and `Qₙ` and the initial values `Q₀` and
`Q₁ = x Q₀ - 1`. For the recurrence, `W_{n-1}` is rewritten as a sum over all `j < n`,
`W_{n-1} = ∑_{j<n} (1 - (-1)^{n-j}) (2j + 1)/((n - j)(n + j + 1)) Pⱼ`, and the coefficients of
the `Pⱼ` are compared using `(2j + 1) x Pⱼ = (j + 1) P_{j+1} + j P_{j-1}`.

## Main definitions

* `TauCeti.legendreW n z`: the polynomial `W_{n-1}(z)` of DLMF 14.7.3, evaluated at `z` in a
  field `K` of characteristic zero.

## Main results

* `TauCeti.legendreW_eq_sum_range`: `W_{n-1}` as a sum over all `j < n`.
* `TauCeti.legendreW_succ_succ`: Bonnet's recurrence for `W`.
* `Complex.legendreQ_nat_eq`: `Qₙ(x) = Pₙ(x) Q₀(x) - W_{n-1}(x)` for `x > 1`.

## References

* NIST Digital Library of Mathematical Functions, 14.7.2–14.7.3, <https://dlmf.nist.gov/14.7>.
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., 1927, §15·31, p. 317.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (7.9.1)–(7.9.3), p. 185.
-/

public section

noncomputable section

open Polynomial Finset

namespace TauCeti

variable {K : Type*} [Field K]

/-- The polynomial `W_{n-1}(z) = ∑_{k=0}^{⌊(n-1)/2⌋} (2n - 4k - 1)/((2k + 1)(n - k)) P_{n-2k-1}(z)`
of DLMF 14.7.3 (with `W_{-1} = 0` for `n = 0`), so that `Qₙ = Pₙ Q₀ - W_{n-1}`, evaluated at `z`
in a field `K` of characteristic zero. Here `Pₘ(z)` is the Legendre polynomial, written as
Mathlib's shifted Legendre polynomial `shiftedLegendre m` evaluated at `(1 - z)/2`. -/
def legendreW (n : ℕ) (z : K) : K :=
  ∑ k ∈ range ((n + 1) / 2), (2 * n - 4 * k - 1 : K) / ((2 * k + 1) * (n - k)) *
    ((shiftedLegendre (n - 2 * k - 1)).map (Int.castRingHom K)).eval ((1 - z) / 2)

theorem legendreW_def (n : ℕ) (z : K) :
    legendreW n z = ∑ k ∈ range ((n + 1) / 2), (2 * n - 4 * k - 1 : K) / ((2 * k + 1) * (n - k)) *
      ((shiftedLegendre (n - 2 * k - 1)).map (Int.castRingHom K)).eval ((1 - z) / 2) := (rfl)

/-- `W_{-1} = 0`. -/
@[simp]
theorem legendreW_zero (z : K) : legendreW 0 z = 0 := by
  simp [legendreW_def]

/-- `W₀ = 1`. -/
@[simp]
theorem legendreW_one (z : K) : legendreW 1 z = 1 := by
  norm_num [legendreW_def, shiftedLegendre_zero]

/-- `W_{n-1}` as a sum over all `j < n`: the terms with `n - j` even vanish, and for `n - j` odd
the coefficient of `Pⱼ` is `2 (2j + 1)/((n - j)(n + j + 1))`. -/
theorem legendreW_eq_sum_range [CharZero K] (n : ℕ) (z : K) :
    legendreW n z = ∑ j ∈ range n, (1 - (-1) ^ (n - j)) * (2 * j + 1) / ((n - j) * (n + j + 1)) *
      ((shiftedLegendre j).map (Int.castRingHom K)).eval ((1 - z) / 2) := by
  -- only the `j = n - 2k - 1` with `n - j` odd contribute
  rw [legendreW_def]
  conv_rhs => rw [← sum_filter_of_ne (p := fun j => Odd (n - j)) fun j _ hj => by
    contrapose! hj
    rw [hj.neg_one_pow, sub_self, zero_mul, zero_div, zero_mul]]
  · refine sum_nbij' (fun k => n - 2 * k - 1) (fun j => (n - 1 - j) / 2) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_filter, mem_range, Nat.odd_iff] at hk ⊢
      omega
    · intro j hj
      simp only [mem_filter, mem_range, Nat.odd_iff] at hj ⊢
      omega
    · intro k hk
      simp only [mem_range] at hk
      omega
    · intro j hj
      simp only [mem_filter, mem_range, Nat.odd_iff] at hj
      omega
    · intro k hk
      simp only [mem_range] at hk
      have hkn : 2 * k + 1 ≤ n := by omega
      -- the index `j = n - (2k + 1)`, with `n - j = 2k + 1` odd and `n + j + 1 = 2 (n - k)`
      have hj : n - 2 * k - 1 = n - (2 * k + 1) := by omega
      have hnj : n - (n - (2 * k + 1)) = 2 * k + 1 := by omega
      rw [hj, hnj, (odd_two_mul_add_one k).neg_one_pow]
      push_cast [hkn]
      have hd : ((n : K) - (n - (2 * k + 1))) * (n + (n - (2 * k + 1)) + 1) =
          (2 * k + 1) * (2 * (n - k)) := by ring
      have h1 : (2 * k + 1 : K) ≠ 0 := by norm_cast
      have h2 : (n - k : K) ≠ 0 := by rw [sub_ne_zero]; norm_cast; omega
      rw [hd]
      field_simp
      ring

/-- The coefficient `cₘ(j) = (1 - (-1)^{m-j})/((m - j)(m + j + 1))` of `(2j + 1) Pⱼ` in
`W_{m-1} = ∑_{j<m} cₘ(j) (2j + 1) Pⱼ`. -/
private def legendreWCoeff (m j : ℕ) : K := (1 - (-1) ^ (m - j)) / ((m - j) * (m + j + 1))

/-- `cₘ(j) = 0` when the truncated difference `m - j` is even, in particular for `m ≤ j`. -/
private theorem legendreWCoeff_of_even {m j : ℕ} (h : Even (m - j)) :
    legendreWCoeff (K := K) m j = 0 := by
  rw [legendreWCoeff, h.neg_one_pow, sub_self, zero_div]

/-- `cₘ(j) = 2/(r (2j + r + 1))` when `m - j = r` is odd. -/
private theorem legendreWCoeff_of_odd {m j r : ℕ} (hm : m = j + r) (hr : Odd r) :
    legendreWCoeff m j = 2 / ((r * (2 * j + r + 1) : ℕ) : K) := by
  subst hm
  rw [legendreWCoeff, Nat.add_sub_cancel_left, hr.neg_one_pow]
  push_cast
  ring

/-- `W_{m-1} = ∑_{j<N} cₘ(j) (2j + 1) Pⱼ` for every `N ≥ m`: the terms with `j ≥ m` vanish. -/
private theorem legendreW_eq_sum_legendreWCoeff [CharZero K] {m N : ℕ} (hm : m ≤ N) (z : K) :
    legendreW m z = ∑ j ∈ range N, legendreWCoeff m j * (2 * j + 1) *
      ((shiftedLegendre j).map (Int.castRingHom K)).eval ((1 - z) / 2) := by
  rw [legendreW_eq_sum_range]
  refine sum_subset_zero_on_sdiff (range_subset_range.2 hm) (fun j hj => ?_) (fun j _ => ?_)
  · simp only [mem_sdiff, mem_range, not_lt] at hj
    simp [legendreWCoeff_of_even, Nat.sub_eq_zero_of_le hj.2]
  · rw [legendreWCoeff]
    ring

/-- The coefficients `cₙ(j)` of `W_{n-1} = ∑_{j<n} cₙ(j) (2j + 1) Pⱼ` satisfy the recurrence
matching Bonnet's recurrence under `(2j + 1) z Pⱼ = (j + 1) P_{j+1} + j P_{j-1}`. -/
private theorem legendreWCoeff_rec [CharZero K] (n i : ℕ) :
    ((n : K) + 2) * (legendreWCoeff (n + 2) i * (2 * i + 1)) =
      (2 * n + 3) * (legendreWCoeff (n + 1) (i - 1) * i +
          legendreWCoeff (n + 1) (i + 1) * (i + 1)) -
        ((n : K) + 1) * (legendreWCoeff n i * (2 * i + 1)) := by
  have he (m j : ℕ) (h : (m - j) % 2 = 0) : legendreWCoeff (K := K) m j = 0 :=
    legendreWCoeff_of_even (Nat.even_iff.2 h)
  have hc1 (m j r : ℕ) (hm : m = j + r) (hr : r % 2 = 1) :
      legendreWCoeff m j = 2 / ((r * (2 * j + r + 1) : ℕ) : K) :=
    legendreWCoeff_of_odd hm (Nat.odd_iff.2 hr)
  obtain hge | hi | hi | hlt : n + 2 ≤ i ∨ i = n + 1 ∨ i = n ∨ i < n := by omega
  · rw [he _ _ (by omega), he _ _ (by omega), he _ _ (by omega), he _ _ (by omega)]
    simp
  · subst i
    rw [Nat.add_sub_cancel, hc1 (n + 2) (n + 1) 1 (by omega) rfl, hc1 (n + 1) n 1 (by omega) rfl,
      he _ _ (by omega), he _ _ (by omega)]
    field_simp
    push_cast
    ring
  · subst i
    rw [he _ _ (by omega), he (n + 1) (n + 1) (by omega), he n n (by omega)]
    rcases n with _ | m
    · simp
    · rw [he _ _ (by omega)]
      simp
  · obtain ⟨d, rfl⟩ : ∃ d, n = i + d + 1 := ⟨n - i - 1, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one d with hd | hd
    · rw [hc1 _ i (d + 3) (by omega) (by omega), hc1 _ (i + 1) (d + 1) (by omega) (by omega),
        hc1 _ i (d + 1) (by omega) (by omega)]
      rcases i with _ | i
      · field_simp
        push_cast
        ring
      · rw [Nat.add_sub_cancel, hc1 _ i (d + 3) (by omega) (by omega)]
        field_simp
        push_cast
        ring
    · rw [he _ _ (by omega), he (i + d + 1 + 1) (i + 1) (by omega), he (i + d + 1) i (by omega)]
      rcases i with _ | i
      · simp
      · rw [he (i + 1 + d + 1 + 1) (i + 1 - 1) (by omega)]
        simp

/-- **Bonnet's recurrence for `W`**: `(n + 2) W_{n+1} = (2n + 3) z W_n - (n + 1) W_{n-1}`. -/
theorem legendreW_succ_succ [CharZero K] (n : ℕ) (z : K) :
    ((n : K) + 2) * legendreW (n + 2) z =
      (2 * n + 3) * z * legendreW (n + 1) z - ((n : K) + 1) * legendreW n z := by
  set p : ℕ → K := fun j => ((shiftedLegendre j).map (Int.castRingHom K)).eval ((1 - z) / 2)
    with hp
  -- `(2j + 1) z Pⱼ = (j + 1) P_{j+1} + j P_{j-1}`
  have hz (j : ℕ) : (2 * j + 1) * z * p j = (j + 1) * p (j + 1) + j * p (j - 1) := by
    rcases j with _ | m
    · simp [hp, shiftedLegendre_zero, shiftedLegendre_one]
      ring
    · have h := shiftedLegendre_eval₂_succ_succ m ((1 - z) / 2)
      simp only [eval₂_eq_eval_map] at h
      simp only [hp, Nat.add_sub_cancel]
      push_cast
      linear_combination -h
  have hcm (k : ℕ) (hk : n + 1 ≤ k) : legendreWCoeff (K := K) (n + 1) k = 0 :=
    legendreWCoeff_of_even (by simp [Nat.sub_eq_zero_of_le hk])
  -- `z W_n` in terms of the `Pⱼ`, shifting the index in the two parts
  have hA : ∑ i ∈ range (n + 2), legendreWCoeff (n + 1) (i - 1) * i * p i =
      ∑ j ∈ range (n + 2), legendreWCoeff (n + 1) j * (j + 1) * p (j + 1) := by
    rw [sum_range_succ']
    conv_rhs => rw [sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_zero, mul_zero, zero_mul, add_zero,
      hcm (n + 1) le_rfl, Nat.cast_succ]
  have hB : ∑ j ∈ range (n + 2), legendreWCoeff (n + 1) j * j * p (j - 1) =
      ∑ i ∈ range (n + 2), legendreWCoeff (n + 1) (i + 1) * (i + 1) * p i := by
    rw [sum_range_succ']
    conv_rhs => rw [sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_zero, mul_zero, zero_mul, add_zero,
      hcm (n + 1 + 1) (by omega), Nat.cast_succ]
  have hzW : z * legendreW (n + 1) z = ∑ i ∈ range (n + 2),
      (legendreWCoeff (n + 1) (i - 1) * i + legendreWCoeff (n + 1) (i + 1) * (i + 1)) * p i := by
    simp only [add_mul, sum_add_distrib]
    rw [hA, ← hB, ← sum_add_distrib, legendreW_eq_sum_legendreWCoeff (Nat.le_succ (n + 1)),
      mul_sum]
    exact sum_congr rfl fun j _ => by linear_combination legendreWCoeff (n + 1) j * hz j
  rw [legendreW_eq_sum_legendreWCoeff le_rfl,
    legendreW_eq_sum_legendreWCoeff (Nat.le_add_right n 2), mul_assoc _ z, hzW, mul_sum, mul_sum,
    mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by linear_combination p i * legendreWCoeff_rec (K := K) n i

end TauCeti

namespace Complex

/-- **The second kind of integer degree** (DLMF 14.7.2 on `(1, ∞)`): for `x > 1`,
`Qₙ(x) = Pₙ(x) Q₀(x) - W_{n-1}(x)`. -/
theorem legendreQ_nat_eq (n : ℕ) {x : ℝ} (hx : 1 < x) :
    legendreQ n x = ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - (x : ℂ)) / 2) *
      legendreQ 0 x - TauCeti.legendreW n (x : ℂ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp only [Nat.cast_one, legendreQ_one hx, legP_one, TauCeti.legendreW_one]
    | n + 2, ih =>
      have h := add_two_mul_legendreQ_nat_add_two n hx
      have hP := legP_succ_succ n x
      have hW := TauCeti.legendreW_succ_succ n (x : ℂ)
      have h₀ := ih n (by omega)
      have h₁ := ih (n + 1) (by omega)
      have hn : (n : ℂ) + 2 ≠ 0 := by norm_cast
      refine mul_left_cancel₀ hn ?_
      linear_combination h + (2 * (n : ℂ) + 3) * x * h₁ - ((n : ℂ) + 1) * h₀ -
        legendreQ 0 x * hP + hW

end Complex
