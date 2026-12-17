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
# The polynomial `Wₙ` in the formula for the Legendre function `Q_{n+1}`

For `n : ℕ` the Legendre function of the second kind `Qₙ` on `(1, ∞)` (`Complex.legendreQ`,
Heine's integral) satisfies `Q_{n+1}(x) = P_{n+1}(x) Q₀(x) - Wₙ(x)`, where
`Q₀(x) = ½ log((x + 1)/(x - 1))` and `Wₙ` is the polynomial of degree `n` (DLMF 14.7.3)
`Wₙ(x) = ∑_{k=0}^{⌊n/2⌋} (2n - 4k + 1)/((2k + 1)(n - k + 1)) P_{n-2k}(x)`.
This is the analogue on `(1, ∞)` of DLMF 14.7.2 for the Ferrers function.

The polynomial `Wₙ` is defined over any field (`TauCeti.legendreW`), with its index as in DLMF, so
that it serves both the complex identity here and real forms such as the Ferrers one.

The proof: `Wₙ` satisfies Bonnet's recurrence `(n + 3) W_{n+2} = (2n + 5) x W_{n+1} - (n + 2) Wₙ`
with `W₀ = 1`, `W₁ = 3x/2`; so does `P_{n+1} Q₀ - Q_{n+1}`, by the recurrences of `Pₙ` and `Qₙ` and
the value `Q₁ = x Q₀ - 1`. For the recurrence, `Wₙ` is rewritten as a sum over all `j ≤ n`,
`Wₙ = ∑_{j≤n} (1 - (-1)^{n+1-j}) (2j + 1)/((n + 1 - j)(n + j + 2)) Pⱼ`, and the coefficients of
the `Pⱼ` are compared using `(2j + 1) x Pⱼ = (j + 1) P_{j+1} + j P_{j-1}`.

## Main definitions

* `TauCeti.legendreW n z`: the polynomial `Wₙ(z)` of DLMF 14.7.3, evaluated at `z` in a field `K`.

## Main results

* `TauCeti.legendreW_eq_sum_range`: `Wₙ` as a sum over all `j ≤ n`, in characteristic zero.
* `TauCeti.legendreW_succ_succ`: Bonnet's recurrence for `W`, in characteristic zero.
* `Complex.legendreQ_nat_add_one_eq_legP_mul_legendreQ_zero_sub_legendreW`:
  `Q_{n+1}(x) = P_{n+1}(x) Q₀(x) - Wₙ(x)` for `x > 1`.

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

/-- The polynomial `Wₙ(z) = ∑_{k=0}^{⌊n/2⌋} (2n - 4k + 1)/((2k + 1)(n - k + 1)) P_{n-2k}(z)` of
DLMF 14.7.3, for which `Q_{n+1} = P_{n+1} Q₀ - Wₙ`, evaluated at `z` in a field `K`; the formula is
the one of DLMF when `K` has characteristic zero. Here `Pₘ(z)` is the Legendre polynomial, written
as Mathlib's shifted Legendre polynomial `shiftedLegendre m` evaluated at `(1 - z)/2`. -/
def legendreW (n : ℕ) (z : K) : K :=
  ∑ k ∈ range (n / 2 + 1), (2 * n - 4 * k + 1 : K) / ((2 * k + 1) * (n - k + 1)) *
    ((shiftedLegendre (n - 2 * k)).map (Int.castRingHom K)).eval ((1 - z) / 2)

theorem legendreW_def (n : ℕ) (z : K) :
    legendreW n z = ∑ k ∈ range (n / 2 + 1), (2 * n - 4 * k + 1 : K) / ((2 * k + 1) * (n - k + 1)) *
      ((shiftedLegendre (n - 2 * k)).map (Int.castRingHom K)).eval ((1 - z) / 2) := (rfl)

/-- `W₀ = 1`. -/
@[simp]
theorem legendreW_zero (z : K) : legendreW 0 z = 1 := by
  simp [legendreW_def, shiftedLegendre_zero]

/-- `W₁(z) = 3z/2`. -/
@[simp]
theorem legendreW_one (z : K) : legendreW 1 z = 3 / 2 * z := by
  rcases eq_or_ne (2 : K) 0 with h2 | h2
  · conv_lhs => norm_num [legendreW_def]
    rw [h2]
    simp
  · conv_lhs => norm_num [legendreW_def, shiftedLegendre_one]
    field_simp
    ring

/-- `Wₙ` as a sum over all `j ≤ n`: the terms with `n + 1 - j` even vanish, and for `n + 1 - j` odd
the coefficient of `Pⱼ` is `2 (2j + 1)/((n + 1 - j)(n + j + 2))`. -/
theorem legendreW_eq_sum_range [CharZero K] (n : ℕ) (z : K) :
    legendreW n z = ∑ j ∈ range (n + 1),
      (1 - (-1) ^ (n + 1 - j)) * (2 * j + 1) / ((n + 1 - j) * (n + j + 2)) *
        ((shiftedLegendre j).map (Int.castRingHom K)).eval ((1 - z) / 2) := by
  -- only the `j = n - 2k` with `n + 1 - j` odd contribute
  rw [legendreW_def]
  conv_rhs => rw [← sum_filter_of_ne (p := fun j => Odd (n + 1 - j)) fun j _ hj => by
    contrapose! hj
    rw [hj.neg_one_pow, sub_self, zero_mul, zero_div, zero_mul]]
  · refine sum_nbij' (fun k => n - 2 * k) (fun j => (n - j) / 2) ?_ ?_ ?_ ?_ ?_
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
      have hkn : 2 * k ≤ n := by omega
      -- for `j = n - 2k`, `n + 1 - j = 2k + 1` is odd and `n + j + 2 = 2 (n - k + 1)`
      have hnj : n + 1 - (n - 2 * k) = 2 * k + 1 := by omega
      rw [hnj, (odd_two_mul_add_one k).neg_one_pow]
      push_cast [hkn]
      have hd : ((n : K) + 1 - (n - 2 * k)) * (n + (n - 2 * k) + 2) =
          (2 * k + 1) * (2 * (n - k + 1)) := by ring
      have h1 : (2 * k + 1 : K) ≠ 0 := by norm_cast
      have h2 : (n - k + 1 : K) ≠ 0 := by
        rw [← Nat.cast_sub (by omega : k ≤ n)]
        exact Nat.cast_add_one_ne_zero _
      rw [hd]
      field_simp
      ring

/-- The coefficient `cₙ(j) = (1 - (-1)^{n+1-j})/((n + 1 - j)(n + j + 2))` of `(2j + 1) Pⱼ` in
`Wₙ = ∑_{j≤n} cₙ(j) (2j + 1) Pⱼ`. -/
private def legendreWCoeff (n j : ℕ) : K :=
  (1 - (-1) ^ (n + 1 - j)) / ((n + 1 - j) * (n + j + 2))

/-- `cₙ(j) = 0` when the truncated difference `n + 1 - j` is even, in particular for `n < j`. -/
private theorem legendreWCoeff_of_even {n j : ℕ} (h : Even (n + 1 - j)) :
    legendreWCoeff (K := K) n j = 0 := by
  rw [legendreWCoeff, h.neg_one_pow, sub_self, zero_div]

/-- `cₙ(j) = 2/(r (2j + r + 1))` when `n + 1 - j = r` is odd. -/
private theorem legendreWCoeff_of_odd {n j r : ℕ} (hn : n + 1 = j + r) (hr : Odd r) :
    legendreWCoeff n j = 2 / ((r * (2 * j + r + 1) : ℕ) : K) := by
  have hn' : (n : K) + 1 = j + r := by exact_mod_cast congrArg (Nat.cast : ℕ → K) hn
  have h1 : (n : K) + 1 - j = r := by rw [hn', add_sub_cancel_left]
  have h2 : (n : K) + j + 2 = 2 * j + r + 1 := by linear_combination hn'
  rw [legendreWCoeff, hn, Nat.add_sub_cancel_left, hr.neg_one_pow, h1, h2, sub_neg_eq_add,
    one_add_one_eq_two]
  push_cast
  ring

/-- `Wₙ = ∑_{j<N} cₙ(j) (2j + 1) Pⱼ` for every `N > n`: the terms with `j > n` vanish. -/
private theorem legendreW_eq_sum_legendreWCoeff [CharZero K] {n N : ℕ} (hn : n < N) (z : K) :
    legendreW n z = ∑ j ∈ range N, legendreWCoeff n j * (2 * j + 1) *
      ((shiftedLegendre j).map (Int.castRingHom K)).eval ((1 - z) / 2) := by
  rw [legendreW_eq_sum_range]
  refine sum_subset_zero_on_sdiff (range_subset_range.2 hn) (fun j hj => ?_) (fun j _ => ?_)
  · simp only [mem_sdiff, mem_range, not_lt] at hj
    simp [legendreWCoeff_of_even, Nat.sub_eq_zero_of_le hj.2]
  · rw [legendreWCoeff]
    ring

/-- The coefficients `cₙ(j)` of `Wₙ = ∑_{j≤n} cₙ(j) (2j + 1) Pⱼ` satisfy the recurrence
matching Bonnet's recurrence under `(2j + 1) z Pⱼ = (j + 1) P_{j+1} + j P_{j-1}`. -/
private theorem legendreWCoeff_rec [CharZero K] (n i : ℕ) :
    ((n : K) + 3) * (legendreWCoeff (n + 2) i * (2 * i + 1)) =
      (2 * n + 5) * (legendreWCoeff (n + 1) (i - 1) * i +
          legendreWCoeff (n + 1) (i + 1) * (i + 1)) -
        ((n : K) + 2) * (legendreWCoeff n i * (2 * i + 1)) := by
  have he (m j : ℕ) (h : (m + 1 - j) % 2 = 0) : legendreWCoeff (K := K) m j = 0 :=
    legendreWCoeff_of_even (Nat.even_iff.2 h)
  have hc1 (m j r : ℕ) (hm : m + 1 = j + r) (hr : r % 2 = 1) :
      legendreWCoeff m j = 2 / ((r * (2 * j + r + 1) : ℕ) : K) :=
    legendreWCoeff_of_odd hm (Nat.odd_iff.2 hr)
  obtain hge | rfl | rfl | hlt : n + 3 ≤ i ∨ i = n + 2 ∨ i = n + 1 ∨ i ≤ n := by omega
  · rw [he _ _ (by omega), he _ _ (by omega), he _ _ (by omega), he _ _ (by omega)]
    simp
  · rw [Nat.add_succ_sub_one, hc1 (n + 2) (n + 2) 1 rfl rfl, hc1 (n + 1) (n + 1) 1 rfl rfl,
      he _ _ (by omega), he _ _ (by omega)]
    field_simp
    push_cast
    ring
  · rw [he _ _ (by omega), he _ _ (by omega), he _ _ (by omega), he _ _ (by omega)]
    simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt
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
    · rw [he (i + d + 2) i (by omega), he (i + d + 1) (i + 1) (by omega), he (i + d) i (by omega)]
      rcases i with _ | i
      · simp
      · rw [he _ (i + 1 - 1) (by omega)]
        simp

/-- **Bonnet's recurrence for `W`**: `(n + 3) W_{n+2} = (2n + 5) z W_{n+1} - (n + 2) Wₙ`. -/
theorem legendreW_succ_succ [CharZero K] (n : ℕ) (z : K) :
    ((n : K) + 3) * legendreW (n + 2) z =
      (2 * n + 5) * z * legendreW (n + 1) z - ((n : K) + 2) * legendreW n z := by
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
  have hcm (k : ℕ) (hk : n + 2 ≤ k) : legendreWCoeff (K := K) (n + 1) k = 0 :=
    legendreWCoeff_of_even (by simp [Nat.sub_eq_zero_of_le hk])
  -- `z W_{n+1}` in terms of the `Pⱼ`, shifting the index in the two parts
  have hA : ∑ i ∈ range (n + 3), legendreWCoeff (n + 1) (i - 1) * i * p i =
      ∑ j ∈ range (n + 3), legendreWCoeff (n + 1) j * (j + 1) * p (j + 1) := by
    rw [sum_range_succ']
    conv_rhs => rw [sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_zero, mul_zero, zero_mul, add_zero,
      hcm (n + 2) le_rfl, Nat.cast_succ]
  have hB : ∑ j ∈ range (n + 3), legendreWCoeff (n + 1) j * j * p (j - 1) =
      ∑ i ∈ range (n + 3), legendreWCoeff (n + 1) (i + 1) * (i + 1) * p i := by
    rw [sum_range_succ']
    conv_rhs => rw [sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_zero, mul_zero, zero_mul, add_zero,
      hcm (n + 2 + 1) (by omega), Nat.cast_succ]
  have hzW : z * legendreW (n + 1) z = ∑ i ∈ range (n + 3),
      (legendreWCoeff (n + 1) (i - 1) * i + legendreWCoeff (n + 1) (i + 1) * (i + 1)) * p i := by
    simp only [add_mul, sum_add_distrib]
    rw [hA, ← hB, ← sum_add_distrib,
      legendreW_eq_sum_legendreWCoeff (Nat.lt_add_of_pos_right two_pos), mul_sum]
    exact sum_congr rfl fun j _ => by linear_combination legendreWCoeff (n + 1) j * hz j
  rw [legendreW_eq_sum_legendreWCoeff (Nat.lt_succ_self (n + 2)),
    legendreW_eq_sum_legendreWCoeff (by omega : n < n + 3), mul_assoc _ z, hzW, mul_sum, mul_sum,
    mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by linear_combination p i * legendreWCoeff_rec (K := K) n i

end TauCeti

namespace Complex

/-- **The second kind of integer degree** (DLMF 14.7.2 on `(1, ∞)`): for `x > 1`,
`Q_{n+1}(x) = P_{n+1}(x) Q₀(x) - Wₙ(x)`. -/
theorem legendreQ_nat_add_one_eq_legP_mul_legendreQ_zero_sub_legendreW (n : ℕ) {x : ℝ}
    (hx : 1 < x) :
    legendreQ ((n + 1 : ℕ) : ℂ) x =
      ((shiftedLegendre (n + 1)).map (Int.castRingHom ℂ)).eval ((1 - (x : ℂ)) / 2) *
        legendreQ 0 x - TauCeti.legendreW n (x : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [zero_add, Nat.cast_one, legendreQ_one hx, legP_one, TauCeti.legendreW_zero]
  | one =>
    have h := add_two_mul_legendreQ_nat_add_two 0 hx
    have hP := legP_succ_succ 0 x
    simp only [zero_add, Nat.cast_zero, Nat.cast_one, legendreQ_one hx] at h
    simp only [zero_add, Nat.cast_zero, legP_zero, legP_one] at hP
    rw [one_add_one_eq_two, TauCeti.legendreW_one]
    linear_combination h / 2 - legendreQ 0 x * hP / 2
  | more n h₀ h₁ =>
    have h := add_two_mul_legendreQ_nat_add_two (n + 1) hx
    have hP := legP_succ_succ (n + 1) x
    have hW := TauCeti.legendreW_succ_succ n (x : ℂ)
    have hn : (n : ℂ) + 3 ≠ 0 := by norm_cast
    refine mul_left_cancel₀ hn ?_
    have hdeg : (n : ℂ) + 2 + 1 = n + 1 + 2 := by ring
    push_cast at h hP h₀ h₁ ⊢
    rw [hdeg]
    linear_combination h + (2 * (n : ℂ) + 5) * x * h₁ - ((n : ℂ) + 2) * h₀ -
      legendreQ 0 x * hP + hW

end Complex
