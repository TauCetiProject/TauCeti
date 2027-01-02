/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The truncated remainder mass of a sieve

For a Mathlib bounding sieve with sifting product `P`, approximate mass `X`, density `ν` and
remainders `R_d = A_d - ν(d) X`, the remainder mass below a real cutoff `D` is
`∑_{d ∣ P, d < D} |R_d|`, the sum over the positive divisors of `P` strictly below `D`. It is the
error term of a combinatorial sieve whose coefficients are bounded and supported on `d < D`, such
as Brun's sieve: for coefficients `c` with `|c(d)| ≤ L` the error `errSum c` is at most
`L · remainderMass D` (`BoundingSieve.errSum_le_mul_remainderMass`). Combined with Mathlib's
`BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius`, this bounds the sifted sum `S` above
by its main term plus `L · remainderMass D` for upper bound coefficients.

The cutoff is strict, every divisor including `d = 1` contributes once `D > 1`, and no
normalization `X = A_1` is assumed, so the remainder `R_1 = A_1 - X` is retained. Signed
cancellation between remainders plays no role.

## Main definitions

* `BoundingSieve.remainderMass s D`: the sum `∑_{d ∣ P, d < D} |R_d|`.

## Main results

* `BoundingSieve.remainderMass_nonneg`, `BoundingSieve.remainderMass_mono`: the remainder mass is
  nonnegative and monotone in the cutoff.
* `BoundingSieve.remainderMass_eq_zero_of_le_one`, `BoundingSieve.remainderMass_eq_zero_iff`:
  vanishing below `D ≤ 1` and exact characterization of vanishing via individual divisor remainders.
* `BoundingSieve.abs_rem_le_remainderMass`: each `|R_d|` with `d ∣ P` and `d < D` is at most the
  remainder mass.
* `BoundingSieve.remainderMass_le_mul`: remainders bounded by `c` below `D ≥ 0` have remainder
  mass at most `c · D`.
* `BoundingSieve.remainderMass_congr`: it depends only on the sifting product and the remainders
  at its divisors.
* `BoundingSieve.remainderMass_le_ceil_sub_one_mul` and
  `BoundingSieve.remainderMass_le_mul_of_abs_rem_le`: bounding the remainder mass from uniform
  bounds on individual divisor remainders below `D`.
* `BoundingSieve.errSum_le_mul_remainderMass`: coefficients `c` with `|c(d)| ≤ L` for `d < D` and
  `c(d) = 0` for `d ≥ D` have error `errSum c ≤ L · remainderMass D`.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, Chapter 12, §12.2: the remainder sum
  `R(x, y)` and the error estimate for Brun's coefficients.
-/

public section

open Finset

namespace BoundingSieve

variable (s : BoundingSieve) {D : ℝ}

/-- The remainder mass of a sieve below a real cutoff `D`: the sum `∑_{d ∣ P, d < D} |R_d|` of
the absolute remainders over the positive divisors of the sifting product strictly below `D`. -/
noncomputable def remainderMass (D : ℝ) : ℝ :=
  ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |s.rem d|

/-- The defining formula of `BoundingSieve.remainderMass`. -/
theorem remainderMass_def (D : ℝ) :
    s.remainderMass D =
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |s.rem d| :=
  (rfl)

/-- The remainder mass is nonnegative. -/
theorem remainderMass_nonneg (D : ℝ) : 0 ≤ s.remainderMass D :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The remainder mass is monotone in the cutoff. -/
theorem remainderMass_mono : Monotone s.remainderMass := fun _ _ hDE ↦
  sum_le_sum_of_subset_of_nonneg (fun d hd ↦ by
    obtain ⟨hd, hdD⟩ := mem_filter.1 hd
    exact mem_filter.2 ⟨hd, hdD.trans_le hDE⟩) fun _ _ _ ↦ abs_nonneg _

/-- The remainder mass vanishes below the cutoff one: every positive divisor is at least one. -/
theorem remainderMass_eq_zero_of_le_one (hD : D ≤ 1) : s.remainderMass D = 0 := by
  refine sum_eq_zero fun d hd ↦ ?_
  obtain ⟨hd, hdD⟩ := mem_filter.1 hd
  have h1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.pos_of_mem_divisors hd)
  linarith

/-- The remainder mass vanishes if and only if every divisor of the sifting product strictly
below the cutoff has zero remainder. -/
theorem remainderMass_eq_zero_iff (D : ℝ) :
    s.remainderMass D = 0 ↔ ∀ d, d ∣ s.prodPrimes → (d : ℝ) < D → s.rem d = 0 := by
  rw [remainderMass_def, sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp [Nat.mem_divisors, s.prodPrimes_ne_zero]

/-- Each absolute remainder at a divisor of the sifting product below the cutoff is at most the
remainder mass. -/
theorem abs_rem_le_remainderMass {d : ℕ} (hd : d ∣ s.prodPrimes) (hdD : (d : ℝ) < D) :
    |s.rem d| ≤ s.remainderMass D :=
  (remainderMass_def s D).symm ▸ single_le_sum (f := fun d ↦ |s.rem d|) (fun _ _ ↦ abs_nonneg _)
    (mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hd, s.prodPrimes_ne_zero⟩, hdD⟩)

/-- **The remainder mass of uniformly bounded remainders.** If `|R_d| ≤ c` at every divisor `d`
of the sifting product below a cutoff `D ≥ 0`, then the remainder mass below `D` is at most
`c · D`: at most `⌊D⌋` positive divisors lie below `D`. -/
theorem remainderMass_le_mul {c : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hrem : ∀ d, d ∣ s.prodPrimes → (d : ℝ) < D → |s.rem d| ≤ c) :
    s.remainderMass D ≤ c * D := by
  set T := s.prodPrimes.divisors.filter fun d : ℕ ↦ (d : ℝ) < D
  have hT : T ⊆ Icc 1 ⌊D⌋₊ := fun d hd ↦ by
    obtain ⟨hd, hdD⟩ := mem_filter.1 hd
    exact mem_Icc.2 ⟨Nat.pos_of_mem_divisors hd, Nat.le_floor hdD.le⟩
  have hcard : (#T : ℝ) ≤ D := by
    refine le_trans ?_ (Nat.floor_le hD)
    exact_mod_cast (card_le_card hT).trans (by simp)
  calc s.remainderMass D ≤ ∑ _d ∈ T, c := sum_le_sum fun d hd ↦ by
        obtain ⟨hd, hdD⟩ := mem_filter.1 hd
        exact hrem d (Nat.dvd_of_mem_divisors hd) hdD
    _ = c * #T := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ c * D := mul_le_mul_of_nonneg_left hcard hc

/-- The remainder mass depends only on the sifting product and the remainders at its divisors. -/
theorem remainderMass_congr {t : BoundingSieve} (hP : s.prodPrimes = t.prodPrimes)
    (hrem : ∀ d, d ∣ s.prodPrimes → s.rem d = t.rem d) (D : ℝ) :
    s.remainderMass D = t.remainderMass D := by
  rw [remainderMass_def, remainderMass_def, hP]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [hrem d (hP ▸ Nat.dvd_of_mem_divisors (mem_filter.1 hd).1)]

/-- If every divisor remainder strictly below `D` has modulus at most `K`, then the truncated
remainder mass is at most `(⌈D⌉₊ - 1) * K`. No sign hypothesis on `D` or `K` is needed. -/
theorem remainderMass_le_ceil_sub_one_mul {K : ℝ}
    (hrem : ∀ d, d ∣ s.prodPrimes → (d : ℝ) < D → |s.rem d| ≤ K) :
    s.remainderMass D ≤ ((⌈D⌉₊ - 1 : ℕ) : ℝ) * K := by
  by_cases hD : D ≤ 1
  · have hceil : ⌈D⌉₊ ≤ 1 := Nat.ceil_le.2 (by simpa using hD)
    rw [s.remainderMass_eq_zero_of_le_one hD, Nat.sub_eq_zero_of_le hceil, Nat.cast_zero, zero_mul]
  · push Not at hD
    have hK : 0 ≤ K := (abs_nonneg _).trans (hrem 1 (one_dvd _) (by simpa using hD))
    have hsub : s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D) ⊆ Finset.Ico 1 ⌈D⌉₊ := by
      intro d hd
      obtain ⟨hd, hdD⟩ := mem_filter.1 hd
      exact mem_Ico.2 ⟨Nat.pos_of_mem_divisors hd, Nat.lt_ceil.2 hdD⟩
    rw [remainderMass_def]
    calc
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |s.rem d|
          ≤ ∑ _d ∈ s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), K :=
            sum_le_sum fun d hd ↦ by
              obtain ⟨hd, hdD⟩ := mem_filter.1 hd
              exact hrem d (Nat.dvd_of_mem_divisors hd) hdD
      _ = (#(s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D)) : ℝ) * K := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ (#(Finset.Ico 1 ⌈D⌉₊) : ℝ) * K :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card hsub)) hK
      _ = ((⌈D⌉₊ - 1 : ℕ) : ℝ) * K := by rw [Nat.card_Ico]

/-- If `0 ≤ D`, `0 ≤ K`, and `|s.rem d| ≤ K` for every divisor `d < D` of `s.prodPrimes`, then
`s.remainderMass D ≤ K * D`. -/
theorem remainderMass_le_mul_of_abs_rem_le {K : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hrem : ∀ d, d ∣ s.prodPrimes → (d : ℝ) < D → |s.rem d| ≤ K) :
    s.remainderMass D ≤ K * D := by
  have hceil : ((⌈D⌉₊ - 1 : ℕ) : ℝ) ≤ D := by
    rcases Nat.eq_zero_or_pos ⌈D⌉₊ with h0 | hpos
    · simpa [h0] using hD
    · rw [Nat.cast_sub hpos, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one hD]
  exact (s.remainderMass_le_ceil_sub_one_mul hrem).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hceil hK)

/-- **The error of bounded truncated coefficients.** If the coefficients `c` vanish on the
divisors `d ≥ D` of the sifting product and satisfy `|c(d)| ≤ L` on its divisors `d < D`, then
`errSum c = ∑_{d ∣ P} |c(d)| |R_d| ≤ L · ∑_{d ∣ P, d < D} |R_d|`. -/
theorem errSum_le_mul_remainderMass {c : ℕ → ℝ} {L : ℝ}
    (hsupp : ∀ d, d ∣ s.prodPrimes → D ≤ d → c d = 0)
    (hc : ∀ d, d ∣ s.prodPrimes → (d : ℝ) < D → |c d| ≤ L) :
    s.errSum c ≤ L * s.remainderMass D := by
  rw [errSum, ← sum_filter_add_sum_filter_not _ fun d : ℕ ↦ (d : ℝ) < D, remainderMass_def,
    mul_sum]
  rw [sum_eq_zero (s := s.prodPrimes.divisors.filter fun d : ℕ ↦ ¬(d : ℝ) < D) fun d hd ↦ by
    obtain ⟨hd, hdD⟩ := mem_filter.1 hd
    simp [hsupp d (Nat.dvd_of_mem_divisors hd) (not_lt.1 hdD)], add_zero]
  refine sum_le_sum fun d hd ↦ ?_
  obtain ⟨hd, hdD⟩ := mem_filter.1 hd
  exact mul_le_mul_of_nonneg_right (hc d (Nat.dvd_of_mem_divisors hd) hdD) (abs_nonneg _)

end BoundingSieve
