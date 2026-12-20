/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.SpecialFunctions.BarnesG.GlaisherConstant

/-!
# The asymptotic expansion of `∑ j log j`

The sum `S(n) = ∑_{j=1}^n j log j`, the logarithm of the hyperfactorial `∏_{j=1}^n j^j`, has the
asymptotic expansion (DLMF 2.10.4)

`S(n) ∼ n²/2 log n - n²/4 + n/2 log n + (log n)/12 + C
  - ∑_{s ≥ 2} B_{2s} / (2s (2s-1) (2s-2)) · n^{-(2s-2)}` as `n → ∞`,

where `B_{2s}` are the Bernoulli numbers and `C = log A`, with `A` the Glaisher–Kinkelin constant
`TauCeti.glaisherConstant`. The two closed forms `C = 1/12 - ζ′(-1)` and
`C = (γ + log 2π)/12 - ζ′(2)/(2π²)` of DLMF 2.10.6 are
`TauCeti.log_glaisherConstant_eq_sub_deriv_riemannZeta_neg_one` and
`TauCeti.log_glaisherConstant_eq_sub_deriv_riemannZeta_two`. The expansion diverges, but each
remainder has the sign of the first neglected term and is smaller than it in absolute value.

## Main results

* `TauCeti.sum_Icc_mul_log_eq_add_integral`: DLMF 2.10.4 with the exact remainder 2.10.5: for
  `m ≥ 2` and `n ≥ 1`, the sum truncated before the term `s = m` has the remainder
  `∫_n^∞ (B_{2m}({x}) - B_{2m}) / (2m (2m-1) x^(2m-1)) dx`.
* `TauCeti.exists_mem_Ioo_sum_Icc_mul_log_eq`: that remainder is `θ` times the term `s = m`, with
  `θ ∈ (0, 1)`.
* `TauCeti.hasAsymptoticExpansion_sum_Icc_mul_log`: the expansion, as
  `Asymptotics.HasAsymptoticExpansion` in the scale `n^{-2s}`.
* `TauCeti.tendsto_sum_mul_log_sub`: the limit form with the constant `1/12 - ζ′(-1)`.

## References

* NIST *Digital Library of Mathematical Functions*, §2.10(i), formulas 2.10.3–2.10.6.
* F. W. J. Olver, *Asymptotics and Special Functions*, Chapter 8, §§1–4.

The expansion is the restriction to the positive integers of that of the Barnes `G`-function in
`TauCeti.Analysis.SpecialFunctions.BarnesG.Asymptotic`. The form of the statements follows
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/AsymptoticApproximations/Sums/EulerMaclaurinFormula.lean` (`tendsto_jLogJSum_sub`,
`jLogJSum_eq`, `jLogJRemainder_bound`), where they are proved from the Euler–Maclaurin formula.
-/

public section

open Asymptotics Complex Filter Finset MeasureTheory Topology

namespace TauCeti

/-- The sum over `1 ≤ j ≤ n` is the sum over `j < n + 1`, since the term `j = 0` vanishes. -/
private theorem sum_Icc_mul_log_eq_sum_range (n : ℕ) :
    ∑ j ∈ Icc 1 n, (j : ℝ) * Real.log j = ∑ j ∈ range (n + 1), (j : ℝ) * Real.log j := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), Nat.cast_zero, zero_mul, zero_add, zero_add,
    Ico_add_one_right_eq_Icc]

/-- The terms of the expansion of the Barnes `G`-function, numbered as in DLMF 2.10.4. -/
private theorem barnesTerm_eq (k : ℕ) (x : ℝ) :
    barnesTerm k x = (bernoulli (2 * (k + 1)) : ℝ) /
      (2 * (k + 1 : ℕ) * (2 * (k + 1 : ℕ) - 1) * (2 * (k + 1 : ℕ) - 2) *
        x ^ (2 * (k + 1) - 2)) := by
  rw [barnesTerm_def, show 2 * (k + 1) - 2 = 2 * k by omega]
  push_cast
  ring

/-- The expansion truncated before the term `s = m`, with the remainder in terms of
`TauCeti.barnesRemainder`. -/
private theorem sum_Icc_mul_log_eq_sub_barnesRemainder {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∑ j ∈ Icc 1 n, (j : ℝ) * Real.log j =
      (n : ℝ) ^ 2 / 2 * Real.log n - (n : ℝ) ^ 2 / 4 + n / 2 * Real.log n + Real.log n / 12 +
        Real.log glaisherConstant -
        ∑ s ∈ Ico 2 m, (bernoulli (2 * s) : ℝ) /
          (2 * s * (2 * s - 1) * (2 * s - 2) * (n : ℝ) ^ (2 * s - 2)) -
        (barnesRemainder (m - 1) n).re := by
  obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
  rw [sum_Icc_mul_log_eq_sum_range,
    sum_range_mul_log_eq_sub_barnesRemainder (N := N) (by omega) hn, Nat.add_sub_cancel,
    ← sum_Ico_add' _ 1 N 1, sum_congr rfl fun k _ => barnesTerm_eq k n]
  ring

/-- **The expansion of `∑ j log j` with exact remainder** (DLMF 2.10.4, 2.10.5). For `m ≥ 2` and
`n ≥ 1`,
`∑_{j=1}^n j log j = n²/2 log n - n²/4 + n/2 log n + (log n)/12 + log A
  - ∑_{s=2}^{m-1} B_{2s} / (2s (2s-1) (2s-2) n^{2s-2})
  + ∫_n^∞ (B_{2m}({x}) - B_{2m}) / (2m (2m-1) x^(2m-1)) dx`,
where `A` is the Glaisher–Kinkelin constant and `B_{2m}({x})` is the periodic Bernoulli
function. -/
theorem sum_Icc_mul_log_eq_add_integral {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∑ j ∈ Icc 1 n, (j : ℝ) * Real.log j =
      (n : ℝ) ^ 2 / 2 * Real.log n - (n : ℝ) ^ 2 / 4 + n / 2 * Real.log n + Real.log n / 12 +
        Real.log glaisherConstant -
        ∑ s ∈ Ico 2 m, (bernoulli (2 * s) : ℝ) /
          (2 * s * (2 * s - 1) * (2 * s - 2) * (n : ℝ) ^ (2 * s - 2)) +
        ∫ x in Set.Ioi (n : ℝ), (bernoulliFun (2 * m) (Int.fract x) - bernoulli (2 * m)) /
          (2 * m * (2 * m - 1) * x ^ (2 * m - 1)) := by
  rw [sum_Icc_mul_log_eq_sub_barnesRemainder hm hn, sub_eq_add_neg _ (barnesRemainder _ _).re,
    barnesRemainder_natCast, ofReal_re, ← integral_const_mul, ← integral_neg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show 2 * (N + 1) - 1 = 2 * N + 1 by omega, ← div_div _ _ (x ^ (2 * N + 1))]
  push_cast
  ring

/-- **The expansion of `∑ j log j` with an enclosed remainder** (DLMF 2.10.4). For `m ≥ 2` and
`n ≥ 1`, truncating the expansion before the term `-B_{2m} / (2m (2m-1) (2m-2) n^{2m-2})` leaves
`θ` times that term, with `0 < θ < 1`: the remainder has the sign of the first neglected term and
is smaller in absolute value. -/
theorem exists_mem_Ioo_sum_Icc_mul_log_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∑ j ∈ Icc 1 n, (j : ℝ) * Real.log j =
        (n : ℝ) ^ 2 / 2 * Real.log n - (n : ℝ) ^ 2 / 4 + n / 2 * Real.log n + Real.log n / 12 +
          Real.log glaisherConstant -
          ∑ s ∈ Ico 2 m, (bernoulli (2 * s) : ℝ) /
            (2 * s * (2 * s - 1) * (2 * s - 2) * (n : ℝ) ^ (2 * s - 2)) -
          θ * ((bernoulli (2 * m) : ℝ) /
            (2 * m * (2 * m - 1) * (2 * m - 2) * (n : ℝ) ^ (2 * m - 2))) := by
  obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
  have hN : 1 ≤ N := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- `R_N = T_N + R_{N+1}`, where `(-1)^N R_N > 0` and `(-1)^(N+1) R_{N+1} > 0`.
  have h₁ := neg_one_pow_mul_barnesRemainder_ofReal_re_pos hN hn0
  have h₂ := neg_one_pow_mul_barnesRemainder_ofReal_re_pos (N := N + 1) (by omega) hn0
  have hrec := congrArg re
    (barnesRemainder_eq_barnesTerm_add hN (ofReal_mem_slitPlane.mpr hn0))
  rw [add_re, ← ofReal_barnesTerm, ofReal_re] at hrec
  set R := (barnesRemainder N (n : ℝ)).re
  set T := barnesTerm N (n : ℝ) with hT
  have hTR : (-1) ^ N * R < (-1) ^ N * T := by
    rw [pow_succ] at h₂
    rw [hrec]
    linarith
  have hT0 : T ≠ 0 := fun h => by
    rw [h, mul_zero] at hTR
    exact hTR.not_gt h₁
  have hsign : (-1 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  refine ⟨R / T, ⟨?_, ?_⟩, ?_⟩
  · rw [← mul_div_mul_left _ _ hsign]
    exact div_pos h₁ (h₁.trans hTR)
  · rw [← mul_div_mul_left _ _ hsign, div_lt_one (h₁.trans hTR)]
    exact hTR
  · rw [sum_Icc_mul_log_eq_sub_barnesRemainder hm hn, ← barnesTerm_eq, ← hT,
      div_mul_cancel₀ _ hT0, Nat.add_sub_cancel, ← ofReal_natCast]

/-- **The asymptotic expansion of `∑ j log j`** (DLMF 2.10.4). As `n → ∞`,
`∑_{j=1}^n j log j - (n²/2 log n - n²/4 + n/2 log n + (log n)/12 + log A)`
`  ∼ ∑_{k ≥ 0} -B_{2k+2} / (2k (2k+1) (2k+2)) · n^{-2k}`
in the scale `n^{-2k}`, where `A` is the Glaisher–Kinkelin constant; the coefficient at `k = 0` is
`0` (the quotient has denominator `0` there). -/
theorem hasAsymptoticExpansion_sum_Icc_mul_log :
    HasAsymptoticExpansion atTop (fun k (n : ℕ) => ((n : ℝ)⁻¹ ^ 2) ^ k)
      (fun k => -((bernoulli (2 * (k + 1)) : ℝ) / (2 * k * (2 * k + 1) * (2 * k + 2))))
      (fun n => ∑ j ∈ Icc 1 n, (j : ℝ) * Real.log j -
        ((n : ℝ) ^ 2 / 2 * Real.log n - (n : ℝ) ^ 2 / 4 + n / 2 * Real.log n + Real.log n / 12 +
          Real.log glaisherConstant)) := by
  have hscale := isAsymptoticScale_pow (l := (atTop : Filter ℕ))
    (w := fun n : ℕ => (n : ℝ)⁻¹ ^ 2)
    (by simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2)
  set c : ℕ → ℝ := fun k => (bernoulli (2 * (k + 1)) : ℝ) / (2 * k * (2 * k + 1) * (2 * k + 2))
  have hterm (k n : ℕ) : barnesTerm k (n : ℝ) = ((n : ℝ)⁻¹ ^ 2) ^ k * c k := by
    rw [barnesTerm_def, ← pow_mul, inv_pow, inv_mul_eq_div, div_div]
  -- The remainder after the terms `k ≤ N` is `-R_{N+1}(n)`, smaller than the term `k = N + 1`.
  refine HasAsymptoticExpansion.of_isLittleO fun N => ?_
  refine IsBigO.trans_isLittleO (IsBigO.of_bound |c (N + 1)| ?_) (hscale.isLittleO N)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hR := norm_barnesRemainder_ofReal_lt (N := N + 1) (by omega)
    (by exact_mod_cast hn : (0 : ℝ) < n)
  rw [← ofReal_barnesTerm, norm_real, hterm, norm_mul, mul_comm, Real.norm_eq_abs (c _)] at hR
  refine ((abs_re_le_norm _).trans hR.le).trans' (le_of_eq ?_)
  rw [sum_Icc_mul_log_eq_sum_range,
    sum_range_mul_log_eq_sub_barnesRemainder (N := N + 1) (by omega) hn, sum_range_eq_add_Ico _
      (by omega), Real.norm_eq_abs, ← abs_neg, ofReal_natCast]
  simp only [hterm, smul_eq_mul, mul_neg, sum_neg_distrib]
  congr 1
  simp only [c, Nat.cast_zero, mul_zero, zero_mul, div_zero]
  ring

/-- **The constant in the expansion of `∑ j log j`** (DLMF 2.10.4, 2.10.6):
`∑_{j=1}^n j log j - (n²/2 log n - n²/4 + n/2 log n + (log n)/12) → 1/12 - ζ′(-1)`. -/
theorem tendsto_sum_mul_log_sub :
    Tendsto (fun n : ℕ => ∑ j ∈ Icc 1 n, (j : ℝ) * Real.log j -
        ((n : ℝ) ^ 2 / 2 * Real.log n - (n : ℝ) ^ 2 / 4 + n / 2 * Real.log n +
          Real.log n / 12))
      atTop (𝓝 (1 / 12 - (deriv riemannZeta (-1)).re)) := by
  rw [← log_glaisherConstant_eq_sub_deriv_riemannZeta_neg_one]
  refine tendsto_log_glaisherConstant.congr fun n => ?_
  rw [sum_Icc_mul_log_eq_sum_range]
  ring

end TauCeti
