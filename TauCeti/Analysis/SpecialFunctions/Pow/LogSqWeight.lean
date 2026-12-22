/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Bounding positive real powers by `(1 + y) ^ M` and `(1 + log² y)⁻¹`

For every positive exponent `z > 0` and every `y ≥ 0`, the product `y ^ z * (1 + log² y)` is
bounded above on `[0, ∞)` by an explicit multiple of a polynomial in `1 + y`:
`y ^ z * (1 + log² y) ≤ (1 + 4 / z²) * (1 + y) ^ (⌈z⌉₊ + 2)`. Near `y = 0`, the logarithmic
singularity is absorbed by `y ^ z` via Mathlib's `Real.abs_log_mul_self_rpow_lt`; for `y ≥ 1`,
`0 ≤ log y ≤ y` controls the growth polynomially.

Dividing by `1 + log² y` expresses `y ^ z` as a polynomial factor in `1 + y` times the
log-Cauchy weight `(1 + log² y)⁻¹`, which is integrable against multiplicative Haar measure on
`ℂˣ` (see `TauCeti.integrable_prod_inv_one_add_log_sq`). Taking finite products over a `Finset`
yields explicit bounds for `(∏ i ∈ s, a i) ^ z`, `(∏ i, ‖a i‖) ^ z`, and `(∏ i, ‖a i‖ ^ 2) ^ z`,
used to dominate archimedean cone integrands by rapidly decaying Schwartz factors times the
log-Cauchy product majorant.

## Main results

* `Real.finsetProd_pow_rpow`: `(∏ i ∈ s, a i ^ n) ^ z = ∏ i ∈ s, a i ^ (n * z)` for `a i ≥ 0`.
* `Real.rpow_mul_one_add_log_sq_le`: for `0 < z` and `0 ≤ y`,
  `y ^ z * (1 + Real.log y ^ 2) ≤ (1 + 4 / z ^ 2) * (1 + y) ^ (⌈z⌉₊ + 2)`.
* `Real.rpow_le_one_add_pow_mul_inv_one_add_log_sq`: equivalent form isolating
  `(1 + Real.log y ^ 2)⁻¹`.
* `Real.prod_rpow_le_one_add_pow_mul_prod_inv_one_add_log_sq`: finite-product version over a
  `Finset` for nonnegative families bounded above by `B`.
* `TauCeti.prod_norm_rpow_le_one_add_norm_pow_mul_prod_inv_one_add_log_sq` and
  `TauCeti.prod_norm_sq_rpow_le_one_add_norm_pow_mul_prod_inv_one_add_log_sq`: product-norm
  bounds for `a : ∀ i, E i` with each `E i` a `SeminormedAddGroup`.
* `TauCeti.eNorm_prod_norm_sq_rpow_le`: the bound for `(∏ i, ‖a i‖ ^ 2) ^ z` in extended norms.

## Provenance

Adapted and generalized (with explicit constants, nonnegativity `0 ≤ y` in place of `0 < y`,
`Finset` products, and arbitrary `SeminormedAddGroup`s) from
`New.Exchange.exists_sq_rpow_mul_one_add_log_sq_le` and
`New.Exchange.exists_prod_norm_sq_rpow_le` in `grh/src/Lib/SiegelWeil/Tower/RealConeIntegral.lean`
of `lsernau/grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Real

/-- `(∏ i ∈ s, a i ^ n) ^ z = ∏ i ∈ s, a i ^ (n * z)` for a family `a` that is nonnegative on `s`,
a natural number `n` and a real exponent `z`. -/
theorem finsetProd_pow_rpow {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (n : ℕ)
    (z : ℝ) : (∏ i ∈ s, a i ^ n) ^ z = ∏ i ∈ s, a i ^ (n * z) := by
  rw [← finsetProd_rpow s _ fun i hi ↦ pow_nonneg (ha i hi) n]
  exact Finset.prod_congr rfl fun i hi ↦ (rpow_natCast_mul (ha i hi) n z).symm

/-- For `z > 0` and `y ≥ 0`, `y ^ z * (1 + log² y) ≤ (1 + 4 / z²) * (1 + y) ^ (⌈z⌉₊ + 2)`. -/
theorem rpow_mul_one_add_log_sq_le {z y : ℝ} (hz : 0 < z) (hy : 0 ≤ y) :
    y ^ z * (1 + log y ^ 2) ≤ (1 + 4 / z ^ 2) * (1 + y) ^ (⌈z⌉₊ + 2) := by
  rcases hy.eq_or_lt with rfl | hy'
  · rw [zero_rpow hz.ne', zero_mul]
    positivity
  let k : ℕ := ⌈z⌉₊
  have h_one : (1 : ℝ) ≤ 1 + y := by linarith
  have h_pow : y ^ z ≤ (1 + y) ^ k :=
    calc y ^ z ≤ (1 + y) ^ z := rpow_le_rpow hy (by linarith) hz.le
      _ ≤ (1 + y) ^ (k : ℝ) := rpow_le_rpow_of_exponent_le h_one (Nat.le_ceil z)
      _ = (1 + y) ^ k := rpow_natCast (1 + y) k
  have h_log : y ^ z * log y ^ 2 ≤ 4 / z ^ 2 + (1 + y) ^ k * y ^ 2 := by
    rcases le_total y 1 with h_le | h_ge
    · have h_small : |log y * y ^ (z / 2)| ≤ 2 / z := by
        simpa [inv_div] using (abs_log_mul_self_rpow_lt y (z / 2) hy' h_le (half_pos hz)).le
      calc y ^ z * log y ^ 2 = |log y * y ^ (z / 2)| ^ 2 := by
            rw [sq_abs, mul_pow, mul_comm, ← rpow_mul_natCast hy, Nat.cast_ofNat,
              div_mul_cancel₀ _ two_ne_zero]
        _ ≤ (2 / z) ^ 2 := by gcongr
        _ = 4 / z ^ 2 := by ring
        _ ≤ 4 / z ^ 2 + (1 + y) ^ k * y ^ 2 := le_add_of_nonneg_right (by positivity)
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      gcongr
      exacts [log_nonneg h_ge, log_le_self hy]
  calc y ^ z * (1 + log y ^ 2) ≤ 4 / z ^ 2 * 1 + (1 + y) ^ k * (1 + y ^ 2) := by
        linarith
    _ ≤ 4 / z ^ 2 * (1 + y) ^ (k + 2) + (1 + y) ^ k * (1 + y) ^ 2 := by
        gcongr
        · exact one_le_pow₀ h_one
        · nlinarith
    _ = (1 + 4 / z ^ 2) * (1 + y) ^ (k + 2) := by ring

/-- For `z > 0` and `y ≥ 0`, `y ^ z` is bounded by `(1 + 4 / z²) * (1 + y) ^ (⌈z⌉₊ + 2)` times
the log-Cauchy weight `(1 + log² y)⁻¹`. -/
theorem rpow_le_one_add_pow_mul_inv_one_add_log_sq {z y : ℝ} (hz : 0 < z) (hy : 0 ≤ y) :
    y ^ z ≤ (1 + 4 / z ^ 2) * (1 + y) ^ (⌈z⌉₊ + 2) * (1 + log y ^ 2)⁻¹ :=
  (le_mul_inv_iff₀ (by positivity)).2 (rpow_mul_one_add_log_sq_le hz hy)

/-- For `z > 0` and a family `a : ι → ℝ` that is nonnegative and bounded above by `B` on `s`, the
power `(∏ i ∈ s, a i) ^ z` is bounded by an explicit constant times a power of `1 + B` times
`∏ i ∈ s, (1 + log² (a i))⁻¹`. -/
theorem prod_rpow_le_one_add_pow_mul_prod_inv_one_add_log_sq {ι : Type*} (s : Finset ι) {z B : ℝ}
    (hz : 0 < z) {a : ι → ℝ} (ha₀ : ∀ i ∈ s, 0 ≤ a i) (haB : ∀ i ∈ s, a i ≤ B) :
    (∏ i ∈ s, a i) ^ z ≤
      (1 + 4 / z ^ 2) ^ s.card * (1 + B) ^ ((⌈z⌉₊ + 2) * s.card) *
        ∏ i ∈ s, (1 + log (a i) ^ 2)⁻¹ := by
  have h_factor (i : ι) (hi : i ∈ s) :
      a i ^ z ≤ (1 + 4 / z ^ 2) * (1 + B) ^ (⌈z⌉₊ + 2) * (1 + log (a i) ^ 2)⁻¹ :=
    (rpow_le_one_add_pow_mul_inv_one_add_log_sq hz (ha₀ i hi)).trans <| by
      gcongr
      · linarith [ha₀ i hi]
      · exact haB i hi
  rw [← finsetProd_rpow s a ha₀]
  calc ∏ i ∈ s, a i ^ z
      ≤ ∏ i ∈ s, (1 + 4 / z ^ 2) * (1 + B) ^ (⌈z⌉₊ + 2) * (1 + log (a i) ^ 2)⁻¹ := by
        gcongr with i hi
        · exact fun i hi ↦ rpow_nonneg (ha₀ i hi) z
        · exact h_factor i hi
    _ = (1 + 4 / z ^ 2) ^ s.card * (1 + B) ^ ((⌈z⌉₊ + 2) * s.card) *
          ∏ i ∈ s, (1 + log (a i) ^ 2)⁻¹ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul]

end Real

namespace TauCeti

/-- For `z > 0` and a finite family `a : ∀ i, E i` of elements of seminormed additive groups,
`(∏ i, ‖a i‖) ^ z` is bounded by an explicit constant times a power of `1 + ‖a‖` times
`∏ i, (1 + log² ‖a i‖)⁻¹`. -/
theorem prod_norm_rpow_le_one_add_norm_pow_mul_prod_inv_one_add_log_sq {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, SeminormedAddGroup (E i)] {z : ℝ} (hz : 0 < z) (a : ∀ i, E i) :
    (∏ i : ι, ‖a i‖) ^ z ≤
      (1 + 4 / z ^ 2) ^ Fintype.card ι * (1 + ‖a‖) ^ ((⌈z⌉₊ + 2) * Fintype.card ι) *
        ∏ i : ι, (1 + Real.log ‖a i‖ ^ 2)⁻¹ :=
  Real.prod_rpow_le_one_add_pow_mul_prod_inv_one_add_log_sq Finset.univ hz
    (fun i _ ↦ norm_nonneg (a i)) (fun i _ ↦ norm_le_pi_norm a i)

/-- For `z > 0` and a finite family `a : ∀ i, E i` of elements of seminormed additive groups,
`(∏ i, ‖a i‖ ^ 2) ^ z` is bounded by `(1 + z⁻¹ ^ 2) ^ #ι * (1 + ‖a‖) ^ ((⌈2 * z⌉₊ + 2) * #ι)`
times `∏ i, (1 + log² ‖a i‖)⁻¹`. -/
theorem prod_norm_sq_rpow_le_one_add_norm_pow_mul_prod_inv_one_add_log_sq {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, SeminormedAddGroup (E i)] {z : ℝ} (hz : 0 < z) (a : ∀ i, E i) :
    (∏ i : ι, ‖a i‖ ^ 2) ^ z ≤
      (1 + z⁻¹ ^ 2) ^ Fintype.card ι * (1 + ‖a‖) ^ ((⌈2 * z⌉₊ + 2) * Fintype.card ι) *
        ∏ i : ι, (1 + Real.log ‖a i‖ ^ 2)⁻¹ := by
  have h_eq : (∏ i : ι, ‖a i‖ ^ 2) ^ z = (∏ i : ι, ‖a i‖) ^ (2 * z) := by
    rw [Real.finsetProd_pow_rpow _ fun i _ ↦ norm_nonneg (a i),
      Real.finsetProd_rpow _ _ fun i _ ↦ norm_nonneg (a i), Nat.cast_ofNat]
  have h_const : (4 : ℝ) / (2 * z) ^ 2 = z⁻¹ ^ 2 := by
    field_simp
    norm_num
  rw [h_eq, ← h_const]
  exact prod_norm_rpow_le_one_add_norm_pow_mul_prod_inv_one_add_log_sq (mul_pos two_pos hz) a

/-- For `z > 0` and a finite family `a : ∀ i, E i` of elements of seminormed additive groups, the
extended norm of `(∏ i, ‖a i‖ ^ 2) ^ z` is bounded by `(1 + ‖a‖ₑ) ^ ((⌈2 * z⌉₊ + 2) * #ι)` times
that of `(1 + z⁻¹ ^ 2) ^ #ι * ∏ i, (1 + log² ‖a i‖)⁻¹`. -/
theorem eNorm_prod_norm_sq_rpow_le {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] {z : ℝ} (hz : 0 < z) (a : ∀ i, E i) :
    ‖(∏ i : ι, ‖a i‖ ^ 2) ^ z‖ₑ ≤ (1 + ‖a‖ₑ) ^ ((⌈2 * z⌉₊ + 2) * Fintype.card ι) *
      ‖(1 + z⁻¹ ^ 2) ^ Fintype.card ι * ∏ i : ι, (1 + Real.log ‖a i‖ ^ 2)⁻¹‖ₑ := by
  have h_one_add : 1 + ‖a‖ₑ = ‖1 + ‖a‖‖ₑ := by
    rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_add zero_le_one (norm_nonneg a),
      ENNReal.ofReal_one, ofReal_norm]
  rw [h_one_add, ← eNorm_pow, ← eNorm_mul, Real.eNorm_eq_ofReal (by positivity),
    Real.eNorm_eq_ofReal (by positivity)]
  refine ENNReal.ofReal_le_ofReal
    ((prod_norm_sq_rpow_le_one_add_norm_pow_mul_prod_inv_one_add_log_sq hz a).trans_eq ?_)
  ring

end TauCeti
