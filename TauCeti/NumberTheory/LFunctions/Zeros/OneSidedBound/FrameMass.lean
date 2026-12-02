/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Frame.Mass
public import TauCeti.NumberTheory.NumberField.Discriminant.Archimedean

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr

/-!
# The frame-mass bound at the one-sided prime-sum scales

After the archimedean factors cancel in the rank product of successive mass ratios, the
geometric tail of the logarithmic Euler errors and the level correction fit within a
single error budget. This gives the comparison with loss at most `1 + b⁻⁹`.

The comparison follows `New.Data.prod_frameMass_mul_le` in
`grh/src/New/Spanning/Unfolding/FrameMass.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open Finset Real NumberField

namespace TauCeti

-- Pay for both the geometric Euler tail and the logarithm of the level correction.
private theorem frameMass_log_error_le {x b N : ℝ} {f k : ℕ}
    (hx : 4 ≤ x) (hb : 1 ≤ b) (hbx : log b ≤ x) (hN : 2 ≤ N)
    (hf : (f : ℝ) ≤ x ^ 12) (hk : exp (-2) * x ^ 5 ≤ (k : ℝ)) :
    1 < N ^ k ∧ 2 * (f : ℝ) / 2 ^ k + 2 * (f : ℝ) / (N ^ k - 1) ≤ (1 + b ^ 9)⁻¹ := by
  have hx₀ : 0 < x := by linarith
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hb₉ : 1 ≤ b ^ 9 := one_le_pow₀ hb
  have hx₄ : (4 : ℝ) ^ 4 ≤ x ^ 4 := by gcongr
  have hx₅ : 256 * x ≤ x ^ 5 := by
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right hx₄ hx₀.le]
  have hlog₂ : (2 / 3 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have he : (8 : ℝ)⁻¹ ≤ exp (-2) := by
    apply (log_le_iff_le_exp (by norm_num)).mp
    have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [log_inv, h8, log_pow, Nat.cast_ofNat]
    linarith
  have hk' : x ^ 5 / 8 ≤ (k : ℝ) := by
    rw [div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_right he (pow_nonneg hx₀.le _)).trans hk
  have hlog₁₆ : log (16 : ℝ) ≤ 4 := by
    have he : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
    rw [he, log_pow, Nat.cast_ofNat]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpow : (16 * (f : ℝ) * b ^ 9) ≤ (2 : ℝ) ^ k := calc
    _ ≤ 16 * x ^ 12 * b ^ 9 := by gcongr
    _ ≤ _ := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (pow_ne_zero _ hb₀.ne'), log_mul (by norm_num) (by positivity),
        log_pow, log_pow, log_pow]
      simp only [Nat.cast_ofNat]
      have hlogx := log_le_sub_one_of_pos hx₀
      have hklog := mul_le_mul_of_nonneg_left hlog₂ (Nat.cast_nonneg k)
      linarith only [hx₅, hk', hbx, hlogx, hklog, hlog₁₆]
  have hk₀ : 1 ≤ k := Nat.cast_pos.mp ((div_pos (pow_pos hx₀ 5) (by norm_num)).trans_le hk')
  have htwo : 2 ≤ (2 : ℝ) ^ k := le_self_pow₀ (by norm_num) (by omega)
  have hq : (2 : ℝ) ^ k ≤ N ^ k := by gcongr
  have hhalf : (2 : ℝ) ^ k / 2 ≤ N ^ k - 1 := by linarith
  refine ⟨by linarith [htwo.trans hq], ?_⟩
  calc
    _ ≤ 2 * (f : ℝ) / 2 ^ k + 2 * (f : ℝ) / ((2 : ℝ) ^ k / 2) := by
      gcongr
    _ = 6 * (f : ℝ) / 2 ^ k := by ring
    _ ≤ _ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc
        _ = (f : ℝ) * (6 * (1 + b ^ 9)) := by ring
        _ ≤ (f : ℝ) * (16 * b ^ 9) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg f)
        _ ≤ _ := by simpa only [mul_comm, mul_left_comm, mul_assoc] using hpow

-- This is the remaining factor after the archimedean terms in the mass formula cancel.
private theorem eulerFactors_mul_levelCorrection_le {q b : ℝ} {f k r : ℕ} {L : ℕ → ℝ}
    (hq : 1 < q) (hb : 0 < b)
    (hL : ∀ j ∈ Ico k r, log (L j) ≤ 2 * (f : ℝ) / 2 ^ (j + 1))
    (hbudget : 2 * (f : ℝ) / 2 ^ k + 2 * (f : ℝ) / (q - 1) ≤ (1 + b ^ 9)⁻¹) :
    (∏ j ∈ Ico k r, L j) * (q / (q - 1)) ^ (2 * f) ≤ 1 + (b ^ 9)⁻¹ := by
  have hq₀ : 0 < q - 1 := sub_pos.mpr hq
  have hsum : ∑ j ∈ Ico k r, 2 * (f : ℝ) / 2 ^ (j + 1) ≤ 2 * (f : ℝ) / 2 ^ k := by
    calc
      _ = (f : ℝ) * ∑ j ∈ Ico k r, (2 : ℝ)⁻¹ ^ j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [pow_succ, inv_pow]
        field_simp
      _ ≤ (f : ℝ) * ((2 : ℝ)⁻¹ ^ k / (1 - (2 : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num))
          (Nat.cast_nonneg f)
      _ = _ := by
        have he : 1 - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
        rw [he, div_inv_eq_mul, inv_pow, div_eq_mul_inv]
        ring
  have hqlog : log (q / (q - 1)) ≤ 1 / (q - 1) := by
    convert log_le_sub_one_of_pos (div_pos (zero_lt_one.trans hq) hq₀) using 1
    field_simp
    ring
  have hlevel : (q / (q - 1)) ^ (2 * f) ≤ exp (2 * (f : ℝ) / (q - 1)) := by
    rw [← log_le_iff_le_exp (by positivity), log_pow, Nat.cast_mul, Nat.cast_ofNat]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hqlog (by positivity : 0 ≤ 2 * (f : ℝ))
  calc
    _ ≤ (∏ j ∈ Ico k r, |L j|) * (q / (q - 1)) ^ (2 * f) := by
      rw [← abs_prod]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ exp (∑ j ∈ Ico k r, 2 * (f : ℝ) / 2 ^ (j + 1)) * exp (2 * (f : ℝ) / (q - 1)) := by
      rw [exp_sum]
      apply mul_le_mul (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_) hlevel
        (by positivity) (by positivity)
      exact le_exp_of_log_le (by simpa only [log_abs] using hL j hj)
    _ ≤ exp ((1 + b ^ 9)⁻¹) := by
      rw [← exp_add]
      exact exp_le_exp.mpr ((add_le_add hsum le_rfl).trans hbudget)
    _ ≤ 1 + (b ^ 9)⁻¹ := by
      have hb₉ : 0 < b ^ 9 := pow_pos hb _
      have hpos : 0 < 1 + (b ^ 9)⁻¹ := add_pos one_pos (inv_pos.mpr hb₉)
      rw [← le_log_iff_exp_le hpos]
      have h := one_sub_inv_le_log_of_pos hpos
      have he : 1 - (1 + (b ^ 9)⁻¹)⁻¹ = (1 + b ^ 9)⁻¹ := by
        field_simp
        ring
      rwa [he] at h

/-- The frame-mass comparison with the level correction. With `f` the number of infinite places,
the inputs are the consecutive mass formulas with Euler factors `L j` satisfying
`log (L j) ≤ 2f / 2^(j+1)`, a level `N ≥ 2`, and a nonnegative starting mass `mass k`.
Under the scale bounds, in particular `exp (-2) * x^5 ≤ k` and `f ≤ x^12`, the frame product
times `mass r` and the level correction is at most `(1 + b⁻⁹) * N^(k*f) * mass k`. -/
theorem prod_hermitianFrameMass_mul_le_of_mass_ratios {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] {δ : 𝓞 K} (hδ : differentIdeal ℤ (𝓞 K) = Ideal.span {δ})
    {x b N : ℝ} {k r : ℕ} {mass L : ℕ → ℝ} (hkr : k ≤ r) (hmass : 0 ≤ mass k)
    (hx : 4 ≤ x) (hb : 1 ≤ b) (hbx : log b ≤ x) (hN : 2 ≤ N)
    (hf : (Fintype.card (InfinitePlace K) : ℝ) ≤ x ^ 12) (hk : exp (-2) * x ^ 5 ≤ (k : ℝ))
    (hratio : ∀ j ∈ Ico k r, mass (j + 1) = mass j *
      (rootDiscr K ^ ((j : ℝ) + 1 / 2) * j.factorial / (2 * π) ^ (j + 1)) ^
        Fintype.card (InfinitePlace K) * L j)
    (hL : ∀ j ∈ Ico k r, log (L j) ≤ 2 * (Fintype.card (InfinitePlace K) : ℝ) / 2 ^ (j + 1)) :
    (∏ v : InfinitePlace K, hermitianFrameMass (v (δ : K)) (N ^ k) k r) * mass r *
        (N ^ k / (N ^ k - 1)) ^ (2 * Fintype.card (InfinitePlace K)) ≤
      (1 + (b ^ 9)⁻¹) * N ^ (k * Fintype.card (InfinitePlace K)) * mass k := by
  have hD : 0 < rootDiscr K := zero_lt_one.trans_le (TauCeti.NumberField.one_le_rootDiscr K)
  obtain ⟨hlevel, hbudget⟩ := frameMass_log_error_le hx hb hbx hN hf hk
  have hv (v : InfinitePlace K) : 0 ≤ v (δ : K) := apply_nonneg v _
  rw [prod_hermitianFrameMass_mul_eq_of_mass_ratios hkr hv hD
    (TauCeti.NumberField.prod_different_generator_eq_rootDiscr_pow hδ) hratio, mul_assoc,
    ← pow_mul, mul_assoc (1 + (b ^ 9)⁻¹), mul_comm (1 + (b ^ 9)⁻¹)]
  exact mul_le_mul_of_nonneg_left
    (eulerFactors_mul_levelCorrection_le hlevel (zero_lt_one.trans_le hb) hL hbudget)
    (mul_nonneg (by positivity) hmass)

end TauCeti
