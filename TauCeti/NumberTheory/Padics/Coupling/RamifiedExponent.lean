/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Order
public import TauCeti.Analysis.Normed.Ring.Ultra

import TauCeti.Analysis.Normed.Ring.UnitBall

/-!
# The quadratic correction in a ramified theta exponent

When the ramified multiplier satisfies `π² = -p`, the normalized difference
`F(z) - F(πz)/p` multiplies the quadratic coefficient by `2` and all higher coefficients
by units congruent to `1` modulo `π`. Thus an approximation of this difference by `l Y²`
recovers the exponent modulo `π`, with a correction in degree two. The result
`exists_map_eq_and_C_dvd_sub_ramified_exponent` gives the integral lift and the principal-ideal
congruence needed to expand the ramified coupling series.

This is the coefficient calculation of
`New.CMLattice.exists_seriesToCp_eq_exponentSeries_of_ramified` in
`grh/src/New/Derivatives/FormalGroup/Exponent.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
-/

public section

open PowerSeries IsUltrametricDist

namespace TauCeti

private theorem norm_ramified_factor {K : Type*} [NormedField K] [IsUltrametricDist K]
    {π : K} (hπ : ‖π‖ < 1) (h₂ : ‖(2 : K)‖ = 1) (m : ℕ) : ‖1 + π ^ m‖ = 1 := by
  cases m with
  | zero => simpa only [pow_zero, one_add_one_eq_two] using h₂
  | succ m =>
    have hlt : ‖π ^ (m + 1)‖ < 1 := by
      rw [norm_pow, pow_succ]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hπ.le)).trans_lt hπ
    simpa using norm_one_add_mul_of_norm_lt_one hlt (1 : K)

private theorem one_le_norm_ramified_factor_of_lt_two {K : Type*} [NormedField K]
    [IsUltrametricDist K] {π : K} (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1) {n : ℕ} (hn : n < 2) :
    1 ≤ ‖1 + (π ^ 2)⁻¹ * π ^ n‖ := by
  have h : 1 < ‖(π ^ 2)⁻¹ * π ^ n‖ := by
    rw [norm_mul, norm_inv, norm_pow, norm_pow, inv_mul_eq_div, one_lt_div (by positivity)]
    exact pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hπ₀) hπ hn
  rw [norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h.ne), norm_one]
  exact le_max_left _ _

private theorem norm_ramified_model_error {K : Type*} [NormedField K]
    {π l a : K} (hπ : ‖π‖ ≤ 1) (hl : ‖l‖ ≤ 1) (ha : ‖a‖ ≤ 1) (m : ℕ)
    (hquad : m = 0 → ‖a - 1‖ ≤ ‖π‖) (h₂ : (2 : K) ≠ 0) :
    ‖(1 + π ^ m) * (l * (a - (2 : K)⁻¹ * (if m = 0 then 1 else 0))) - l * a‖ ≤ ‖π‖ := by
  cases m with
  | zero =>
    simp only [pow_zero, one_add_one_eq_two, ite_true, mul_one]
    rw [show 2 * (l * (a - (2 : K)⁻¹)) - l * a = l * (a - 1) by field_simp; ring, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans (hquad rfl)
  | succ m =>
    simp only [Nat.succ_ne_zero, ite_false, mul_zero, sub_zero]
    rw [show (1 + π ^ (m + 1)) * (l * a) - l * a = π ^ m * π * (l * a) by rw [pow_succ]; ring,
      norm_mul, norm_mul, norm_pow, norm_mul]
    calc
      ‖π‖ ^ m * ‖π‖ * (‖l‖ * ‖a‖) ≤ ‖π‖ * (‖l‖ * ‖a‖) := by
        gcongr
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hπ)
      _ ≤ ‖π‖ := mul_le_of_le_one_right (norm_nonneg _)
        ((mul_le_of_le_one_left (norm_nonneg _) hl).trans ha)

private theorem norm_coeff_ramified_exponent_sub_le {K : Type*} [NormedField K]
    [IsUltrametricDist K] {π l : K} {F Y : K⟦X⟧} (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1) (h₂ : ‖(2 : K)‖ = 1)
    (hl : ‖l‖ ≤ 1) (hY₀ : Y.constantCoeff = 0)
    (hY₂ : ‖coeff 2 (Y ^ 2) - 1‖ ≤ ‖π‖) (hY : ∀ n, ‖coeff n (Y ^ 2)‖ ≤ 1)
    (hrescale : ∀ n,
      ‖coeff n (F - (-(π ^ 2))⁻¹ • rescale π F - l • Y ^ 2)‖ ≤ ‖π‖) (n : ℕ) :
    ‖coeff n (F - l • (Y ^ 2 - (2 : K)⁻¹ • X ^ 2))‖ ≤ ‖π‖ := by
  simp only [map_sub, coeff_smul, smul_eq_mul, coeff_X_pow]
  by_cases hn : n < 2
  · -- The model vanishes below degree two; the rescaling factor cannot shrink the error.
    have hlow : 2 ≤ (Y ^ 2).order := by
      rw [pow_two]
      exact le_trans (add_le_add (one_le_order_iff_constCoeff_eq_zero.mpr hY₀)
        (one_le_order_iff_constCoeff_eq_zero.mpr hY₀)) (le_order_mul _ _)
    have hz := (nat_le_order_iff.mp hlow) n hn
    simp only [ite_eq_right (ne_of_lt hn), hz, mul_zero, sub_zero]
    have h := hrescale n
    simp only [map_sub, coeff_smul, smul_eq_mul, coeff_rescale, hz, mul_zero, sub_zero, inv_neg,
      neg_mul, sub_neg_eq_add, ← mul_assoc, ← one_add_mul, norm_mul] at h
    exact (le_mul_of_one_le_left (norm_nonneg _)
      (one_le_norm_ramified_factor_of_lt_two hπ₀ hπ hn)).trans h
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  let u := 1 + π ^ m
  let a := coeff (m + 2) (Y ^ 2)
  let b := l * (a - (2 : K)⁻¹ * (if m = 0 then 1 else 0))
  have hf : ‖u * coeff (m + 2) F - l * a‖ ≤ ‖π‖ := by
    have he : (-(π ^ 2))⁻¹ * π ^ (m + 2) = -(π ^ m) := by
      rw [pow_add, inv_neg, neg_mul, mul_left_comm, ← mul_assoc (π ^ m),
        inv_mul_cancel_right₀ (pow_ne_zero _ hπ₀)]
    simpa only [u, a, map_sub, coeff_smul, smul_eq_mul, coeff_rescale, ← mul_assoc, he,
      neg_mul, sub_neg_eq_add, add_mul, one_mul] using hrescale (m + 2)
  have hq : m = 0 → ‖a - 1‖ ≤ ‖π‖ := fun hm ↦ by
    simpa only [a, hm, Nat.zero_add] using hY₂
  have h₂₀ : (2 : K) ≠ 0 := by intro h; simp [h] at h₂
  have hb : ‖u * b - l * a‖ ≤ ‖π‖ := norm_ramified_model_error hπ.le hl (hY _) m hq h₂₀
  -- Subtract the two errors and cancel the norm-one multiplier.
  have he := norm_add_le_max (u * coeff (m + 2) F - l * a) (-(u * b - l * a))
  rw [← sub_eq_add_neg, norm_neg] at he
  have he := he.trans (max_le hf hb)
  rw [sub_sub_sub_cancel_right, ← mul_sub, norm_mul, norm_ramified_factor hπ h₂, one_mul] at he
  simpa only [b, a, show m + 2 = 2 ↔ m = 0 by omega] using he

/-- Recover an integral exponent from its ramified rescaling congruence. If the normalized
rescaling difference `F(X) - F(πX)/(-π²)` differs from `l Y²` by coefficients of norm at most
`‖π‖`, then `F` lifts to an integral series congruent to `l (Y² - X²/2)` modulo `π`. The series
`Y` has zero constant term and the quadratic coefficient of `Y²` is congruent to `1`. -/
theorem exists_map_eq_and_C_dvd_sub_ramified_exponent {K : Type*} [NormedField K]
    [IsUltrametricDist K] {π l half : Subring.unitClosedBall K} {Y : (Subring.unitClosedBall K)⟦X⟧}
    {F : K⟦X⟧} (hπ₀ : π ≠ 0) (hπ : ‖(π : K)‖ < 1) (hhalf : 2 * half = 1)
    (hY₀ : Y.constantCoeff = 0) (hY₂ : π ∣ coeff 2 (Y ^ 2) - 1)
    (hrescale : ∀ n, ‖coeff n (F - (-((π : K) ^ 2))⁻¹ • rescale (π : K) F -
      (l : K) • (Y.map (Subring.unitClosedBall K).subtype) ^ 2)‖ ≤ ‖(π : K)‖) :
    ∃ G : (Subring.unitClosedBall K)⟦X⟧, G.map (Subring.unitClosedBall K).subtype = F ∧
      C π ∣ G - l • (Y ^ 2 - half • X ^ 2) := by
  let ι := (Subring.unitClosedBall K).subtype
  have hπK : (π : K) ≠ 0 := fun h ↦ hπ₀ (Subtype.ext h)
  have hhalfK : 2 * (half : K) = 1 := by
    calc
      2 * (half : K) = ι (2 * half) := by rw [map_mul, map_ofNat]; rfl
      _ = 1 := by rw [hhalf, map_one]
  have hinv : (half : K) = (2 : K)⁻¹ := by
    have h₂₀ : (2 : K) ≠ 0 := fun h ↦ by simp [h] at hhalfK
    calc
      (half : K) = (2 : K)⁻¹ * (2 * (half : K)) := by rw [inv_mul_cancel_left₀ h₂₀]
      _ = (2 : K)⁻¹ := by rw [hhalfK, mul_one]
  have h₂ : ‖(2 : K)‖ = 1 :=
    (isUnit_unitClosedBall_iff_norm_eq_one (x := (2 : Subring.unitClosedBall K))).mp
      (IsUnit.of_mul_eq_one half hhalf)
  have hY₀K : (Y.map ι).constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hY₀, map_zero]
  have hY₂K : ‖coeff 2 ((Y.map ι) ^ 2) - 1‖ ≤ ‖(π : K)‖ := by
    obtain ⟨a, ha⟩ := hY₂
    have haK := congrArg ι ha
    rw [map_sub, map_one, map_mul, ← coeff_map, map_pow] at haK
    rw [haK, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Subring.mem_unitClosedBall.mp a.property)
  have hYK (n : ℕ) : ‖coeff n ((Y.map ι) ^ 2)‖ ≤ 1 := by
    rw [← map_pow, coeff_map]
    exact Subring.mem_unitClosedBall.mp (coeff n (Y ^ 2)).property
  let M := l • (Y ^ 2 - half • X ^ 2)
  have hM : M.map ι = (l : K) • ((Y.map ι) ^ 2 - (2 : K)⁻¹ • X ^ 2) := by
    simp only [M, smul_eq_C_mul, map_mul, map_C, map_sub, map_pow, map_X]
    rw [show ι half = (2 : K)⁻¹ from hinv]
    rfl
  have hb (n : ℕ) : ‖coeff n (F - M.map ι)‖ ≤ ‖(π : K)‖ := by
    rw [hM]
    exact norm_coeff_ramified_exponent_sub_le hπK hπ h₂
      (Subring.mem_unitClosedBall.mp l.property) hY₀K hY₂K hYK hrescale n
  -- Lift the quotient of the error by `π`, so the correction is visibly a multiple of `C π`.
  let E := (π : K)⁻¹ • (F - M.map ι)
  have hE (n : ℕ) : coeff n E ∈ Subring.unitClosedBall K := by
    rw [Subring.mem_unitClosedBall, coeff_smul, smul_eq_mul, norm_mul, norm_inv, inv_mul_eq_div,
      div_le_one (norm_pos_iff.mpr hπK)]
    exact hb n
  let Q := E.toSubring (Subring.unitClosedBall K) hE
  refine ⟨M + C π * Q, ?_, ⟨Q, by rw [add_comm M, add_sub_cancel_right]⟩⟩
  rw [map_add, map_mul, map_C, map_toSubring, ← smul_eq_C_mul, smul_smul]
  -- The subtype hom in `map_C` is the inclusion, so its value cancels the ambient inverse.
  have hι : (Subring.unitClosedBall K).subtype π = (π : K) := rfl
  rw [hι, mul_inv_cancel₀ hπK, one_smul, add_sub_cancel]

end TauCeti
