/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Analysis.Normed.Ring.Ultra

import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# The quadratic correction in a ramified theta exponent

Let `K` be an ultrametric normed field and `π ∈ K` with `π ≠ 0` and `‖π‖ < 1`, as for a
ramified multiplier with `π² = -p`. The normalized rescaling difference
`F(X) - F(πX) / (-π²)` multiplies the coefficient of `Xⁿ` by `1 + π ^ (n - 2)` for `n ≥ 2`: by
`2` in degree two and by a unit congruent to `1` modulo `π` in higher degrees, while in degrees
`0` and `1` the multiplier has norm greater than one. Thus, when `2` has an inverse in the closed
unit ball and `Y` is normalized (`π` divides its constant term and the quadratic coefficient of
`Y²` is congruent to `1`), an approximation of this difference by `l Y²` modulo `π` recovers the
exponent `F` modulo `π`, with a correction in degree two.

## Main results

* `TauCeti.exists_map_eq_and_C_dvd_sub_ramified_exponent`: under these conditions, `F` lifts to
  a power series `G` over the closed unit ball with `C π ∣ G - l (Y² - X²/2)`.
* `TauCeti.exists_map_eq_and_C_dvd_sub_of_norm_coeff_le`: if the coefficients of `F - M` have
  norm at most `‖π‖`, then `F` lifts to `G` over the closed unit ball with `C π ∣ G - M`.

The norm bounds on the coefficient multipliers, `TauCeti.norm_one_add_pow_eq_one` and
`TauCeti.one_le_norm_one_add_inv_pow_mul_pow`, are in `TauCeti.Analysis.Normed.Ring.Ultra`.

## Provenance

* This is the coefficient calculation of
  `New.CMLattice.exists_seriesToCp_eq_exponentSeries_of_ramified` in
  `grh/src/New/Derivatives/FormalGroup/Exponent.lean` of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #49061](https://github.com/TauCetiProject/TauCeti/pull/49061).
-/

public section

open PowerSeries IsUltrametricDist

namespace TauCeti

/-- The normalized rescaling difference multiplies the coefficient of `Xⁿ` by
`1 + (π ^ 2)⁻¹ * π ^ n`. -/
private theorem coeff_sub_smul_rescale {K : Type*} [Field K] (π : K) (F : K⟦X⟧) (n : ℕ) :
    coeff n (F - (-(π ^ 2))⁻¹ • rescale π F) = (1 + (π ^ 2)⁻¹ * π ^ n) * coeff n F := by
  simp only [map_sub, coeff_smul, coeff_rescale, smul_eq_mul, inv_neg]
  ring

/-- The model `l (a - 2⁻¹ [m = 0])` reproduces `l a` after multiplication by `1 + π ^ m`, up to
an error of norm at most `‖π‖`. -/
private theorem norm_ramified_model_error {K : Type*} [NormedField K]
    {π l a : K} (hπ : ‖π‖ ≤ 1) (hl : ‖l‖ ≤ 1) (ha : ‖a‖ ≤ 1) (m : ℕ)
    (hquad : m = 0 → ‖a - 1‖ ≤ ‖π‖) (h₂ : (2 : K) ≠ 0) :
    ‖(1 + π ^ m) * (l * (a - (2 : K)⁻¹ * (if m = 0 then 1 else 0))) - l * a‖ ≤ ‖π‖ := by
  cases m with
  | zero =>
    have he : (1 + π ^ 0) * (l * (a - (2 : K)⁻¹ * 1)) - l * a = l * (a - 1) := by
      field_simp
      ring
    rw [ite_eq_left_of_eq_true _ _ (eq_self 0), he, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans (hquad rfl)
  | succ m =>
    have he : (1 + π ^ (m + 1)) * (l * (a - (2 : K)⁻¹ * 0)) - l * a = π ^ (m + 1) * (l * a) := by
      ring
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero m)), he]
    refine (norm_pow_mul_le_norm_pow_mul hπ _ (Nat.le_add_left 1 m)).trans ?_
    rw [pow_one]
    exact norm_mul_le_of_norm_le_one_right
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hl).trans ha)) π

/-- The coefficientwise form of the main theorem over `K`: every coefficient of
`F - l (Y² - X²/2)` has norm at most `‖π‖`. -/
private theorem norm_coeff_ramified_exponent_sub_le {K : Type*} [NormedField K]
    [IsUltrametricDist K] {π l : K} {F Y : K⟦X⟧} (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1) (h₂ : ‖(2 : K)‖ = 1)
    (hl : ‖l‖ ≤ 1) (hY₀ : ∀ n < 2, ‖coeff n (Y ^ 2)‖ ≤ ‖π‖)
    (hY₂ : ‖coeff 2 (Y ^ 2) - 1‖ ≤ ‖π‖) (hY : ∀ n, ‖coeff n (Y ^ 2)‖ ≤ 1)
    (hrescale : ∀ n,
      ‖coeff n (F - (-(π ^ 2))⁻¹ • rescale π F - l • Y ^ 2)‖ ≤ ‖π‖) (n : ℕ) :
    ‖coeff n (F - l • (Y ^ 2 - (2 : K)⁻¹ • X ^ 2))‖ ≤ ‖π‖ := by
  have hf : ‖(1 + (π ^ 2)⁻¹ * π ^ n) * coeff n F - l * coeff n (Y ^ 2)‖ ≤ ‖π‖ := by
    have h := hrescale n
    rwa [map_sub, coeff_sub_smul_rescale, coeff_smul, smul_eq_mul] at h
  simp only [map_sub, coeff_smul, smul_eq_mul, coeff_X_pow]
  by_cases hn : n < 2
  · -- The model is small below degree two, and the multiplier cannot shrink the error.
    have hla : ‖l * coeff n (Y ^ 2)‖ ≤ ‖π‖ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans (hY₀ n hn)
    have hF : ‖coeff n F‖ ≤ ‖π‖ := by
      refine le_trans ?_ (norm_le_of_norm_sub_le hla hf)
      rw [norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_norm_one_add_inv_pow_mul_pow hπ hn)
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), mul_zero, sub_zero]
    exact (norm_sub_le_max _ _).trans (max_le hF hla)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have hu : (π ^ 2)⁻¹ * π ^ (m + 2) = π ^ m := by
    rw [pow_add, mul_comm, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hπ₀), mul_one]
  rw [hu] at hf
  set a := coeff (m + 2) (Y ^ 2)
  have hq : m = 0 → ‖a - 1‖ ≤ ‖π‖ := fun hm ↦ by
    subst hm
    exact hY₂
  have hb := norm_ramified_model_error hπ.le hl (hY _) m hq fun h ↦ by simp [h] at h₂
  have hidx : m + 2 = 2 ↔ m = 0 := by omega
  -- Subtract the two errors and cancel the norm-one multiplier.
  have he := (norm_sub_le_max _ _).trans (max_le hf hb)
  rw [sub_sub_sub_cancel_right, ← mul_sub, norm_mul, norm_one_add_pow_eq_one h₂ hπ, one_mul] at he
  simpa only [hidx] using he

/-- **Lifting an approximation to the closed unit ball.** If every coefficient of `F - M.map ι`
has norm at most `‖π‖`, where `ι` is the inclusion of the closed unit ball of `K` and `π` lies in
it, then `F` lifts to a power series `G` over the closed unit ball with `C π ∣ G - M`. -/
theorem exists_map_eq_and_C_dvd_sub_of_norm_coeff_le {K : Type*} [NormedField K]
    [IsUltrametricDist K]
    {π : Subring.unitClosedBall K} {M : (Subring.unitClosedBall K)⟦X⟧} {F : K⟦X⟧}
    (h : ∀ n, ‖coeff n (F - M.map (Subring.unitClosedBall K).subtype)‖ ≤ ‖(π : K)‖) :
    ∃ G : (Subring.unitClosedBall K)⟦X⟧, G.map (Subring.unitClosedBall K).subtype = F ∧
      C π ∣ G - M := by
  rcases eq_or_ne (π : K) 0 with hπ | hπ
  · refine ⟨M, ext fun n ↦ ?_, by simp⟩
    have hn := h n
    rw [hπ, norm_zero, norm_le_zero_iff, map_sub, sub_eq_zero] at hn
    exact hn.symm
  -- Lift the quotient of the error by `π`, so the correction is visibly a multiple of `C π`.
  let E := (π : K)⁻¹ • (F - M.map (Subring.unitClosedBall K).subtype)
  have hE (n : ℕ) : coeff n E ∈ Subring.unitClosedBall K := by
    rw [Subring.mem_unitClosedBall, coeff_smul, smul_eq_mul, norm_mul, norm_inv, inv_mul_eq_div,
      div_le_one (norm_pos_iff.mpr hπ)]
    exact h n
  let Q := E.toSubring (Subring.unitClosedBall K) hE
  refine ⟨M + C π * Q, ?_, ⟨Q, by rw [add_comm M, add_sub_cancel_right]⟩⟩
  simp only [Q, map_add, map_mul, map_C, map_toSubring]
  simp [E, ← smul_eq_C_mul, smul_smul, hπ]

/-- **Recovering an integral exponent from its ramified rescaling congruence.** Let `K` be an
ultrametric normed field and `π` an element of its closed unit ball with `π ≠ 0` and `‖π‖ < 1`
(so `0 < ‖π‖ < 1`), and suppose `2` has an inverse `half` in the closed unit ball. Let `Y` be a
power series over the closed unit ball with `π ∣ Y(0)` and with quadratic coefficient of `Y²`
congruent to `1` modulo `π`. If the normalized rescaling difference `F(X) - F(πX) / (-π²)`
differs from `l Y²` by coefficients of norm at most `‖π‖`, then `F` lifts to a power series `G`
over the closed unit ball with `G ≡ l (Y² - half X²)` modulo the constant series `C π`. -/
theorem exists_map_eq_and_C_dvd_sub_ramified_exponent {K : Type*} [NormedField K]
    [IsUltrametricDist K] {π l half : Subring.unitClosedBall K} {Y : (Subring.unitClosedBall K)⟦X⟧}
    {F : K⟦X⟧} (hπ₀ : π ≠ 0) (hπ : ‖(π : K)‖ < 1) (hhalf : 2 * half = 1)
    (hY₀ : π ∣ Y.constantCoeff) (hY₂ : π ∣ coeff 2 (Y ^ 2) - 1)
    (hrescale : ∀ n, ‖coeff n (F - (-((π : K) ^ 2))⁻¹ • rescale (π : K) F -
      (l : K) • (Y.map (Subring.unitClosedBall K).subtype) ^ 2)‖ ≤ ‖(π : K)‖) :
    ∃ G : (Subring.unitClosedBall K)⟦X⟧, G.map (Subring.unitClosedBall K).subtype = F ∧
      C π ∣ G - l • (Y ^ 2 - half • X ^ 2) := by
  let ι := (Subring.unitClosedBall K).subtype
  have hπK : (π : K) ≠ 0 := fun h ↦ hπ₀ (Subtype.ext h)
  have hhalfK : 2 * (half : K) = 1 := by
    have h := congrArg ι hhalf
    rwa [map_mul, map_ofNat, map_one, Subring.coe_subtype] at h
  have hinv : (half : K) = (2 : K)⁻¹ := eq_inv_of_mul_eq_one_right hhalfK
  have h₂ : ‖(2 : K)‖ = 1 :=
    (isUnit_unitClosedBall_iff_norm_eq_one (x := (2 : Subring.unitClosedBall K))).mp
      (IsUnit.of_mul_eq_one half hhalf)
  -- Divisibility by `π` in the closed unit ball gives norm at most `‖π‖` in `K`.
  have hdvd {a : Subring.unitClosedBall K} (ha : π ∣ a) : ‖(a : K)‖ ≤ ‖(π : K)‖ := by
    obtain ⟨c, rfl⟩ := ha
    rw [Subring.coe_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Subring.mem_unitClosedBall.mp c.property)
  have hcoeff (n : ℕ) :
      coeff n ((Y.map ι) ^ 2) = ((coeff n (Y ^ 2) : Subring.unitClosedBall K) : K) := by
    rw [← map_pow, coeff_map, Subring.coe_subtype]
  have hY₀K (n : ℕ) (hn : n < 2) : ‖coeff n ((Y.map ι) ^ 2)‖ ≤ ‖(π : K)‖ := by
    rw [hcoeff]
    exact hdvd (pow_two Y ▸ dvd_coeff_mul_of_dvd_constantCoeff hY₀ hY₀ hn)
  have hY₂K : ‖coeff 2 ((Y.map ι) ^ 2) - 1‖ ≤ ‖(π : K)‖ := by
    simpa only [hcoeff, AddSubgroupClass.coe_sub, OneMemClass.coe_one] using hdvd hY₂
  have hYK (n : ℕ) : ‖coeff n ((Y.map ι) ^ 2)‖ ≤ 1 := by
    rw [hcoeff]
    exact Subring.mem_unitClosedBall.mp (coeff n (Y ^ 2)).property
  let M := l • (Y ^ 2 - half • X ^ 2)
  have hM : M.map ι = (l : K) • ((Y.map ι) ^ 2 - (2 : K)⁻¹ • X ^ 2) := by
    simp only [M, smul_eq_C_mul, map_mul, map_C, map_sub, map_pow, map_X, ι, Subring.coe_subtype,
      hinv]
  have hb (n : ℕ) : ‖coeff n (F - M.map ι)‖ ≤ ‖(π : K)‖ := by
    rw [hM]
    exact norm_coeff_ramified_exponent_sub_le hπK hπ h₂
      (Subring.mem_unitClosedBall.mp l.property) hY₀K hY₂K hYK hrescale n
  exact exists_map_eq_and_C_dvd_sub_of_norm_coeff_le hb

end TauCeti
