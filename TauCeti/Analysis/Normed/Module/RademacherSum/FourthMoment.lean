/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fourth moments and sharpness of Rademacher comparison

The fourth power of the fourth moment of a real scalar Rademacher sum with coefficients
`aᵢ` is `3 (∑ aᵢ²)² - 2 ∑ aᵢ⁴`, that is, three times the fourth power of its second
moment minus twice the sum of the fourth powers of its coefficients.
For `n > 0` equal scalar coefficients normalized by the square root of their number,
this gives fourth power of the fourth moment `3 - 2 / n` and second moment one.

Consequently every uniform fourth-to-second Rademacher moment multiplier, even on
one fixed real seminormed space with nontrivial topology, has fourth power at least
three. These examples supply the lower bound in the sharp fourth-to-second comparison.

The scalar calculation reuses the noncommutative pairing expansion
`TauCeti.sum_sum_units_smul_mul_self_mul_mul_self`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Notes to §6.2, pp. 48–49.
-/

public noncomputable section

open Finset Filter
open scoped Topology

namespace TauCeti

/-- The exact fourth power of the fourth moment of a finite real scalar Rademacher sum. -/
theorem rademacherMoment_four_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    rademacherMoment 4 a ^ 4 = 3 * (∑ i, a i ^ 2) ^ 2 - 2 * ∑ i, a i ^ 4 := by
  have h := sum_sum_units_smul_mul_self_mul_mul_self a
  have hmid : ∑ i, a i * (∑ j, a j * a j) * a i = (∑ i, a i * a i) * ∑ j, a j * a j := by
    rw [sum_mul]; exact sum_congr rfl fun i _ ↦ by ring
  have hcross : ∑ i, ∑ j, a i * a j * (a i * a j) = (∑ i, a i * a i) * ∑ j, a j * a j := by
    rw [sum_mul_sum]; exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have hpow (z : ℝ) : z * z * (z * z) = ‖z‖ ^ 4 := by
    rw [Real.norm_eq_abs, (by decide : Even 4).pow_abs]; ring
  rw [hmid, hcross] at h
  simp_rw [hpow] at h
  have hm := rademacherMoment_rpow 4 a
  norm_num only [Real.rpow_ofNat] at hm
  rw [hm, expect_eq_sum_div_card, h]
  simp [nsmul_eq_mul, ← sq, (by decide : Even 4).pow_abs]
  ring

/-- The fourth power of the fourth moment for equal vector coefficients depends only on
their number and the norm of the common vector. -/
theorem rademacherMoment_four_const_pow {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    rademacherMoment 4 (fun _ : ι ↦ x) ^ 4 =
      (3 * (Fintype.card ι : ℝ) ^ 2 - 2 * Fintype.card ι) * ‖x‖ ^ 4 := by
  have h := rademacherMoment_smul_const (p := 4) (by norm_num) (fun _ : ι ↦ (1 : ℝ)) x
  simp only [one_smul] at h
  rw [h, mul_pow, rademacherMoment_four_pow]
  simp

/-- The fourth power of the fourth moment of `n` equal coefficients divided by `√n` is `3 - 2/n`,
multiplied by the fourth power of the vector's norm. -/
theorem rademacherMoment_four_inv_sqrt_smul_const_pow {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : E) {n : ℕ} (hn : 0 < n) :
    rademacherMoment 4 (fun _ : Fin n ↦ (Real.sqrt n)⁻¹ • x) ^ 4 =
      (3 - 2 / n) * ‖x‖ ^ 4 := by
  rw [rademacherMoment_four_const_pow, Fintype.card_fin, norm_smul, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow]
  have hs : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs4 : Real.sqrt (n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
    calc
      _ = (Real.sqrt (n : ℝ) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hs]
  rw [hs4]
  field_simp [hn']

/-- The second moment of `n` equal coefficients divided by `√n` is the norm of the
common vector. -/
theorem rademacherMoment_two_inv_sqrt_smul_const {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : E) {n : ℕ} (hn : 0 < n) :
    rademacherMoment 2 (fun _ : Fin n ↦ (Real.sqrt n)⁻¹ • x) = ‖x‖ := by
  rw [rademacherMoment_two, rademacherSecondMoment_const, Fintype.card_fin, norm_smul, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_inv_cancel_left₀ (by positivity)]

/-- The fourth powers of the fourth moments of normalized equal-coefficient sign sums
converge to three times the fourth power of the vector's norm. -/
theorem tendsto_rademacherMoment_four_inv_sqrt_smul_const_pow {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    Tendsto (fun n : ℕ ↦
      rademacherMoment 4 (fun _ : Fin (n + 1) ↦ (Real.sqrt (n + 1 : ℕ))⁻¹ • x) ^ 4)
      atTop (𝓝 (3 * ‖x‖ ^ 4)) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have h : Tendsto (fun n : ℕ ↦ (3 - 2 * ((n : ℝ) + 1)⁻¹) * ‖x‖ ^ 4)
      atTop (𝓝 ((3 - 2 * 0) * ‖x‖ ^ 4)) :=
    (tendsto_const_nhds.sub (hinv.const_mul 2)).mul_const _
  simp_rw [rademacherMoment_four_inv_sqrt_smul_const_pow x (Nat.succ_pos _)]
  simpa only [Nat.cast_succ, div_eq_mul_inv, mul_zero, sub_zero] using h

/-- Every fourth-to-second Rademacher comparison valid for all finite families in a fixed
real seminormed space with nontrivial topology has multiplier with fourth power at least three. -/
theorem three_le_pow_four_of_rademacherMoment_four_le_mul {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NontrivialTopology E] {C : ℝ}
    (hC : ∀ (n : ℕ) (x : Fin n → E),
      rademacherMoment 4 x ≤ C * rademacherMoment 2 x) :
    3 ≤ C ^ 4 := by
  obtain ⟨x, hx⟩ := exists_norm_eq E (by norm_num : (0 : ℝ) ≤ 1)
  have hbound (n : ℕ) := hC (n + 1)
    (fun _ : Fin (n + 1) ↦ (Real.sqrt (n + 1 : ℕ))⁻¹ • x)
  simp only [rademacherMoment_two_inv_sqrt_smul_const x (Nat.succ_pos _), hx, mul_one] at hbound
  have hlim := tendsto_rademacherMoment_four_inv_sqrt_smul_const_pow x
  rw [hx] at hlim
  norm_num only [one_pow, mul_one] at hlim
  exact le_of_tendsto hlim (.of_forall fun n ↦
    pow_le_pow_left₀ (rademacherMoment_nonneg _ _) (hbound n) 4)

end TauCeti
