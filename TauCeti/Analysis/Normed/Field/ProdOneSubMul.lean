/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Normed.Field.Inversion
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Bounds for reciprocals of finite products of `1 - α i * z`

`prod_one_sub_mul_ne_zero` gives nonvanishing on the open unit ball.
`norm_inv_prod_one_sub_mul_le` gives a uniform bound on the reciprocal for at most `d`
factors on each closed ball of radius `θ < 1`, and
`norm_inv_prod_one_sub_mul_sub_one_le` bounds its deviation from `1` by a constant times
`‖z‖` on the same ball. These bounds assume `‖α i‖ ≤ 1` for every factor.
Its single-factor case `norm_inv_one_sub_sub_one_le` says `‖(1 - z)⁻¹ - 1‖ ≤ 2 * ‖z‖`
for `‖z‖ ≤ 1 / 2`.

For reciprocal Artin local factors at `z = Nv⁻ˢ`, this is the local
`1 + O(‖z‖)` estimate used to prove absolute convergence of the Euler product for
`Re(s) > 1` (Kedlaya, *Notes on analytic number theory*, §22.2).
-/

public section

open scoped BigOperators
open Metric

namespace TauCeti

/-- In a nontrivial normed commutative ring, if `‖α i‖ ≤ 1` for every `i ∈ s` and
`‖z‖ < 1`, the product of `1 - α i * z` over `s` is nonzero. -/
theorem prod_one_sub_mul_ne_zero {ι R : Type*} [NormedCommRing R] [Nontrivial R]
    (α : ι → R) (s : Finset ι) (hα : ∀ i ∈ s, ‖α i‖ ≤ 1) {z : R} (hz : ‖z‖ < 1) :
    (∏ i ∈ s, (1 - α i * z)) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (one_ne_zero : (1 : R) ≠ 0)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, sub_mul, one_mul]
    intro heq
    have hp : 0 < ‖∏ j ∈ s, (1 - α j * z)‖ :=
      norm_pos_iff.mpr (ih fun j hj ↦ hα j (Finset.mem_insert_of_mem hj))
    have hi' : ‖α i * z‖ < 1 :=
      (norm_mul_le_of_norm_le_one_left (hα i (Finset.mem_insert_self _ _)) z).trans_lt hz
    have hlt : ‖(α i * z) * ∏ j ∈ s, (1 - α j * z)‖ < ‖∏ j ∈ s, (1 - α j * z)‖ :=
      (norm_mul_le _ _).trans_lt (mul_lt_of_lt_one_left hp hi')
    exact hlt.ne (congrArg norm (sub_eq_zero.mp heq).symm)

/-- For at most `d` factors with coefficients of norm at most `1`, the inverse of the
product of `1 - α i * z` has norm at most `(1 - θ)⁻¹ ^ d` when `‖z‖ ≤ θ < 1`. -/
theorem norm_inv_prod_one_sub_mul_le {ι K : Type*} [NormedField K]
    (α : ι → K) (s : Finset ι) {d : ℕ} (hd : s.card ≤ d)
    (hα : ∀ i ∈ s, ‖α i‖ ≤ 1) {z : K} {θ : ℝ} (hz : ‖z‖ ≤ θ) (hθ : θ < 1) :
    ‖(∏ i ∈ s, (1 - α i * z))⁻¹‖ ≤ (1 - θ)⁻¹ ^ d := by
  have hB : 1 ≤ (1 - θ)⁻¹ :=
    (one_le_inv₀ (sub_pos.mpr hθ)).2 (sub_le_self _ ((norm_nonneg z).trans hz))
  have hr : θ < ‖(1 : K) - 0‖ := by simpa only [sub_zero, norm_one] using hθ
  have hf (i : ι) (hi : i ∈ s) : ‖(1 - α i * z)⁻¹‖ ≤ (1 - θ)⁻¹ := by
    have h : ‖α i * z‖ ≤ θ := (norm_mul_le_of_norm_le_one_left (hα i hi) z).trans hz
    simpa only [sub_zero, norm_one] using
      norm_inv_sub_le_of_mem_closedBall (mem_closedBall_zero_iff.mpr h) hr
  rw [← Finset.prod_inv_distrib, norm_prod]
  calc
    _ ≤ ∏ _i ∈ s, (1 - θ)⁻¹ := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hf
    _ ≤ (1 - θ)⁻¹ ^ d := by rw [Finset.prod_const]; exact pow_le_pow_right₀ hB hd

/-- For at most `d` factors with coefficients of norm at most `1` and `‖z‖ ≤ θ < 1`, the
reciprocal of the product of `1 - α i * z` differs from `1` by at most
`d * ‖z‖ * (1 - θ)⁻¹ ^ d` in norm. -/
theorem norm_inv_prod_one_sub_mul_sub_one_le {ι K : Type*} [NormedField K]
    (α : ι → K) (s : Finset ι) {d : ℕ} (hd : s.card ≤ d)
    (hα : ∀ i ∈ s, ‖α i‖ ≤ 1) {z : K} {θ : ℝ} (hz : ‖z‖ ≤ θ) (hθ : θ < 1) :
    ‖(∏ i ∈ s, (1 - α i * z))⁻¹ - 1‖ ≤ d * ‖z‖ * (1 - θ)⁻¹ ^ d := by
  rw [← Finset.prod_inv_distrib]
  let B : ℝ := (1 - θ)⁻¹
  let f (i : ι) : K := (1 - α i * z)⁻¹
  have hB : 1 ≤ B :=
    (one_le_inv₀ (sub_pos.mpr hθ)).2 (sub_le_self _ ((norm_nonneg z).trans hz))
  have hsmall (i : ι) (hi : i ∈ s) : ‖α i * z‖ ≤ ‖z‖ :=
    norm_mul_le_of_norm_le_one_left (hα i hi) z
  have hr : θ < ‖(1 : K) - 0‖ := by simpa only [sub_zero, norm_one] using hθ
  have hf (i : ι) (hi : i ∈ s) : ‖f i‖ ≤ B := by
    simpa only [sub_zero, norm_one] using
      norm_inv_sub_le_of_mem_closedBall (mem_closedBall_zero_iff.mpr ((hsmall i hi).trans hz)) hr
  have hdiff (i : ι) (hi : i ∈ s) : ‖f i - 1‖ ≤ B * ‖z‖ := by
    have hne : 1 - α i * z ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (prod_one_sub_mul_ne_zero α s hα (hz.trans_lt hθ)) i hi
    have hcancel : (1 - α i * z) * f i = 1 := mul_inv_cancel₀ hne
    have hfactor : f i - 1 = α i * z * f i := calc
      f i - 1 = f i - (1 - α i * z) * f i := by rw [hcancel]
      _ = α i * z * f i := by ring
    rw [hfactor, norm_mul, mul_comm B]
    exact mul_le_mul (hsmall i hi) (hf i hi) (norm_nonneg _) (norm_nonneg z)
  calc
    ‖∏ i ∈ s, f i - 1‖ ≤ B ^ (s.card - 1) * ∑ i ∈ s, ‖f i - 1‖ := by
      simpa only [Finset.prod_const_one] using norm_prod_sub_prod_le_pow_mul_sum_norm_sub s
        (b := fun _ ↦ (1 : K)) hf (fun _ _ ↦ by simpa only [norm_one] using hB)
    _ ≤ B ^ (s.card - 1) * ∑ _i ∈ s, B * ‖z‖ := by gcongr; exact hdiff _ ‹_›
    _ = s.card * ‖z‖ * B ^ s.card := by
      rw [Finset.sum_const, nsmul_eq_mul]
      cases s.card <;> simp only [Nat.cast_zero, Nat.succ_sub_one, pow_succ] <;> ring
    _ ≤ d * ‖z‖ * B ^ d := by gcongr

/-- In a normed field, if `‖z‖ ≤ 1 / 2` then `(1 - z)⁻¹` differs from `1` by at most `2 * ‖z‖`.
This is the single-factor case of `norm_inv_prod_one_sub_mul_sub_one_le` with `θ = 1 / 2`. -/
theorem norm_inv_one_sub_sub_one_le {K : Type*} [NormedField K] {z : K} (hz : ‖z‖ ≤ 1 / 2) :
    ‖(1 - z)⁻¹ - 1‖ ≤ 2 * ‖z‖ := by
  have h := norm_inv_prod_one_sub_mul_sub_one_le (fun _ : Unit ↦ (1 : K)) {()} le_rfl
    (fun _ _ ↦ norm_one.le) hz (by norm_num)
  norm_num at h
  linarith

end TauCeti
