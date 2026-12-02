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

For reciprocal Artin local factors at `z = Nv⁻ˢ`, this is the local
`1 + O(‖z‖)` estimate used to prove absolute convergence of the Euler product for
`Re(s) > 1` (Kedlaya, *Notes on analytic number theory*, §22.2).
-/

public section

open scoped BigOperators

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
  have hB : 1 ≤ (1 - θ)⁻¹ := le_of_max_le_left (max_one_norm_inv_one_sub_le hz hθ)
  have hf (i : ι) (hi : i ∈ s) : ‖(1 - α i * z)⁻¹‖ ≤ (1 - θ)⁻¹ :=
    le_of_max_le_right
      (max_one_norm_inv_one_sub_le ((norm_mul_le_of_norm_le_one_left (hα i hi) z).trans hz) hθ)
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
  have hB : 1 ≤ B := le_of_max_le_left (max_one_norm_inv_one_sub_le hz hθ)
  have hsmall (i : ι) (hi : i ∈ s) : ‖α i * z‖ ≤ ‖z‖ :=
    norm_mul_le_of_norm_le_one_left (hα i hi) z
  have hf (i : ι) (hi : i ∈ s) : ‖f i‖ ≤ B :=
    le_of_max_le_right (max_one_norm_inv_one_sub_le ((hsmall i hi).trans hz) hθ)
  have hdiff (i : ι) (hi : i ∈ s) : ‖f i - 1‖ ≤ B * ‖z‖ := by
    have hne : 1 - α i * z ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (prod_one_sub_mul_ne_zero α s hα (hz.trans_lt hθ)) i hi
    have hfactor : f i - 1 = f i * (α i * z) := by
      have hcancel : f i * (1 - α i * z) = 1 := by simp only [f, inv_mul_cancel₀ hne]
      simpa only [mul_sub, mul_one, sub_sub_cancel] using congrArg (f i - ·) hcancel.symm
    simpa only [← norm_mul, ← hfactor] using
      mul_le_mul (hf i hi) (hsmall i hi) (norm_nonneg _) (zero_le_one.trans hB)
  calc
    ‖∏ i ∈ s, f i - 1‖ ≤ B ^ (s.card - 1) * ∑ i ∈ s, ‖f i - 1‖ := by
      simpa only [Finset.prod_const_one] using norm_prod_sub_prod_le_pow_mul_sum_norm_sub s
        (b := fun _ ↦ (1 : K)) hf (fun _ _ ↦ by simpa only [norm_one] using hB)
    _ ≤ B ^ (s.card - 1) * ∑ _i ∈ s, B * ‖z‖ := by gcongr; exact hdiff _ ‹_›
    _ = s.card * ‖z‖ * B ^ s.card := by
      rw [Finset.sum_const, nsmul_eq_mul]
      cases s.card <;> simp only [Nat.cast_zero, Nat.succ_sub_one, pow_succ] <;> ring
    _ ≤ d * ‖z‖ * B ^ d := by gcongr

end TauCeti
