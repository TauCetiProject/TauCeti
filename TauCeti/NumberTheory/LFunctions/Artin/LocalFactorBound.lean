/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Uniform bounds for finite Artin local factors

The theorem `prod_one_sub_mul_ne_zero_and_norm_inv_le_and_norm_inv_sub_one_le` gives
uniform control of the reciprocals of finite Artin Euler factors
`∏ (1 - αⱼ p⁻ˢ)` with unit-modulus eigenvalues, yielding the local `1 + O(p⁻ˢ)` estimate.
-/

public section

open scoped BigOperators

namespace TauCeti.LFunctions.Artin

/-- For at most `d` indices with `‖α i‖ ≤ 1`, the product of `1 - α i * z` is nonzero when
`‖z‖ ≤ θ < 1`; its inverse and the inverse's deviation from `1` are bounded uniformly in `α`.
This applies to unit-modulus Frobenius eigenvalues (Kedlaya, *Notes on analytic number theory*,
§22.2). -/
theorem prod_one_sub_mul_ne_zero_and_norm_inv_le_and_norm_inv_sub_one_le
    {ι K : Type*} [NormedField K]
    (α : ι → K) (s : Finset ι) {d : ℕ} (hd : s.card ≤ d)
    (hα : ∀ i ∈ s, ‖α i‖ ≤ 1) {z : K} {θ : ℝ} (hz : ‖z‖ ≤ θ) (hθ : θ < 1) :
    (∏ i ∈ s, (1 - α i * z)) ≠ 0 ∧
      ‖(∏ i ∈ s, (1 - α i * z))⁻¹‖ ≤ (1 - θ)⁻¹ ^ d ∧
      ‖(∏ i ∈ s, (1 - α i * z))⁻¹ - 1‖ ≤ d * ‖z‖ * (1 - θ)⁻¹ ^ d := by
  let B : ℝ := (1 - θ)⁻¹
  let f (i : ι) : K := (1 - α i * z)⁻¹
  have hpos : 0 < 1 - θ := sub_pos.mpr hθ
  have hB : 1 ≤ B := (one_le_inv₀ hpos).2 (by linarith [norm_nonneg z])
  have hsmall (i : ι) (hi : i ∈ s) : ‖α i * z‖ ≤ ‖z‖ := by
    simpa only [norm_mul] using mul_le_of_le_one_left (norm_nonneg z) (hα i hi)
  have hlower (i : ι) (hi : i ∈ s) : 1 - θ ≤ ‖1 - α i * z‖ := by
    linarith only [hz, hsmall i hi, norm_le_norm_sub_add (1 : K) (α i * z), norm_one (α := K)]
  have hne (i : ι) (hi : i ∈ s) : 1 - α i * z ≠ 0 :=
    norm_pos_iff.mp (hpos.trans_le (hlower i hi))
  have hf (i : ι) (hi : i ∈ s) : ‖f i‖ ≤ B := by
    simpa only [f, norm_inv] using
      (inv_le_inv₀ (hpos.trans_le (hlower i hi)) hpos).2 (hlower i hi)
  have hpow_le : B ^ s.card ≤ B ^ d := pow_le_pow_right₀ hB hd
  refine ⟨Finset.prod_ne_zero_iff.mpr hne, ?_, ?_⟩ <;> rw [← Finset.prod_inv_distrib]
  · calc
      ‖∏ i ∈ s, f i‖ = ∏ i ∈ s, ‖f i‖ := norm_prod _ _
      _ ≤ ∏ _i ∈ s, B := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hf
      _ ≤ B ^ d := by simpa only [Finset.prod_const] using hpow_le
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp only [hs, Finset.prod_empty, sub_self, norm_zero]; positivity
  have hdiff (i : ι) (hi : i ∈ s) : ‖f i - 1‖ ≤ B * ‖z‖ := by
    have hfactor : f i - 1 = α i * z * f i := by
      have hcancel : (1 - α i * z) * f i = 1 := mul_inv_cancel₀ (hne i hi)
      rw [← hcancel, sub_mul, one_mul, sub_sub_cancel]
    calc
      ‖f i - 1‖ = ‖α i * z‖ * ‖f i‖ := by rw [hfactor, norm_mul]
      _ ≤ B * ‖z‖ := by grw [hsmall i hi, hf i hi]; rw [mul_comm B]
  calc
    ‖∏ i ∈ s, f i - 1‖ ≤ B ^ (s.card - 1) * ∑ i ∈ s, ‖f i - 1‖ := by
      simpa only [Finset.prod_const_one] using
        norm_prod_sub_prod_le_pow_mul_sum_norm_sub s (b := fun _ ↦ (1 : K)) hf
          (fun _ _ ↦ by simpa only [norm_one] using hB)
    _ ≤ B ^ (s.card - 1) * ∑ _i ∈ s, B * ‖z‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdiff) (by positivity)
    _ = s.card * ‖z‖ * B ^ s.card := by
      have hpow : B ^ (s.card - 1) * B = B ^ s.card := by
        rw [← pow_succ, Nat.sub_add_cancel (Finset.card_pos.mpr hs)]
      rw [Finset.sum_const, nsmul_eq_mul, ← hpow]
      ring
    _ ≤ d * ‖z‖ * B ^ d := by gcongr

end TauCeti.LFunctions.Artin
