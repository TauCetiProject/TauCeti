/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Uniform bounds for finite Artin factors

The estimates `TauCeti.ArtinRep.prod_one_sub_inv_norm_le` and
`TauCeti.ArtinRep.prod_one_sub_inv_sub_one_norm_le` bound a reciprocal Euler factor and
its deviation from `1`. The hypotheses allow coefficients of norm at most one, in particular
the unit-modulus eigenvalues of finite-order complex operators. The deviation estimate uses
`TauCeti.norm_prod_sub_prod_le_pow_mul_sum_norm_sub` to compare with the product of ones.

See Kedlaya, *Analytic number theory*, §22.2, for the use of local estimates of this form.
-/

public section

namespace TauCeti.ArtinRep

/-- If `x` lies in the disk of radius `θ < 1`, then the inverse of `1 - x` has norm at most
`(1 - θ)⁻¹`. -/
theorem norm_one_sub_inv_le {R : Type*} [NormedDivisionRing R] {x : R} {θ : ℝ}
    (hx : ‖x‖ ≤ θ) (hθ : θ < 1) : ‖(1 - x)⁻¹‖ ≤ (1 - θ)⁻¹ := by
  have hpos : 0 < 1 - θ := sub_pos.mpr hθ
  have hlower : 1 - θ ≤ ‖1 - x‖ := by
    calc
      1 - θ ≤ 1 - ‖x‖ := sub_le_sub_left hx _
      _ ≤ ‖1 - x‖ := by simpa only [norm_one] using norm_sub_norm_le 1 x
  rw [norm_inv]
  exact (inv_le_inv₀ (hpos.trans_le hlower) hpos).mpr hlower

/-- A product of at most `d` reciprocal factors `(1 - α i * z)⁻¹` has norm at most
`((1 - θ)⁻¹)^d` when the coefficients have norm at most one and `‖z‖ ≤ θ < 1`. -/
theorem prod_one_sub_inv_norm_le {ι : Type*} {s : Finset ι}
    {R : Type*} [NormedField R] {α : ι → R} {z : R} {θ : ℝ} {d : ℕ}
    (hα : ∀ i ∈ s, ‖α i‖ ≤ 1) (hz : ‖z‖ ≤ θ) (hθ : θ < 1) (hd : s.card ≤ d) :
    ‖∏ i ∈ s, (1 - α i * z)⁻¹‖ ≤ (1 - θ)⁻¹ ^ d := by
  have hpos : 0 < 1 - θ := sub_pos.mpr hθ
  have hbase : 1 ≤ (1 - θ)⁻¹ :=
    (one_le_inv₀ hpos).mpr (sub_le_self _ ((norm_nonneg z).trans hz))
  have hfactor (i : ι) (hi : i ∈ s) : ‖(1 - α i * z)⁻¹‖ ≤ (1 - θ)⁻¹ := by
    have hmul : ‖α i * z‖ ≤ θ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hα i hi)).trans hz
    exact norm_one_sub_inv_le hmul hθ
  calc
    ‖∏ i ∈ s, (1 - α i * z)⁻¹‖ = ∏ i ∈ s, ‖(1 - α i * z)⁻¹‖ := norm_prod _ _
    _ ≤ ∏ _i ∈ s, (1 - θ)⁻¹ := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfactor
    _ = (1 - θ)⁻¹ ^ s.card := Finset.prod_const _
    _ ≤ (1 - θ)⁻¹ ^ d := pow_le_pow_right₀ hbase hd

/-- Under the same disk and coefficient bounds, with at most `d` factors, the reciprocal
product differs from `1` by at most `d * ‖z‖ * ((1 - θ)⁻¹)^d`. -/
theorem prod_one_sub_inv_sub_one_norm_le {ι : Type*} {s : Finset ι}
    {R : Type*} [NormedField R] {α : ι → R} {z : R} {θ : ℝ} {d : ℕ}
    (hα : ∀ i ∈ s, ‖α i‖ ≤ 1) (hz : ‖z‖ ≤ θ) (hθ : θ < 1) (hd : s.card ≤ d) :
    ‖(∏ i ∈ s, (1 - α i * z)⁻¹) - 1‖ ≤ d * ‖z‖ * (1 - θ)⁻¹ ^ d := by
  have hpos : 0 < 1 - θ := sub_pos.mpr hθ
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.prod_empty, sub_self, norm_zero]
    positivity
  let q := (1 - θ)⁻¹
  let a (i : ι) := (1 - α i * z)⁻¹
  have hq : 1 ≤ q :=
    (one_le_inv₀ hpos).mpr (sub_le_self _ ((norm_nonneg z).trans hz))
  have ha (i : ι) (hi : i ∈ s) : ‖a i‖ ≤ q := by
    simpa only [a, q, Finset.prod_singleton, pow_one] using
      prod_one_sub_inv_norm_le (s := {i}) (α := α) (d := 1)
        (fun j hj ↦ (Finset.mem_singleton.mp hj).symm ▸ hα i hi) hz hθ (by simp)
  have hdev (i : ι) (hi : i ∈ s) : ‖a i - 1‖ ≤ ‖z‖ * q := by
    have hx : ‖α i * z‖ ≤ ‖z‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hα i hi)
    have hne : 1 - α i * z ≠ 0 := one_sub_ne_zero_of_norm_lt_one (hx.trans_lt (hz.trans_lt hθ))
    have hac : a i * (1 - α i * z) = 1 := inv_mul_cancel₀ hne
    rw [← hac, mul_one_sub, sub_sub_cancel, norm_mul, mul_comm]
    exact mul_le_mul hx (ha i hi) (norm_nonneg _) (norm_nonneg _)
  have hb (i : ι) (_hi : i ∈ s) : ‖(1 : R)‖ ≤ q := norm_one.trans_le hq
  have hcard : (s.card : ℝ) ≤ d := Nat.cast_le.mpr hd
  have hpow : q ^ s.card ≤ q ^ d := pow_le_pow_right₀ hq hd
  calc
    ‖(∏ i ∈ s, a i) - 1‖ ≤ q ^ (s.card - 1) * ∑ i ∈ s, ‖a i - 1‖ := by
      simpa only [Finset.prod_const_one] using norm_prod_sub_prod_le_pow_mul_sum_norm_sub s ha hb
    _ ≤ q ^ (s.card - 1) * (s.card * (‖z‖ * q)) := by
      gcongr
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hdev
    _ = s.card * ‖z‖ * (q ^ (s.card - 1) * q) := by ring
    _ = s.card * ‖z‖ * q ^ s.card := by rw [← pow_succ, Nat.sub_add_cancel hs.card_pos]
    _ ≤ d * ‖z‖ * q ^ d := by gcongr

end TauCeti.ArtinRep
