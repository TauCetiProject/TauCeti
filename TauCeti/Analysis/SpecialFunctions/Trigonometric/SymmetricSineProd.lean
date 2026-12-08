/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Algebra.BigOperators.SymmetricIcc

/-!
# Euler's sine product over symmetric ranges of integers

Euler's product `sin (π w) = π w ∏ (1 - w ^ 2 / k ^ 2)` (`Complex.tendsto_euler_sin_prod`), taken
at `w = β + ζ` and at `w = β` and divided, gives the limit of the products of the linear factors
`1 + ζ / (m + β)` over the symmetric ranges `-M ≤ m ≤ M`:
`∏ m ∈ Icc (-M) M, (1 + ζ / (m + β)) → sin (π (β + ζ)) / sin (π β)`. The product over all integers
`m` does not converge absolutely; the symmetric range pairs the factors at `m` and `-m`. The
limits are stated with `z = π ζ`, so that the factors are `1 + z / ((m + β) π)`.

## Main results

* `Finset.prod_Icc_one_add_div_intCast_add_mul`, `Finset.prod_Icc_ite_one_add_div_intCast`: the
  algebraic identities between the finite products, in a field of characteristic zero.
* `Complex.sin_ne_zero_of_im_ne_zero`, `Complex.cos_ne_zero_of_im_ne_zero`: the complex sine and
  cosine do not vanish off the real axis.
* `Complex.tendsto_prod_Icc_one_add_div_intCast_add_mul_pi`: the limit over `-M ≤ m ≤ M` is
  `sin (π β + z) / sin (π β)`, when `sin (π β) ≠ 0`.
* `Complex.tendsto_prod_Icc_one_sub_one_add_div_intCast_add_mul_pi`: the same limit over
  `1 - M ≤ m ≤ M`.
* `Complex.tendsto_prod_Icc_one_sub_one_add_div_intCast_sub_half_add_mul_pi`: with `m - 1 / 2` in
  place of `m`, over `1 - M ≤ m ≤ M`, the limit is `cos (π β + z) / cos (π β)`.
* `Complex.tendsto_prod_Icc_ite_one_add_div_intCast_mul_pi`: for `β = 0` and with the factor
  `m = 0` omitted, the limit is `sin z / z`.
-/

public section

open Finset Filter Topology
open scoped Real

namespace Finset

variable {K : Type*} [Field K]

/-- The product of `1 + ζ / (m + β)` over `-M ≤ m ≤ M`, times the `M`-th partial Euler product
for `β`, is the `M`-th partial Euler product for `β + ζ`. -/
theorem prod_Icc_one_add_div_intCast_add_mul [CharZero K] {β : K}
    (hβ : ∀ m : ℤ, (m : K) + β ≠ 0) (ζ : K) (M : ℕ) :
    (∏ m ∈ Icc (-(M : ℤ)) M, (1 + ζ / (m + β))) *
        (β * ∏ k ∈ range M, (1 - β ^ 2 / ((k : K) + 1) ^ 2)) =
      (β + ζ) * ∏ k ∈ range M, (1 - (β + ζ) ^ 2 / ((k : K) + 1) ^ 2) := by
  induction M with
  | zero =>
    have h0 : β ≠ 0 := by simpa using hβ 0
    simp only [Nat.cast_zero, neg_zero, Icc_self, prod_singleton, Int.cast_zero, zero_add,
      range_zero, prod_empty, mul_one]
    field_simp
  | succ M ih =>
    have h1 : -((M : K) + 1) + β ≠ 0 := by simpa using hβ (-((M : ℤ) + 1))
    have h2 : (M : K) + 1 + β ≠ 0 := by simpa using hβ ((M : ℤ) + 1)
    have h3 : (M : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero M
    have hid : (1 + ζ / (-((M : K) + 1) + β)) * (1 + ζ / ((M : K) + 1 + β)) *
        (1 - β ^ 2 / ((M : K) + 1) ^ 2) = 1 - (β + ζ) ^ 2 / ((M : K) + 1) ^ 2 := by
      field_simp
      ring
    rw [Nat.cast_succ, prod_Icc_neg_natCast_succ, prod_range_succ, prod_range_succ]
    push_cast
    linear_combination ((1 + ζ / (-((M : K) + 1) + β)) * (1 + ζ / ((M : K) + 1 + β)) *
        (1 - β ^ 2 / ((M : K) + 1) ^ 2)) * ih +
      ((β + ζ) * ∏ k ∈ range M, (1 - (β + ζ) ^ 2 / ((k : K) + 1) ^ 2)) * hid

/-- The product of `1 + ζ / m` over the nonzero `m` with `-M ≤ m ≤ M` is the product of
`1 - ζ ^ 2 / (k + 1) ^ 2` over `k < M`. -/
theorem prod_Icc_ite_one_add_div_intCast (ζ : K) (M : ℕ) :
    ∏ m ∈ Icc (-(M : ℤ)) M, (if m = 0 then 1 else 1 + ζ / (m : K)) =
      ∏ k ∈ range M, (1 - ζ ^ 2 / ((k : K) + 1) ^ 2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hM1 : (M : ℤ) + 1 ≠ 0 := by omega
    have hM2 : -((M : ℤ) + 1) ≠ 0 := by omega
    have key (a : K) : (1 + ζ / -a) * (1 + ζ / a) = 1 - ζ ^ 2 / a ^ 2 := by
      rw [div_neg, ← div_pow]
      ring
    rw [Nat.cast_succ, prod_Icc_neg_natCast_succ, prod_range_succ, ih, ite_eq_right hM1,
      ite_eq_right hM2]
    push_cast
    rw [key]

end Finset

namespace Complex

/-- The complex sine does not vanish off the real axis. -/
theorem sin_ne_zero_of_im_ne_zero {w : ℂ} (h : w.im ≠ 0) : sin w ≠ 0 := by
  rw [Ne, sin_eq_zero_iff]
  rintro ⟨k, rfl⟩
  simp at h

/-- The complex cosine does not vanish off the real axis. -/
theorem cos_ne_zero_of_im_ne_zero {w : ℂ} (h : w.im ≠ 0) : cos w ≠ 0 := by
  rw [← sin_add_pi_div_two]
  refine sin_ne_zero_of_im_ne_zero ?_
  simpa using h

/-- If `sin (π β) ≠ 0` then `β` is not an integer: `m + β ≠ 0` for every integer `m`. -/
theorem intCast_add_ne_zero_of_sin_pi_mul_ne_zero {β : ℂ} (hβ : sin (π * β) ≠ 0) (m : ℤ) :
    (m : ℂ) + β ≠ 0 := by
  intro h
  refine hβ ?_
  rw [eq_neg_of_add_eq_zero_right h, ← Int.cast_neg, mul_comm]
  exact sin_int_mul_pi _

/-- **Euler's sine product over a symmetric range.** If `sin (π β) ≠ 0`, the products of
`1 + z / ((m + β) π)` over `-M ≤ m ≤ M` tend to `sin (π β + z) / sin (π β)`. -/
theorem tendsto_prod_Icc_one_add_div_intCast_add_mul_pi {β : ℂ} (hβ : sin (π * β) ≠ 0) (z : ℂ) :
    Tendsto (fun M : ℕ ↦ ∏ m ∈ Icc (-(M : ℤ)) M, (1 + z / ((m + β) * π))) atTop
      (𝓝 (sin (π * β + z) / sin (π * β))) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have harg : (π : ℂ) * (β + z / π) = π * β + z := by rw [mul_add, mul_div_cancel₀ _ hπ]
  have hlim := (tendsto_euler_sin_prod (β + z / π)).div (tendsto_euler_sin_prod β) hβ
  rw [harg] at hlim
  refine hlim.congr' ?_
  filter_upwards [(tendsto_euler_sin_prod β).eventually_ne hβ] with M hM
  have hkey := prod_Icc_one_add_div_intCast_add_mul
    (intCast_add_ne_zero_of_sin_pi_mul_ne_zero hβ) (z / π) M
  simp only [div_div, mul_comm (π : ℂ)] at hkey
  rw [Pi.div_apply, div_eq_iff hM, ← harg]
  linear_combination (-(π : ℂ)) * hkey

/-- If `sin (π β) ≠ 0`, the products of `1 + z / ((m + β) π)` over `1 - M ≤ m ≤ M` tend to
`sin (π β + z) / sin (π β)`: the factor at `m = -M` tends to `1`. -/
theorem tendsto_prod_Icc_one_sub_one_add_div_intCast_add_mul_pi {β : ℂ} (hβ : sin (π * β) ≠ 0)
    (z : ℂ) :
    Tendsto (fun M : ℕ ↦ ∏ m ∈ Icc (1 - (M : ℤ)) M, (1 + z / ((m + β) * π))) atTop
      (𝓝 (sin (π * β + z) / sin (π * β))) := by
  -- the factor at `m = -M` tends to `1`
  have hnorm : Tendsto (fun M : ℕ ↦ ‖(((-(M : ℤ) : ℤ) : ℂ) + β) * π‖) atTop atTop := by
    refine tendsto_atTop_mono (fun M ↦ ?_) ((tendsto_atTop_add_const_right _ (-‖β‖)
      tendsto_natCast_atTop_atTop).atTop_mul_const Real.pi_pos)
    have h := norm_sub_norm_le (((-(M : ℤ) : ℤ) : ℂ)) (-β)
    rw [sub_neg_eq_add, norm_neg, Int.cast_neg, Int.cast_natCast, norm_neg, norm_natCast] at h
    rw [Int.cast_neg, Int.cast_natCast, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact mul_le_mul_of_nonneg_right h Real.pi_pos.le
  have hf : Tendsto (fun M : ℕ ↦ 1 + z / ((((-(M : ℤ) : ℤ) : ℂ) + β) * π)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := z)).mul
      (tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 hnorm))
    simpa only [Function.comp_def, mul_zero, add_zero, div_eq_mul_inv] using
      (tendsto_const_nhds (x := (1 : ℂ))).add h
  have hlim := (tendsto_prod_Icc_one_add_div_intCast_add_mul_pi hβ z).div hf one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hf.eventually_ne one_ne_zero] with M hM
  rw [Pi.div_apply, prod_Icc_neg_natCast_eq_mul_prod_Icc_one_sub, mul_div_cancel_left₀ _ hM]

/-- If `cos (π β) ≠ 0`, the products of `1 + z / ((m - 1 / 2 + β) π)` over `1 - M ≤ m ≤ M` tend to
`cos (π β + z) / cos (π β)`. -/
theorem tendsto_prod_Icc_one_sub_one_add_div_intCast_sub_half_add_mul_pi {β : ℂ}
    (hβ : cos (π * β) ≠ 0) (z : ℂ) :
    Tendsto (fun M : ℕ ↦ ∏ m ∈ Icc (1 - (M : ℤ)) M, (1 + z / ((m - 1 / 2 + β) * π))) atTop
      (𝓝 (cos (π * β + z) / cos (π * β))) := by
  have harg : (π : ℂ) * (β - 1 / 2) = π * β - π / 2 := by ring
  have hs : sin (π * (β - 1 / 2)) ≠ 0 := by
    rw [harg, sin_sub_pi_div_two]
    exact neg_ne_zero.2 hβ
  have h := tendsto_prod_Icc_one_sub_one_add_div_intCast_add_mul_pi hs z
  rw [harg, sub_add_eq_add_sub, sin_sub_pi_div_two, sin_sub_pi_div_two, neg_div_neg_eq] at h
  refine h.congr fun M ↦ prod_congr rfl fun m _ ↦ ?_
  rw [add_sub_assoc', sub_add_eq_add_sub]

/-- For `z ≠ 0`, the products of `1 + z / (m π)` over the nonzero `m` with `-M ≤ m ≤ M` tend to
`sin z / z`. -/
theorem tendsto_prod_Icc_ite_one_add_div_intCast_mul_pi {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun M : ℕ ↦ ∏ m ∈ Icc (-(M : ℤ)) M, (if m = 0 then 1 else 1 + z / ((m : ℂ) * π)))
      atTop (𝓝 (sin z / z)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := (tendsto_euler_sin_prod (z / π)).div_const z
  rw [mul_div_cancel₀ _ hπ] at h
  refine h.congr fun M ↦ ?_
  have hkey := prod_Icc_ite_one_add_div_intCast (z / π) M
  simp only [div_div, mul_comm (π : ℂ)] at hkey
  rw [hkey, mul_div_cancel_left₀ _ hz]

end Complex
