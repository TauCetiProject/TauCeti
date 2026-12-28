/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ExpForm

/-!
# Sine factors for the unit-circle Markov trace

For the real projection parameter `x` and angle `φ`, `TauCeti.sinFactor φ x k` is
`2 * cos φ * sin (k * φ) * x - sin (((k : ℝ) - 1) * φ)`.
It occurs in the index symmetrizer trace at `Q = exp (2 i φ)`. These identities and inequalities
are used in Wenzl's classification in
`TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.UnitCircle`.

## Main results

* `TauCeti.sinFactor_eq`, `TauCeti.sinFactor_zero` and `TauCeti.sinFactor_one` give evaluations of
  the factor, and `TauCeti.sin_mul_sinFactor_add` relates it at `x` and `1 - x`.
* `TauCeti.eq_zero_or_eq_one_of_prod_sinFactor_nonneg` forces `x = 0` or `x = 1` when the
  initial products at both parameters are nonnegative, with `sin (k * φ) > 0` for `0 < k < l`
  and `sin (l * φ) < 0` at `l ≥ 4`.
* `TauCeti.star_geom_sum_mul_one_add_mul_sin_mul_sin` rewrites the geometric-sum expression for
  the symmetrizer trace factor as a product of two real factors.
-/

public section

namespace TauCeti

open Finset Real

/-- The sine factor `2 * cos φ * sin (k * φ) * x - sin (((k : ℝ) - 1) * φ)`,
written with the last sine expanded. -/
noncomputable def sinFactor (φ x : ℝ) (k : ℕ) : ℝ :=
  sin (k * φ) * cos φ * (2 * x - 1) + cos (k * φ) * sin φ

/-- The sine factor in expanded form. -/
theorem sinFactor_def (φ x : ℝ) (k : ℕ) :
    sinFactor φ x k = sin (k * φ) * cos φ * (2 * x - 1) + cos (k * φ) * sin φ := by
  rw [sinFactor]

/-- The sine factor in terms of the sine at the preceding angle. -/
theorem sinFactor_eq (φ x : ℝ) (k : ℕ) :
    sinFactor φ x k = 2 * cos φ * sin (k * φ) * x - sin (((k : ℝ) - 1) * φ) := by
  rw [sinFactor, sub_mul, one_mul, sin_sub]
  ring

/-- The value of the sine factor at index zero. -/
@[simp] theorem sinFactor_zero (φ x : ℝ) : sinFactor φ x 0 = sin φ := by
  simp [sinFactor]

/-- The value of the sine factor at index one. -/
@[simp] theorem sinFactor_one (φ x : ℝ) : sinFactor φ x 1 = sin (2 * φ) * x := by
  rw [sinFactor, sin_two_mul, Nat.cast_one, one_mul]
  ring

/-- The factors at complementary parameters satisfy
`sin (k * φ) * sinFactor φ (1 - x) j + sin (j * φ) * sinFactor φ x k =
sin φ * sin ((j + k) * φ)`. -/
theorem sin_mul_sinFactor_add (φ x : ℝ) (j k : ℕ) :
    sin (k * φ) * sinFactor φ (1 - x) j + sin (j * φ) * sinFactor φ x k =
      sin φ * sin ((j + k : ℕ) * φ) := by
  rw [Nat.cast_add, add_mul, sin_add, sinFactor, sinFactor]
  ring

variable {φ x : ℝ} {l : ℕ}

/-- If the `k`-th factor of `x` vanishes for some `2 ≤ k ≤ l - 2`, then the factor of `1 - x`
at index `l - k` is negative, so the products for `1 - x` cannot all be nonnegative. -/
private theorem sinFactor_ne_zero (hpos : ∀ k : ℕ, 0 < k → k < l → 0 < sin (k * φ))
    (hneg : sin (l * φ) < 0)
    (h : ∀ n, 0 ≤ ∏ k ∈ range n, sin ((k + 1 : ℕ) * φ) * sinFactor φ (1 - x) k)
    {k : ℕ} (hk : 2 ≤ k) (hkl : k + 2 ≤ l) : sinFactor φ x k ≠ 0 := by
  intro h0
  have hφ : 0 < sin φ := by simpa using hpos 1 one_pos (by omega)
  have hsk := hpos k (by omega) (by omega)
  have hF (j : ℕ) :
      sin (k * φ) * sinFactor φ (1 - x) j = sin φ * sin ((j + k : ℕ) * φ) := by
    rw [← sin_mul_sinFactor_add φ x, h0, mul_zero, add_zero]
  have hlast : sin (k * φ) * sinFactor φ (1 - x) (l - k) < 0 := by
    rw [hF, Nat.sub_add_cancel (by omega)]
    exact mul_neg_of_pos_of_neg hφ hneg
  have hlast' : sinFactor φ (1 - x) (l - k) < 0 := (pos_iff_neg_of_mul_neg hlast).1 hsk
  have hfac := pos_of_prod_range_nonneg_of_forall_ne_zero (fun n _ ↦ h n) (m := l - k + 1)
    (fun j hj ↦ ?_) (Nat.lt_succ_self _)
  · exact hfac.not_gt (mul_neg_of_pos_of_neg (hpos _ (by omega) (by omega)) hlast')
  · refine mul_ne_zero (hpos _ (by omega) (by omega)).ne' ?_
    rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj'
    · exact hlast'.ne
    · refine right_ne_zero_of_mul (a := sin (k * φ)) ?_
      rw [hF]
      exact (mul_pos hφ (hpos _ (by omega) (by omega))).ne'

/-- If `l ≥ 4`, `sin (k * φ) > 0` for `0 < k < l`, and `sin (l * φ) < 0`, then nonnegativity
of all initial products of `sin ((k + 1) * φ) * sinFactor φ x k` and of
`sin ((k + 1) * φ) * sinFactor φ (1 - x) k` forces `x = 0` or `x = 1`. -/
theorem eq_zero_or_eq_one_of_prod_sinFactor_nonneg (hl : 4 ≤ l)
    (hpos : ∀ k : ℕ, 0 < k → k < l → 0 < sin (k * φ)) (hneg : sin (l * φ) < 0)
    (h₁ : ∀ n, 0 ≤ ∏ k ∈ range n, sin ((k + 1 : ℕ) * φ) * sinFactor φ x k)
    (h₂ : ∀ n, 0 ≤ ∏ k ∈ range n, sin ((k + 1 : ℕ) * φ) * sinFactor φ (1 - x) k) :
    x = 0 ∨ x = 1 := by
  have hφ : 0 < sin φ := by simpa using hpos 1 one_pos (by omega)
  have hφ₂ : 0 < sin (2 * φ) := by simpa using hpos 2 two_pos (by omega)
  by_contra! hx
  -- Otherwise no factor with index at most `l - 2` vanishes, so all of them are positive.
  have key {y : ℝ} (hy : y ≠ 0)
      (h : ∀ n, 0 ≤ ∏ k ∈ range n, sin ((k + 1 : ℕ) * φ) * sinFactor φ y k)
      (h' : ∀ n, 0 ≤ ∏ k ∈ range n, sin ((k + 1 : ℕ) * φ) * sinFactor φ (1 - y) k)
      {k : ℕ} (hk : k + 2 ≤ l) : 0 < sinFactor φ y k := by
    have := pos_of_prod_range_nonneg_of_forall_ne_zero (fun n _ ↦ h n) (m := l - 1) (k := k)
      (fun j hj ↦ ?_) (by omega)
    · exact (mul_pos_iff_of_pos_left (hpos _ (by omega) (by omega))).1 this
    · refine mul_ne_zero (hpos _ (by omega) (by omega)).ne' ?_
      obtain rfl | rfl | hj₂ : j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
      · rw [sinFactor_zero]
        exact hφ.ne'
      · rw [sinFactor_one]
        exact mul_ne_zero hφ₂.ne' hy
      · exact sinFactor_ne_zero hpos hneg h' hj₂ (by omega)
  have hx' : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx.2)
  have hF₁ := key hx.1 h₁ h₂ (k := l - 2) (by omega)
  have hF₂ := key hx' h₂ (by simpa using h₁) (k := 2) (by omega)
  have hadd := sin_mul_sinFactor_add φ x 2 (l - 2)
  rw [Nat.add_sub_cancel' (by omega)] at hadd
  have h2 := mul_pos (hpos (l - 2) (by omega) (by omega)) hF₂
  have h3 := mul_pos (hpos 2 two_pos (by omega)) hF₁
  linarith [mul_neg_of_pos_of_neg hφ hneg]

end TauCeti

namespace TauCeti

open Complex Finset in
/-- Write `Q = exp (2 * I * φ)` and `[k]_Q = ∑ j < k, Q ^ j`. If `1 + s = (1 + Q) * x`, then
`star [k + 1]_Q * (1 + s * [k]_Q) * sin² φ = sin ((k + 1) * φ) * TauCeti.sinFactor φ x k`. -/
theorem star_geom_sum_mul_one_add_mul_sin_mul_sin (φ x : ℝ) {s : ℂ}
    (hs : 1 + s = (1 + exp (2 * I * φ)) * x) (k : ℕ) :
    star (∑ j ∈ range (k + 1), exp (2 * I * φ) ^ j) *
        (1 + s * ∑ j ∈ range k, exp (2 * I * φ) ^ j) * (sin φ * sin φ) =
      ((Real.sin ((k + 1 : ℕ) * φ) * TauCeti.sinFactor φ x k : ℝ) : ℂ) := by
  have hE : exp (I * (k * φ)) * exp (-(I * (k * φ))) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have h₁ : star (∑ j ∈ range (k + 1), exp (2 * I * φ) ^ j) * sin φ =
      exp (-(I * (k * φ))) * sin ((k + 1 : ℕ) * φ) := by
    simpa [← exp_conj, ← sin_conj] using
      congrArg star (geom_sum_exp_two_mul_I_mul_mul_sin φ (k + 1))
  have h₂ : (1 + s * ∑ j ∈ range k, exp (2 * I * φ) ^ j) * sin φ =
      exp (I * (k * φ)) * ((TauCeti.sinFactor φ x k : ℝ) : ℂ) := by
    have hg := geom_sum_exp_two_mul_I_mul_mul_sin φ k
    have hs' : s = 2 * exp (I * φ) * cos φ * x - 1 := by
      rw [← one_add_exp_two_mul_I_mul, ← hs]
      ring
    have hexp : exp (I * φ) * exp (I * ((k - 1) * φ)) = exp (I * (k * φ)) := by
      rw [← exp_add]
      ring_nf
    have hexp' : exp (I * ((k - 1) * φ)) = exp (I * (k * φ)) * (cos φ - sin φ * I) := by
      rw [cos_sub_sin_I, ← exp_add]
      ring_nf
    have hk : exp (I * (k * φ)) * (cos (k * φ) - sin (k * φ) * I) = 1 := by
      rw [cos_sub_sin_I, neg_mul, mul_comm (k * (φ : ℂ)) I, hE]
    rw [TauCeti.sinFactor_def]
    push_cast
    linear_combination s * hg + exp (I * ((k - 1) * φ)) * sin (k * φ) * hs' +
      2 * cos φ * x * sin (k * φ) * hexp - sin (k * φ) * hexp' - sin φ * hk
  push_cast at h₁ h₂ ⊢
  linear_combination (1 + s * ∑ j ∈ range k, exp (2 * I * φ) ^ j) * sin φ * h₁ +
    sin ((k + 1) * φ) * exp (-(I * (k * φ))) * h₂ +
    sin ((k + 1) * φ) * (TauCeti.sinFactor φ x k : ℂ) * hE

end TauCeti
