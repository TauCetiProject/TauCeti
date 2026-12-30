/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Algebra.Group.Basic
import TauCeti.Algebra.Order.Archimedean.Basic

/-!
# Vanishing criteria for elements scaling the norm

Let `a` be an element of a normed ring by which left multiplication scales the norm by a constant
`c`. This file gives three criteria for elements to vanish:

* `TauCeti.NormedRing.eq_zero_of_norm_pow_mul_le`: `d = 0` if `aⁿ d` decays faster than `cⁿ`.
* `TauCeti.NormedRing.eq_zero_of_norm_pow_mul_le_sq`: `d = 0` if `0 < c < 1` and `aⁿ d` is of second
  order, that is, bounded by a multiple of `(cⁿ)²`.
* `TauCeti.NormedRing.eq_zero_of_forall_exists_eq_mul`: for `c < 1`, a bounded family vanishes if
  each of its values is `a` times another one.
-/

public section

namespace TauCeti.NormedRing

/-- Let left multiplication by `a` scale the norm by `c`. If `a ^ (M + j) * d` is bounded by a
multiple of `δ ^ j` for some `δ` with `|δ| < c`, then `d = 0`. -/
theorem eq_zero_of_norm_pow_mul_le {R : Type*} [NormedRing R] {a : R} {c δ C : ℝ} (hδ : |δ| < c)
    (ha : ∀ x : R, ‖a * x‖ = c * ‖x‖) {d : R} {M : ℕ}
    (h : ∀ j, ‖a ^ (M + j) * d‖ ≤ C * δ ^ j) : d = 0 := by
  have hc : 0 < c := (abs_nonneg δ).trans_lt hδ
  have hle (j : ℕ) : c ^ M * ‖d‖ ≤ C * (δ / c) ^ j := by
    have hj := h j
    rw [apply_pow_mul_eq_pow_mul (h := fun x : R ↦ ‖x‖) ha, pow_add] at hj
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hc j)]
    linarith
  have hlim := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := δ / c) (by
    rwa [abs_div, abs_of_pos hc, div_lt_one hc])).const_mul C
  rw [mul_zero] at hlim
  exact norm_le_zero_iff.1 <|
    nonpos_of_mul_nonpos_right (ge_of_tendsto' hlim hle) (pow_pos hc M)

/-- **Second-order vanishing.** Let left multiplication by `a` scale the norm by `c`, with
`0 < c < 1`. If `a ^ (M + j) * d` is bounded by a multiple of `(c ^ j) ^ 2`, then `d = 0`. -/
theorem eq_zero_of_norm_pow_mul_le_sq {R : Type*} [NormedRing R] {a : R} {c C : ℝ}
    (hc : c ∈ Set.Ioo 0 1) (ha : ∀ x : R, ‖a * x‖ = c * ‖x‖) {d : R} {M : ℕ}
    (h : ∀ j, ‖a ^ (M + j) * d‖ ≤ C * (c ^ j) ^ 2) : d = 0 := by
  refine eq_zero_of_norm_pow_mul_le (δ := c ^ 2) ?_ ha fun j ↦
    (h j).trans_eq (by rw [pow_right_comm])
  rw [abs_of_pos (pow_pos hc.1 2)]
  exact pow_lt_self_of_lt_one₀ hc.1 hc.2 one_lt_two

/-- Let left multiplication by `a` scale the norm by `c < 1`. If each value of the bounded family
`d` is `a` times another value of `d`, then `d` vanishes. -/
theorem eq_zero_of_forall_exists_eq_mul {R X : Type*} [NonUnitalNormedRing R] {a : R} {c C : ℝ}
    (hc : c < 1) (ha : ∀ x : R, ‖a * x‖ = c * ‖x‖) {d : X → R} (hd : ∀ x, ‖d x‖ ≤ C)
    (h : ∀ x, ∃ y, d x = a * d y) (x : X) : d x = 0 := by
  choose σ hσ using h
  have hstep (x : X) : ‖d x‖ = c * ‖d (σ x)‖ := by rw [← ha, ← hσ]
  rcases le_or_gt c 0 with hc₀ | hc₀
  · exact norm_le_zero_iff.1
      ((hstep x).trans_le (mul_nonpos_of_nonpos_of_nonneg hc₀ (norm_nonneg _)))
  · exact norm_eq_zero.1 <| eq_zero_of_comp_eq_mul_of_abs_le (φ := σ) (h := fun x ↦ ‖d x‖)
      ((one_lt_inv₀ hc₀).2 hc) (fun x ↦ (eq_inv_mul_iff_mul_eq₀ hc₀.ne').2 (hstep x).symm)
      (fun x ↦ (abs_norm _).trans_le (hd x)) x

end TauCeti.NormedRing
