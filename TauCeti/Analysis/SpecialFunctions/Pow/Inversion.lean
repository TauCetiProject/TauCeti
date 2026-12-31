/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Principal powers under the inversion `z ↦ z⁻¹`

For `z ≠ 0` the principal power of `1 − z⁻¹ = (z − 1) / z` splits as `(z − 1)^p z^{−p}`: off the
real axis the arguments of `z − 1` and `z` have the same sign, so their difference stays in
`(−π, π)`, and on the real axis one of `z` and `(z − 1) / z` is positive. When `-z` lies in the
slit plane, the principal powers of `-z` and `1 - z⁻¹` multiply to that of `1 - z`. On the slit
plane, the derivative of `w ↦ w^s u(w⁻¹)` follows from the chain rule.

## Main results

* `Complex.one_sub_inv_cpow`: `(1 − z⁻¹)^p = (z − 1)^p z^{−p}` for `z ≠ 0`.
* `Complex.one_add_inv_cpow`: `(1 + z⁻¹)^p = (z + 1)^p z^{-p}` for `z ≠ 0` with `1 + z⁻¹` in the
  slit plane.
* `Complex.neg_cpow_mul_one_sub_inv_cpow`: `(-z)^p (1 - z⁻¹)^p = (1 - z)^p` for `-z` in the slit
  plane.
* `Complex.hasDerivAt_cpow_mul_comp_inv`: the derivative of `w ↦ w^s u(w⁻¹)` on the slit plane,
  `z^{s−1} (s u(z⁻¹) − z⁻¹ u′(z⁻¹))`.

The splitting extends the one proved for `Re z > 1` inside `infinity_wronskian`, and the
derivative follows `iteratedDeriv_two_cpow_mul_recip`, in B. Braams, `lean-DLMF`,
<https://github.com/bjbraams/lean-DLMF>, file `DLMF/Hypergeometric/Basic/GaussEquation.lean`.
-/

public section

open Real

namespace Complex

/-- The principal power of `1 − z⁻¹` splits as `(1 − z⁻¹)^p = (z − 1)^p z^{−p}` for every `z ≠ 0`.
(At `z = 0` and `p ≠ 0` the left side is `1` and the right side is `0`.) -/
theorem one_sub_inv_cpow {z : ℂ} (hz : z ≠ 0) (p : ℂ) :
    (1 - z⁻¹) ^ p = (z - 1) ^ p * z ^ (-p) := by
  by_cases h₁ : z - 1 ∈ slitPlane
  · have hπ := slitPlane_arg_ne_pi (mem_slitPlane_of_sub_one_mem_slitPlane h₁)
    -- `z − 1` and `z` have the same imaginary part, so their arguments have the same sign.
    have harg : arg (z - 1) + arg z⁻¹ ∈ Set.Ioc (-π) π := by
      simp only [arg_inv, hπ, ite_false]
      rcases le_or_gt 0 z.im with h | h
      · have h₁ : 0 ≤ arg (z - 1) := arg_nonneg_iff.mpr (by simpa using h)
        have h₀ : 0 ≤ arg z := arg_nonneg_iff.mpr h
        constructor <;> linarith [arg_le_pi (z - 1), lt_of_le_of_ne (arg_le_pi z) hπ]
      · have h₁ : arg (z - 1) < 0 := arg_neg_iff.mpr (by simpa using h)
        have h₀ : arg z < 0 := arg_neg_iff.mpr h
        constructor <;> linarith [neg_pi_lt_arg (z - 1), neg_pi_lt_arg z]
    rw [show 1 - z⁻¹ = (z - 1) * z⁻¹ by field_simp, mul_cpow harg, inv_cpow _ _ hπ, cpow_neg]
  · -- otherwise `z` is a nonzero real number `x ≤ 1`, and one of `x`, `(x − 1) / x` is
    -- nonnegative, so the arguments of `(x − 1) / x` and `x` add up to `0` or `π`
    have him : z.im = 0 := by
      by_contra h
      exact h₁ (mem_slitPlane_iff.mpr (Or.inr (by simpa using h)))
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, ext rfl (by simp [him])⟩
    have hx : x ≠ 0 := by exact_mod_cast hz
    rw [show 1 - (x : ℂ)⁻¹ = ((x - 1) / x : ℝ) by push_cast; field_simp]
    have h := TauCeti.div_cpow_of_arg_div_add_arg_mem (x := ((x - 1 : ℝ) : ℂ)) (y := (x : ℂ))
      (w := p)
    push_cast at h ⊢
    refine h ?_
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_div]
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · rw [arg_ofReal_of_nonneg (div_nonneg_of_nonpos (by linarith) hneg.le),
        arg_ofReal_of_neg hneg]
      constructor <;> linarith [pi_pos]
    · rw [arg_ofReal_of_nonneg hpos.le]
      constructor <;> linarith [pi_pos, arg_le_pi (((x - 1) / x : ℝ) : ℂ),
        arg_nonneg_iff.mpr (le_of_eq (ofReal_im ((x - 1) / x)).symm)]

/-- The principal power of `1 + z⁻¹` splits as `(1 + z⁻¹)^p = (z + 1)^p z^{-p}` for `z ≠ 0` with
`1 + z⁻¹` in the slit plane. -/
theorem one_add_inv_cpow {z : ℂ} (hz : z ≠ 0) (h : 1 + z⁻¹ ∈ slitPlane) (p : ℂ) :
    (1 + z⁻¹) ^ p = (z + 1) ^ p * z ^ (-p) := by
  have hz₁ : z + 1 ≠ 0 := by
    intro h₀
    simp [eq_neg_of_add_eq_zero_left h₀] at h
  -- `1 + z⁻¹` is the inverse of `1 - (z + 1)⁻¹ = z / (z + 1)`
  have hinv : 1 + z⁻¹ = (1 - (z + 1)⁻¹)⁻¹ := by
    rw [show 1 - (z + 1)⁻¹ = z / (z + 1) by field_simp; ring, inv_div, add_div,
      div_self hz, one_div]
  rw [hinv] at h ⊢
  rw [inv_cpow _ _ (slitPlane_arg_ne_pi (inv_mem_slitPlane_iff.1 h)), one_sub_inv_cpow hz₁,
    add_sub_cancel_right, mul_inv, ← cpow_neg, ← cpow_neg, neg_neg, mul_comm]

/-- The principal powers of `-z`, `1 - z⁻¹` and `1 - z = -z (1 - z⁻¹)` are compatible when `-z` is
in the slit plane. -/
theorem neg_cpow_mul_one_sub_inv_cpow {z : ℂ} (hz : -z ∈ slitPlane) (p : ℂ) :
    (-z) ^ p * (1 - z⁻¹) ^ p = (1 - z) ^ p := by
  have hz₀ : z ≠ 0 := neg_ne_zero.mp (slitPlane_ne_zero hz)
  have hne := slitPlane_ne_zero (one_sub_mem_slitPlane_of_neg_mem_slitPlane hz)
  have hi := one_sub_inv_mem_slitPlane_of_neg_mem_slitPlane hz
  have h := one_sub_inv_cpow hne p
  have harg : 1 - (1 - z)⁻¹ = (1 - z⁻¹)⁻¹ :=
    eq_inv_of_mul_eq_one_left (TauCeti.one_sub_mul_one_sub_inv_eq_one hz₀ (inv_mul_cancel₀ hne))
  have heq : (1 - z⁻¹) ^ p = ((-z) ^ p)⁻¹ * (1 - z) ^ p := by
    simpa only [harg, inv_cpow _ _ (slitPlane_arg_ne_pi hi), sub_sub_cancel_left, cpow_neg,
      mul_inv, inv_inv] using congrArg Inv.inv h
  exact (eq_inv_mul_iff_mul_eq₀ (cpow_ne_zero_iff.mpr (.inl (slitPlane_ne_zero hz)))).mp heq

/-- The derivative of `w ↦ w^s u(w⁻¹)` at a point `z` of the slit plane where `u` is
differentiable at `z⁻¹`: it is `z^{s−1} (s u(z⁻¹) − z⁻¹ u′(z⁻¹))`. -/
theorem hasDerivAt_cpow_mul_comp_inv {s z : ℂ} {u : ℂ → ℂ} (hz : z ∈ slitPlane)
    (hu : DifferentiableAt ℂ u z⁻¹) :
    HasDerivAt (fun w => w ^ s * u w⁻¹) (z ^ (s - 1) * (s * u z⁻¹ - z⁻¹ * deriv u z⁻¹)) z := by
  have hz₀ := slitPlane_ne_zero hz
  have hp := (hasDerivAt_id z).cpow_const (c := s) hz
  have hi := hu.hasDerivAt.comp z (hasDerivAt_inv hz₀)
  refine (hp.mul hi).congr_deriv ?_
  rw [id, Function.comp_apply, ← mul_cpow_sub_one hz₀ s]
  field_simp
  ring

end Complex
