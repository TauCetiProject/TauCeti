/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Algebra.Order.Field.HalfInteger
import TauCeti.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.ImaginaryAxis
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Topology.Order.IntermediateValue

/-!
# Positivity of the real part of theta functions with imaginary parameter

For `τ = it` with `t > 0` the theta functions `θ₂, θ₃, θ₄` are real on the real axis, and their
zeros nearest to the origin are at `π/2`, at `π/2 + πτ/2` and at `πτ/2`, up to signs. This file
proves that `θ₃` and `θ₄` map the horizontal strip `|Im z| < πt/2`, and `θ₂` maps the open rectangle
`|Re z| < π/2`, `|Im z| < πt/2`, into the open right half-plane. Hence the squares of the quotients
`θⱼ(z|it)/θⱼ(0|it)` lie in the slit plane there.

## Main results

* `TauCeti.jacobiThetaTwo_I_mul_re_pos`: `0 < Re θ₂(z|it)` for `|Re z| < π/2`, `|Im z| < πt/2`.
* `TauCeti.jacobiThetaThree_I_mul_re_pos`, `TauCeti.jacobiThetaFour_I_mul_re_pos`:
  `0 < Re θ₃(z|it)` and `0 < Re θ₄(z|it)` for `|Im z| < πt/2`.
* `TauCeti.jacobiThetaTwo_I_mul_sq_div_sq_mem_slitPlane`,
  `TauCeti.jacobiThetaThree_I_mul_sq_div_sq_mem_slitPlane`,
  `TauCeti.jacobiThetaFour_I_mul_sq_div_sq_mem_slitPlane`: in the same domains the quotient
  `θⱼ²(z|it)/θⱼ²(0|it)` lies in the slit plane.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §§21.1–21.12.
* NIST *Digital Library of Mathematical Functions*, §20.2.
-/

public section

open Complex Set
open scoped Real ComplexConjugate

namespace TauCeti

/-! ### Values on the axes -/

/-- `θ₂(conj z|it) = conj θ₂(z|it)`. -/
private theorem jacobiThetaTwo_conj_I_mul (z : ℂ) (t : ℝ) :
    jacobiThetaTwo (conj z) (I * t) = conj (jacobiThetaTwo z (I * t)) := by
  simpa using jacobiThetaTwo_conj z (I * t)

/-- `θ₃(conj z|it) = conj θ₃(z|it)`. -/
private theorem jacobiThetaThree_conj_I_mul (z : ℂ) (t : ℝ) :
    jacobiThetaThree (conj z) (I * t) = conj (jacobiThetaThree z (I * t)) := by
  simpa using jacobiThetaThree_conj z (I * t)

/-- `θ₂(x|it)` is real for real `x`. -/
private theorem jacobiThetaTwo_ofReal_I_mul_im (x t : ℝ) :
    (jacobiThetaTwo x (I * t)).im = 0 :=
  conj_eq_iff_im.1 (by rw [← jacobiThetaTwo_conj_I_mul, conj_ofReal])

/-- `θ₃(x|it)` is real for real `x`. -/
private theorem jacobiThetaThree_ofReal_I_mul_im (x t : ℝ) :
    (jacobiThetaThree x (I * t)).im = 0 :=
  conj_eq_iff_im.1 (by rw [← jacobiThetaThree_conj_I_mul, conj_ofReal])

/-- `θ₄(iy|it)` is real for real `y`. -/
private theorem jacobiThetaFour_ofReal_mul_I_I_mul_im (y t : ℝ) :
    (jacobiThetaFour (y * I) (I * t)).im = 0 := by
  refine conj_eq_iff_im.1 ?_
  rw [← jacobiThetaFour_conj]
  simp

/-- `0 < θ₄(iy|it)` for `|y| < πt/2`. -/
private theorem jacobiThetaFour_ofReal_mul_I_I_mul_re_pos {t y : ℝ} (hy : |y| < π * t / 2) :
    0 < (jacobiThetaFour (y * I) (I * t)).re := by
  have ht : 0 < t := by nlinarith [Real.pi_pos, abs_nonneg y]
  have hτ : 0 < (I * t : ℂ).im := by simpa
  have hc : Continuous fun x : ℝ ↦ (jacobiThetaFour (x * I) (I * t)).re :=
    continuous_re.comp ((differentiable_jacobiThetaFour hτ).continuous.comp (by fun_prop))
  have hne (x : ℝ) (hx : x ∈ Ico 0 (π * t / 2)) :
      (jacobiThetaFour (x * I) (I * t)).re ≠ 0 := by
    intro h
    obtain ⟨m, n, hmn⟩ := (jacobiThetaFour_eq_zero_iff hτ).1
      (Complex.ext h (jacobiThetaFour_ofReal_mul_I_I_mul_im x t))
    have hx' : x = (n + 1 / 2) * t * π := by simpa using congrArg Complex.im hmn
    have hn := mul_le_mul_of_nonneg_right (Int.half_le_abs_cast_add_half (K := ℝ) n)
      (mul_pos ht Real.pi_pos).le
    have hlt := hx.2
    rw [← abs_of_nonneg hx.1, hx', mul_assoc, abs_mul, abs_of_pos (mul_pos ht Real.pi_pos)] at hlt
    linarith
  have hmem : |y| ∈ Ico 0 (π * t / 2) := ⟨abs_nonneg _, hy⟩
  have h : 0 < (jacobiThetaFour (|y| * I) (I * t)).re :=
    isPreconnected_Ico.lt_of_ne hc.continuousOn hne
      ⟨0, ⟨le_rfl, by positivity⟩, by simpa using jacobiThetaFour_zero_I_mul_re_pos ht⟩ hmem
  rcases abs_choice y with h' | h' <;> rw [h'] at h
  · exact h
  · simpa using h

/-- `0 ≤ θ₂(x|it)` for `0 ≤ x ≤ π/2`. For `t ≤ 0` the value is `0`. -/
private theorem jacobiThetaTwo_ofReal_I_mul_re_nonneg (t : ℝ) {x : ℝ}
    (hx : x ∈ Icc 0 (π / 2)) : 0 ≤ (jacobiThetaTwo x (I * t)).re := by
  rcases le_or_gt t 0 with ht | ht
  · rw [jacobiThetaTwo_undef _ (by simpa using ht), zero_re]
  have hτ : 0 < (I * t : ℂ).im := by simpa
  have hc : Continuous fun x : ℝ ↦ (jacobiThetaTwo x (I * t)).re :=
    continuous_re.comp ((differentiable_jacobiThetaTwo hτ).continuous.comp continuous_ofReal)
  refine hc.continuousOn.le_of_forall_Ico_ne
    (by simpa using (jacobiThetaTwo_zero_I_mul_re_pos ht).le)
    (fun y hy h ↦ ?_) hx
  obtain ⟨m, n, hmn⟩ := (jacobiThetaTwo_eq_zero_iff hτ).1
    (Complex.ext h (jacobiThetaTwo_ofReal_I_mul_im y t))
  have hy' : y = (m + 1 / 2) * π := by simpa using congrArg Complex.re hmn
  have hm := mul_le_mul_of_nonneg_right (Int.half_le_abs_cast_add_half (K := ℝ) m) Real.pi_pos.le
  have hlt := hy.2
  rw [← abs_of_nonneg hy.1, hy', abs_mul, abs_of_pos Real.pi_pos] at hlt
  linarith

/-! ### The minimum principle on the rectangle -/

/-- If `w` is real, then `Re (M(x|it)⁻¹ w) = e^{πt/4} cos x · w` for real `x`. -/
private theorem thetaMultiplier_inv_mul_re (x t : ℝ) {w : ℂ} (hw : w.im = 0) :
    ((thetaMultiplier x (I * t))⁻¹ * w).re = Real.exp (π * t / 4) * Real.cos x * w.re := by
  have h : -(I * x + π * I * (I * t) / 4) = (π * t / 4 : ℝ) + (-x : ℝ) * I := by
    push_cast
    linear_combination (-(π * t / 4 : ℂ)) * I_sq
  rw [thetaMultiplier_def, ← exp_neg, h, mul_re, hw, mul_zero, sub_zero, exp_re]
  simp

/-- A half-period translation of a nonnegative real value has nonnegative real part
on the upper edge of the first quadrant of the period rectangle. -/
private theorem theta_upperEdge_re_nonneg {f : ℂ → ℂ} {x t : ℝ} {w : ℂ}
    (hx : x ∈ Icc 0 (π / 2)) (h : f (x + π * (I * t) / 2) = (thetaMultiplier x (I * t))⁻¹ * w)
    (him : w.im = 0) (hre : 0 ≤ w.re) : 0 ≤ (f (x + (π * t / 2 : ℝ) * I)).re := by
  have hb : ((π * t / 2 : ℝ) : ℂ) * I = π * (I * t) / 2 := by
    push_cast
    ring
  rw [hb, h, thetaMultiplier_inv_mul_re x t him]
  have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  positivity

/-! ### The three theta functions -/

/-- `0 < Re θ₃(z|it)` in the strip `|Im z| < πt/2`. At its edge `θ₃(π/2 + πit/2|it) = 0`. -/
theorem jacobiThetaThree_I_mul_re_pos {t : ℝ} {z : ℂ} (hz : |z.im| < π * t / 2) :
    0 < (jacobiThetaThree z (I * t)).re := by
  have ht : 0 < t := by nlinarith [Real.pi_pos, abs_nonneg z.im]
  -- translate `z` into the closed strip `|Re w| ≤ π/2`
  obtain ⟨w, hw, him, hre⟩ : ∃ w, jacobiThetaThree w (I * t) = jacobiThetaThree z (I * t) ∧
      w.im = z.im ∧ |w.re| ≤ π / 2 := by
    have hper : Function.Periodic (jacobiThetaThree · (I * t)) π :=
      (jacobiThetaThree_add_pi · (I * t))
    refine ⟨z - round (z.re / π) * π, hper.sub_int_mul_eq _, by simp, ?_⟩
    have h : (z - round (z.re / π) * π).re = (z.re / π - round (z.re / π)) * π := by
      simp [sub_mul, div_mul_cancel₀ _ Real.pi_ne_zero]
    rw [h, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [abs_sub_round (z.re / π), Real.pi_pos]
  rw [← hw]
  rw [← him] at hz
  -- on the lines `Re w = ±π/2` the values are those of `θ₄` on the imaginary axis
  rcases hre.eq_or_lt with h | h
  · rcases eq_or_eq_neg_of_abs_eq h with h | h
    · have hw' : w = w.im * I + π / 2 := Complex.ext (by simp [h]) (by simp)
      rw [hw', jacobiThetaThree_add_pi_div_two]
      exact jacobiThetaFour_ofReal_mul_I_I_mul_re_pos hz
    · have hw' : w + π / 2 = w.im * I := Complex.ext (by simp [h]) (by simp)
      rw [← jacobiThetaFour_add_pi_div_two, hw']
      exact jacobiThetaFour_ofReal_mul_I_I_mul_re_pos hz
  refine DiffContOnCl.re_pos_of_even_of_conj (f := (jacobiThetaThree · (I * t)))
    (differentiable_jacobiThetaThree (by simpa)).diffContOnCl
    (fun z _ ↦ jacobiThetaThree_neg z _) (fun z _ ↦ jacobiThetaThree_conj_I_mul z t)
    (one_pos.trans_le (one_le_jacobiThetaThree_zero_I_mul_re ht)) (fun x hx ↦ ?_)
    (fun y hy ↦ ?_) h hz
  · exact theta_upperEdge_re_nonneg (f := (jacobiThetaThree · (I * t))) hx
      (jacobiThetaThree_add_pi_mul_div_two x (I * t)) (jacobiThetaTwo_ofReal_I_mul_im x t)
      (jacobiThetaTwo_ofReal_I_mul_re_nonneg t hx)
  · rw [ofReal_div, ofReal_ofNat, add_comm, jacobiThetaThree_add_pi_div_two]
    refine (jacobiThetaFour_ofReal_mul_I_I_mul_re_pos ?_).le
    rw [abs_of_nonneg hy.1]
    exact hy.2

/-- `0 < Re θ₄(z|it)` in the strip `|Im z| < πt/2`. At its edge `θ₄(πit/2|it) = 0`. -/
theorem jacobiThetaFour_I_mul_re_pos {t : ℝ} {z : ℂ} (hz : |z.im| < π * t / 2) :
    0 < (jacobiThetaFour z (I * t)).re := by
  rw [← jacobiThetaThree_add_pi_div_two]
  exact jacobiThetaThree_I_mul_re_pos (by simpa using hz)

/-- `0 < Re θ₂(z|it)` in the open rectangle `|Re z| < π/2`, `|Im z| < πt/2`. At its edge
`θ₂(π/2|it) = 0`. -/
theorem jacobiThetaTwo_I_mul_re_pos {t : ℝ} {z : ℂ} (hre : |z.re| < π / 2)
    (him : |z.im| < π * t / 2) : 0 < (jacobiThetaTwo z (I * t)).re := by
  have ht : 0 < t := by nlinarith [Real.pi_pos, abs_nonneg z.im]
  refine DiffContOnCl.re_pos_of_even_of_conj (f := (jacobiThetaTwo · (I * t)))
    (differentiable_jacobiThetaTwo (by simpa)).diffContOnCl
    (fun z _ ↦ jacobiThetaTwo_neg z _) (fun z _ ↦ jacobiThetaTwo_conj_I_mul z t)
    (jacobiThetaTwo_zero_I_mul_re_pos ht) (fun x hx ↦ ?_)
    (fun y _ ↦ ?_) hre him
  · exact theta_upperEdge_re_nonneg (f := (jacobiThetaTwo · (I * t))) hx
      (jacobiThetaTwo_add_pi_mul_div_two x (I * t)) (jacobiThetaThree_ofReal_I_mul_im x t)
      (jacobiThetaThree_I_mul_re_pos (t := t) (z := x) (by simpa using by positivity)).le
  · -- on the line `Re w = π/2` the value is `-θ₁(iy|it)`, which is purely imaginary
    have h1 : (jacobiThetaOne (y * I) (I * t)).re = 0 := by
      have h := congrArg Complex.re (jacobiThetaOne_conj (y * I) (I * t))
      simp only [map_mul, conj_ofReal, conj_I, mul_neg, neg_mul, neg_neg, jacobiThetaOne_neg,
        neg_re, conj_re] at h
      linarith
    rw [ofReal_div, ofReal_ofNat, add_comm, jacobiThetaTwo_add_pi_div_two, neg_re, h1, neg_zero]

/-! ### Quotients by the theta constants -/

/-- `θ₂²(z|it)/θ₂²(0|it)` lies in the slit plane for `|Re z| < π/2` and `|Im z| < πt/2`. -/
theorem jacobiThetaTwo_I_mul_sq_div_sq_mem_slitPlane {t : ℝ} {z : ℂ} (hre : |z.re| < π / 2)
    (him : |z.im| < π * t / 2) :
    jacobiThetaTwo z (I * t) ^ 2 / jacobiThetaTwo 0 (I * t) ^ 2 ∈ slitPlane := by
  have ht : 0 < t := by nlinarith [Real.pi_pos, abs_nonneg z.im]
  rw [← Real.ofReal_re_jacobiThetaTwo_zero_I_mul t]
  exact sq_div_sq_mem_slitPlane (jacobiThetaTwo_I_mul_re_pos hre him).ne'
    (jacobiThetaTwo_zero_I_mul_re_pos ht).ne'

/-- `θ₃²(z|it)/θ₃²(0|it)` lies in the slit plane for `|Im z| < πt/2`. -/
theorem jacobiThetaThree_I_mul_sq_div_sq_mem_slitPlane {t : ℝ} {z : ℂ}
    (hz : |z.im| < π * t / 2) :
    jacobiThetaThree z (I * t) ^ 2 / jacobiThetaThree 0 (I * t) ^ 2 ∈ slitPlane := by
  have ht : 0 < t := by nlinarith [Real.pi_pos, abs_nonneg z.im]
  rw [← Real.ofReal_re_jacobiThetaThree_zero_I_mul t]
  exact sq_div_sq_mem_slitPlane (jacobiThetaThree_I_mul_re_pos hz).ne'
    (one_pos.trans_le (one_le_jacobiThetaThree_zero_I_mul_re ht)).ne'

/-- `θ₄²(z|it)/θ₄²(0|it)` lies in the slit plane for `|Im z| < πt/2`. -/
theorem jacobiThetaFour_I_mul_sq_div_sq_mem_slitPlane {t : ℝ} {z : ℂ}
    (hz : |z.im| < π * t / 2) :
    jacobiThetaFour z (I * t) ^ 2 / jacobiThetaFour 0 (I * t) ^ 2 ∈ slitPlane := by
  have ht : 0 < t := by nlinarith [Real.pi_pos, abs_nonneg z.im]
  rw [← Real.ofReal_re_jacobiThetaFour_zero_I_mul t]
  exact sq_div_sq_mem_slitPlane (jacobiThetaFour_I_mul_re_pos hz).ne'
    (jacobiThetaFour_zero_I_mul_re_pos ht).ne'

end TauCeti
