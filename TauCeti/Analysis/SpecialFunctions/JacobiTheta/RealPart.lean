/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.ImaginaryAxis
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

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

/-- A continuous real function that is positive at `0` and has no zero on `[0, c)` is nonnegative
on `[0, c]`. -/
private theorem nonneg_of_forall_Ico_ne_zero {f : ℝ → ℝ} {c : ℝ} (hf : Continuous f)
    (h0 : 0 < f 0) (hne : ∀ x ∈ Ico 0 c, f x ≠ 0) {x : ℝ} (hx : x ∈ Icc 0 c) : 0 ≤ f x := by
  by_contra! hneg
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc' hx.1 hf.continuousOn ⟨hneg.le, h0.le⟩
  have hyx : y ≠ x := by
    rintro rfl
    exact hneg.ne hfy
  exact hne y ⟨hy.1, (lt_of_le_of_ne hy.2 hyx).trans_le hx.2⟩ hfy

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
    have htπ : 0 < t * π := mul_pos ht Real.pi_pos
    have hn : (-1 : ℤ) < n := by exact_mod_cast (by nlinarith [hx.1] : (-1 : ℝ) < n)
    have hn' : (0 : ℝ) ≤ n := by exact_mod_cast (by lia : 0 ≤ n)
    nlinarith [hx.2]
  have hmem : |y| ∈ Ico 0 (π * t / 2) := ⟨abs_nonneg _, hy⟩
  have h : 0 < (jacobiThetaFour (|y| * I) (I * t)).re :=
    lt_of_le_of_ne (nonneg_of_forall_Ico_ne_zero hc
      (by simpa using jacobiThetaFour_zero_I_mul_re_pos ht) hne (Ico_subset_Icc_self hmem))
      (hne _ hmem).symm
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
  refine nonneg_of_forall_Ico_ne_zero hc (by simpa using jacobiThetaTwo_zero_I_mul_re_pos ht)
    (fun y hy h ↦ ?_) hx
  obtain ⟨m, n, hmn⟩ := (jacobiThetaTwo_eq_zero_iff hτ).1
    (Complex.ext h (jacobiThetaTwo_ofReal_I_mul_im y t))
  have hy' : y = (m + 1 / 2) * π := by simpa using congrArg Complex.re hmn
  have hm : (-1 : ℤ) < m := by exact_mod_cast (by nlinarith [hy.1, Real.pi_pos] : (-1 : ℝ) < m)
  have hm' : (0 : ℝ) ≤ m := by exact_mod_cast (by lia : 0 ≤ m)
  nlinarith [hy.2, Real.pi_pos]

/-! ### The minimum principle on the rectangle -/

/-- If `w` is real, then `Re (M(x|it)⁻¹ w) = e^{πt/4} cos x · w` for real `x`. -/
private theorem thetaMultiplier_inv_mul_re (x t : ℝ) {w : ℂ} (hw : w.im = 0) :
    ((thetaMultiplier x (I * t))⁻¹ * w).re = Real.exp (π * t / 4) * Real.cos x * w.re := by
  have h : -(I * x + π * I * (I * t) / 4) = (π * t / 4 : ℝ) + (-x : ℝ) * I := by
    push_cast
    linear_combination (-(π * t / 4 : ℂ)) * I_sq
  rw [thetaMultiplier_def, ← exp_neg, h, mul_re, hw, mul_zero, sub_zero, exp_re]
  simp

/-- Let `f` be an entire function that is even and commutes with conjugation, with `0 < Re f(0)`.
If `0 ≤ Re f` on the upper and the right side of the rectangle `[0, a] × [0, b]`, then `0 < Re f`
on the open rectangle `|Re z| < a`, `|Im z| < b`. -/
private theorem re_pos_of_even_of_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (heven : ∀ z, f (-z) = f z) (hconj : ∀ z, f (conj z) = conj (f z)) {a b : ℝ}
    (h0 : 0 < (f 0).re) (htop : ∀ x ∈ Icc 0 a, 0 ≤ (f (x + b * I)).re)
    (hright : ∀ y ∈ Ico 0 b, 0 ≤ (f (a + y * I)).re) {z : ℂ} (hre : |z.re| < a)
    (him : |z.im| < b) : 0 < (f z).re := by
  have ha : 0 < a := (abs_nonneg _).trans_lt hre
  have hb : 0 < b := (abs_nonneg _).trans_lt him
  -- the symmetries reduce the real part of `f` to the first quadrant
  have hsymm (w : ℂ) : (f w).re = (f (|w.re| + |w.im| * I)).re := by
    have hc (x y : ℝ) : (f (x + (-y : ℝ) * I)).re = (f (x + y * I)).re := by
      rw [← conj_re (f (x + y * I)), ← hconj]
      simp
    have hn (x y : ℝ) : (f ((-x : ℝ) + y * I)).re = (f (x + y * I)).re := by
      rw [← hc x, ← heven (x + _)]
      simp [add_comm]
    conv_lhs => rw [← re_add_im w]
    rcases abs_choice w.re with h | h <;> rcases abs_choice w.im with h' | h' <;>
      simp only [h, h', hc, hn]
  have hconn : IsPreconnected (Ioo (-a) a ×ℂ Ioo (-b) b) :=
    (((convex_Ioo (-a) a).linear_preimage reLm).inter
      ((convex_Ioo (-b) b).linear_preimage imLm)).isPreconnected
  refine re_pos_of_forall_mem_frontier_re_nonneg
    ((Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _))
    (isOpen_Ioo.reProdIm isOpen_Ioo) hconn hf.diffContOnCl
    (fun w hw ↦ ?_) (c := 0) (by simp [mem_reProdIm, ha, hb]) h0
    (mem_reProdIm.2 ⟨abs_lt.1 hre, abs_lt.1 him⟩)
  rw [frontier_reProdIm, closure_Ioo (by linarith), closure_Ioo (by linarith),
    frontier_Ioo (by linarith), frontier_Ioo (by linarith), mem_union, mem_reProdIm,
    mem_reProdIm] at hw
  have habs {c x : ℝ} (hc : 0 < c) (hx : x ∈ ({-c, c} : Set ℝ)) : |x| = c := by
    rcases hx with rfl | rfl <;> simp [hc.le]
  rw [hsymm]
  rcases hw with ⟨hw₁, hw₂⟩ | ⟨hw₁, hw₂⟩
  · rw [habs hb hw₂]
    exact htop _ ⟨abs_nonneg _, abs_le.2 hw₁⟩
  · rw [habs ha hw₁]
    rcases (abs_le.2 hw₂).eq_or_lt with h | h
    · rw [h]
      exact htop a ⟨ha.le, le_rfl⟩
    · exact hright _ ⟨abs_nonneg _, h⟩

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
  refine re_pos_of_even_of_conj (f := (jacobiThetaThree · (I * t)))
    (differentiable_jacobiThetaThree (by simpa)) (jacobiThetaThree_neg · _)
    (jacobiThetaThree_conj_I_mul · t)
    (one_pos.trans_le (one_le_jacobiThetaThree_zero_I_mul_re ht)) (fun x hx ↦ ?_)
    (fun y hy ↦ ?_) h hz
  · have hb : ((π * t / 2 : ℝ) : ℂ) * I = π * (I * t) / 2 := by
      push_cast
      ring
    rw [hb, jacobiThetaThree_add_pi_mul_div_two,
      thetaMultiplier_inv_mul_re x t (jacobiThetaTwo_ofReal_I_mul_im x t)]
    have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have := jacobiThetaTwo_ofReal_I_mul_re_nonneg t hx
    positivity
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
  refine re_pos_of_even_of_conj (f := (jacobiThetaTwo · (I * t)))
    (differentiable_jacobiThetaTwo (by simpa)) (jacobiThetaTwo_neg · _)
    (jacobiThetaTwo_conj_I_mul · t) (jacobiThetaTwo_zero_I_mul_re_pos ht) (fun x hx ↦ ?_)
    (fun y _ ↦ ?_) hre him
  · have hb : ((π * t / 2 : ℝ) : ℂ) * I = π * (I * t) / 2 := by
      push_cast
      ring
    rw [hb, jacobiThetaTwo_add_pi_mul_div_two,
      thetaMultiplier_inv_mul_re x t (jacobiThetaThree_ofReal_I_mul_im x t)]
    have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have := (jacobiThetaThree_I_mul_re_pos (t := t) (z := x) (by simpa using by positivity)).le
    positivity
  · -- on the line `Re w = π/2` the value is `-θ₁(iy|it)`, which is purely imaginary
    have h1 : (jacobiThetaOne (y * I) (I * t)).re = 0 := by
      have h := congrArg Complex.re (jacobiThetaOne_conj (y * I) (I * t))
      simp only [map_mul, conj_ofReal, conj_I, mul_neg, neg_mul, neg_neg, jacobiThetaOne_neg,
        neg_re, conj_re] at h
      linarith
    rw [ofReal_div, ofReal_ofNat, add_comm, jacobiThetaTwo_add_pi_div_two, neg_re, h1, neg_zero]

/-! ### Quotients by the theta constants -/

/-- If `Re w > 0` and `v ≠ 0` is real, then `w² / v²` lies in the slit plane. -/
private theorem sq_div_sq_mem_slitPlane {w v : ℂ} (hw : 0 < w.re) (hv : v ≠ 0)
    (hv' : (v.re : ℂ) = v) : w ^ 2 / v ^ 2 ∈ slitPlane := by
  rw [← hv'] at hv ⊢
  rw [← ofReal_pow, pow_two w]
  exact div_ofReal_mem_slitPlane (mul_mem_slitPlane_of_re_pos hw hw)
    (sq_pos_of_ne_zero (ofReal_ne_zero.1 hv))

/-- `θ₂²(z|it)/θ₂²(0|it)` lies in the slit plane for `|Re z| < π/2` and `|Im z| < πt/2`. -/
theorem jacobiThetaTwo_I_mul_sq_div_sq_mem_slitPlane {t : ℝ} {z : ℂ} (hre : |z.re| < π / 2)
    (him : |z.im| < π * t / 2) :
    jacobiThetaTwo z (I * t) ^ 2 / jacobiThetaTwo 0 (I * t) ^ 2 ∈ slitPlane := by
  have ht : 0 < t := by nlinarith [Real.pi_pos, abs_nonneg z.im]
  exact sq_div_sq_mem_slitPlane (jacobiThetaTwo_I_mul_re_pos hre him)
    (jacobiThetaTwo_zero_ne_zero (by simpa)) (Real.ofReal_re_jacobiThetaTwo_zero_I_mul t)

/-- `θ₃²(z|it)/θ₃²(0|it)` lies in the slit plane for `|Im z| < πt/2`. -/
theorem jacobiThetaThree_I_mul_sq_div_sq_mem_slitPlane {t : ℝ} {z : ℂ}
    (hz : |z.im| < π * t / 2) :
    jacobiThetaThree z (I * t) ^ 2 / jacobiThetaThree 0 (I * t) ^ 2 ∈ slitPlane := by
  have ht : 0 < t := by nlinarith [Real.pi_pos, abs_nonneg z.im]
  exact sq_div_sq_mem_slitPlane (jacobiThetaThree_I_mul_re_pos hz)
    (jacobiThetaThree_zero_ne_zero (by simpa)) (Real.ofReal_re_jacobiThetaThree_zero_I_mul t)

/-- `θ₄²(z|it)/θ₄²(0|it)` lies in the slit plane for `|Im z| < πt/2`. -/
theorem jacobiThetaFour_I_mul_sq_div_sq_mem_slitPlane {t : ℝ} {z : ℂ}
    (hz : |z.im| < π * t / 2) :
    jacobiThetaFour z (I * t) ^ 2 / jacobiThetaFour 0 (I * t) ^ 2 ∈ slitPlane := by
  have ht : 0 < t := by nlinarith [Real.pi_pos, abs_nonneg z.im]
  exact sq_div_sq_mem_slitPlane (jacobiThetaFour_I_mul_re_pos hz)
    (jacobiThetaFour_zero_ne_zero (by simpa)) (Real.ofReal_re_jacobiThetaFour_zero_I_mul t)

end TauCeti
