/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Angle
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Between
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.FromTo
public import TauCeti.Analysis.Complex.UpperHalfPlane.HalfPlane
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine

/-!
# The geodesic through two points as a semicircle

This file makes the classical description of the geodesics of `ℍ` quantitative, for the geodesic
`geodesicBetween P Q` from `P` to `Q`. The affine map
`UpperHalfPlane.toPoint P : z ↦ P.im * z + P.re` sends `I` to `P`, so `geodesicBetween P Q` is
`toPoint P` followed by a rotation of the imaginary axis
(`exists_geodesicBetween_eq_toPoint_mul_rotation`); the half-planes of a rotated axis are given
by an explicit quadratic form (`mem_rightHalfPlane_rotation_iff`).

When `P.re ≠ Q.re`, the geodesic through `P` and `Q` is the semicircle centred at
`UpperHalfPlane.circleCenter P Q` on the real axis, which passes through both points
(`UpperHalfPlane.normSq_sub_circleCenter`, `mem_range_geodesicLine_geodesicBetween_iff_of_re_ne`),
and it is the only such point of the real axis (`UpperHalfPlane.circleCenter_eq_of_normSq_eq`);
its right half-plane is the inside of that disc when `Q` is to the right of `P` and the outside
when `Q` is to the left (`mem_rightHalfPlane_geodesicBetween_iff_of_re_lt`,
`mem_rightHalfPlane_geodesicBetween_iff_of_lt_re`), and its velocity at `P` is tangent to the
semicircle, oriented clockwise exactly when `Q` is to the right of `P`
(`exists_velocity_geodesicBetween_zero_eq`). When `P.re = Q.re` the geodesic is the vertical line
through `P` (`geodesicBetween_eq_toPoint_of_re_eq`,
`mem_rightHalfPlane_geodesicBetween_iff_of_re_eq`,
`exists_velocity_geodesicBetween_zero_eq_of_re_eq`). Conversely, a geodesic line running between
two points (other than `∞`) of a circle centred on the real axis, with distinct real parts, lies
on that circle (`IsGeodesicFromTo.normSq_geodesicLine_sub`).

At each point of a semicircular geodesic, its velocity is a nonzero real multiple of the
radius vector multiplied by `Complex.I`. The center can be determined from two points of
distinct real parts (`exists_velocity_eq_smul_I_mul_sub_circleCenter`) or from the two finite
ideal endpoints (`exists_velocity_eq_smul_I_mul_sub_add_div_two`).

Source: Katok, *Fuchsian groups, geodesic flows…*, Clay Math. Proc. 10 (2010), §3 Theorem 3.1
(p. 10): the geodesics in `ℍ` are the semicircles and the rays orthogonal to the real axis.
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups Pointwise OnePoint Real

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (rotation dilation)

/-! ### The half-planes of a rotated axis, explicitly -/

/-- The real part after the inverse rotation by `θ`, as a quadratic form in the point: the
numerator vanishes exactly on the rotated imaginary axis. -/
theorem re_rotation_inv_smul (θ : ℝ) (w : ℍ) :
    (((↑(rotation θ) : PSL(2, ℝ))⁻¹ • w : ℍ)).re =
      (Real.sin θ * Real.cos θ * (Complex.normSq (w : ℂ) - 1) +
          (Real.cos θ ^ 2 - Real.sin θ ^ 2) * w.re) /
        Complex.normSq ((Real.sin θ : ℂ) * w + Real.cos θ) := by
  rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.rotation_inv, UpperHalfPlane.pslMk_smul,
    ← UpperHalfPlane.coe_re, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Algebra.algebraMap_self_apply, Real.cos_neg, Real.sin_neg, neg_neg, Complex.ofReal_neg]
  rw [Complex.div_re, ← add_div]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

/-- The denominator of `re_rotation_inv_smul` is positive. -/
theorem normSq_sin_mul_add_cos_pos (θ : ℝ) (w : ℍ) :
    0 < Complex.normSq ((Real.sin θ : ℂ) * w + Real.cos θ) := by
  refine Complex.normSq_pos.2 fun h ↦ ?_
  rw [UpperHalfPlane.ofReal_mul_add_eq_zero_iff] at h
  nlinarith [Real.sin_sq_add_cos_sq θ, h.1, h.2]

/-- Membership in the right half-plane of a rotated axis, as a quadratic inequality. -/
theorem mem_rightHalfPlane_rotation_iff (θ : ℝ) (w : ℍ) :
    w ∈ rightHalfPlane (↑(rotation θ)) ↔
      0 < Real.sin θ * Real.cos θ * (Complex.normSq (w : ℂ) - 1) +
        (Real.cos θ ^ 2 - Real.sin θ ^ 2) * w.re := by
  rw [mem_rightHalfPlane_iff, re_rotation_inv_smul, div_pos_iff_of_pos_right
    (normSq_sin_mul_add_cos_pos θ w)]

/-- The real part of a point of the rotated axis, at height `y` before rotating. -/
theorem re_rotation_smul_mk (θ y : ℝ) (hy : 0 < y) :
    (rotation θ • UpperHalfPlane.mk ⟨0, y⟩ hy).re =
      Real.sin θ * Real.cos θ * (1 - y ^ 2) /
        Complex.normSq ((Real.cos θ : ℂ) - Complex.I * y * Real.sin θ) := by
  rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Algebra.algebraMap_self_apply, Complex.ofReal_neg]
  have h : (⟨0, y⟩ : ℂ) = Complex.I * y := by simp [Complex.ext_iff]
  rw [h, Complex.div_re, ← add_div]
  have hden : (-(Real.sin θ : ℂ)) * (Complex.I * y) + Real.cos θ =
      (Real.cos θ : ℂ) - Complex.I * y * Real.sin θ := by ring
  rw [hden]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

end TauCeti.UpperHalfPlane

namespace UpperHalfPlane

open TauCeti.UpperHalfPlane

/-! ### The centre of the semicircle through two points -/

/-- A point of `ℍ` lies strictly between the two ends of any semicircle through it: its real part
is within less than the radius `|P - c|` of the centre `c`. -/
theorem abs_re_sub_lt_sqrt_normSq (P : ℍ) (c : ℝ) :
    |P.re - c| < Real.sqrt (Complex.normSq ((P : ℂ) - c)) := by
  rw [Real.lt_sqrt (abs_nonneg _), sq_abs, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  nlinarith [P.im_pos]

/-- The centre on the real axis of the semicircle through `P` and `Q`, when `P.re ≠ Q.re`. -/
def circleCenter (P Q : ℍ) : ℝ :=
  (Complex.normSq (Q : ℂ) - Complex.normSq (P : ℂ)) / (2 * (Q.re - P.re))

-- The body of `circleCenter` is not `@[expose]`d; downstream modules rewrite with this equation.
/-- The centre of the semicircle through `P` and `Q`, as a formula. -/
theorem circleCenter_def (P Q : ℍ) :
    circleCenter P Q = (Complex.normSq (Q : ℂ) - Complex.normSq (P : ℂ)) / (2 * (Q.re - P.re)) := by
  rfl

/-- The centre of the semicircle through two points does not depend on their order. -/
theorem circleCenter_comm (P Q : ℍ) : circleCenter Q P = circleCenter P Q := by
  rw [circleCenter, circleCenter, ← neg_sub (Complex.normSq (Q : ℂ)), ← neg_sub Q.re, mul_neg,
    neg_div_neg_eq]

/-- Both endpoints lie on the semicircle: they are equidistant from its centre. -/
theorem normSq_sub_circleCenter {P Q : ℍ} (hPQ : P.re ≠ Q.re) :
    Complex.normSq ((Q : ℂ) - circleCenter P Q) = Complex.normSq ((P : ℂ) - circleCenter P Q) := by
  have hQP : Q.re - P.re ≠ 0 := sub_ne_zero.2 (Ne.symm hPQ)
  have hcc : circleCenter P Q * (2 * (Q.re - P.re)) =
      Complex.normSq (Q : ℂ) - Complex.normSq (P : ℂ) := by
    rw [circleCenter, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hQP)]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hcc ⊢
  linear_combination -hcc

/-- A point `m` of the real axis equidistant from `P` and `Q`, with `P.re ≠ Q.re`, is the centre
of the semicircle through `P` and `Q`. -/
theorem circleCenter_eq_of_normSq_eq {P Q : ℍ} {m : ℝ} (hPQ : P.re ≠ Q.re)
    (h : Complex.normSq ((P : ℂ) - m) = Complex.normSq ((Q : ℂ) - m)) : circleCenter P Q = m := by
  rw [circleCenter, div_eq_iff (mul_ne_zero two_ne_zero (sub_ne_zero.2 (Ne.symm hPQ)))]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h ⊢
  linear_combination -h

/-- A point `B = i s` of the imaginary axis and a point `C` off that axis, both on the circle of
centre `c` and radius `ρ`, where `ρ² = c² + s²`: the circle through `B` and `C` has centre `c`. -/
theorem circleCenter_eq_of_re_eq_zero {B C : ℍ} {s c ρ : ℝ} (hB : (B : ℂ) = ⟨0, s⟩)
    (hC : C.re ≠ 0) (hρ : ρ ^ 2 = c ^ 2 + s ^ 2) (hCc : Complex.normSq ((C : ℂ) - c) = ρ ^ 2) :
    Complex.normSq ((B : ℂ) - c) = ρ ^ 2 ∧ circleCenter B C = c := by
  have hBc : Complex.normSq ((B : ℂ) - c) = ρ ^ 2 := by
    rw [hB, Complex.normSq_apply, hρ]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  refine ⟨hBc, circleCenter_eq_of_normSq_eq ?_ (hBc.trans hCc.symm)⟩
  rw [← UpperHalfPlane.coe_re, hB]
  exact hC.symm

end UpperHalfPlane

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (rotation dilation)

/-! ### The geodesic through two points as a semicircle -/

/-- The geodesic from `P` to `Q` is the normalising map of `P` followed by a rotation of the
imaginary axis. -/
theorem exists_geodesicBetween_eq_toPoint_mul_rotation {P Q : ℍ} (hPQ : P ≠ Q) :
    ∃ θ : ℝ, geodesicBetween P Q = toPoint P * ↑(rotation θ) ∧
      UpperHalfPlane.I ≠ (toPoint P)⁻¹ • Q ∧
        geodesicBetween UpperHalfPlane.I ((toPoint P)⁻¹ • Q) = ↑(rotation θ) := by
  have hne : UpperHalfPlane.I ≠ (toPoint P)⁻¹ • Q := by
    intro h
    apply hPQ
    rw [← toPoint_smul_I P, h, smul_inv_smul]
  obtain ⟨θ, hθ⟩ := exists_geodesicBetween_I_eq_rotation ((toPoint P)⁻¹ • Q)
  refine ⟨θ, ?_, hne, hθ⟩
  rw [← hθ, ← geodesicBetween_smul (toPoint P) hne, toPoint_smul_I, smul_inv_smul]

/-- A point of the rotated imaginary axis above `I`, that is `rotation θ • i·y` with `1 < y`, has
real part of the sign opposite to that of `sin θ cos θ`. -/
theorem sign_re_rotation_smul_mk_of_one_lt (θ : ℝ) {y : ℝ} (hy₀ : 0 < y) (hy : 1 < y) :
    SignType.sign (rotation θ • UpperHalfPlane.mk ⟨0, y⟩ hy₀).re =
      -SignType.sign (Real.sin θ * Real.cos θ) := by
  have hy2 : 1 < y ^ 2 := one_lt_pow₀ hy two_ne_zero
  have hN : 0 < Complex.normSq ((Real.cos θ : ℂ) - Complex.I * y * Real.sin θ) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    nlinarith [Real.sin_sq_add_cos_sq θ, mul_nonneg (sub_nonneg.2 hy2.le) (sq_nonneg (Real.sin θ))]
  have h : Real.sin θ * Real.cos θ * (1 - y ^ 2) /
      Complex.normSq ((Real.cos θ : ℂ) - Complex.I * y * Real.sin θ) =
      -(Real.sin θ * Real.cos θ * ((y ^ 2 - 1) /
        Complex.normSq ((Real.cos θ : ℂ) - Complex.I * y * Real.sin θ))) := by
    ring
  rw [re_rotation_smul_mk, h, Left.sign_neg, sign_mul (Real.sin θ * Real.cos θ),
    sign_pos (div_pos (by linarith) hN), mul_one]

/-- A point of the rotated imaginary axis above `I`, that is `rotation θ • i·y` with `1 < y`, and
with nonzero real part has `sin θ cos θ` of the sign opposite to that of its real part. -/
theorem sin_mul_cos_mul_re_rotation_smul_mk_neg (θ : ℝ) {y : ℝ} (hy₀ : 0 < y) (hy : 1 < y)
    (hz : (rotation θ • UpperHalfPlane.mk ⟨0, y⟩ hy₀).re ≠ 0) :
    Real.sin θ * Real.cos θ * (rotation θ • UpperHalfPlane.mk ⟨0, y⟩ hy₀).re < 0 := by
  have hsign := sign_re_rotation_smul_mk_of_one_lt θ hy₀ hy
  have hα0 : Real.sin θ * Real.cos θ ≠ 0 := fun h0 ↦
    hz (sign_eq_zero_iff.1 (by rw [hsign, h0, sign_zero, neg_zero]))
  rcases hα0.lt_or_gt with h | h
  · rw [sign_neg h, neg_neg] at hsign
    exact mul_neg_of_neg_of_pos h (sign_eq_one_iff.1 hsign)
  · rw [sign_pos h] at hsign
    exact mul_neg_of_pos_of_neg h (sign_eq_neg_one_iff.1 hsign)

/-- The semicircle case: the geodesic from `P` to `Q` is `toPoint P` followed by a rotation
by an angle `θ`, whose sign is opposite to that of `Q.re - P.re`, and the centre of the
semicircle through `P` and `Q` is `P.re - cos 2θ / sin 2θ · P.im`. -/
theorem exists_rotation_of_re_ne {P Q : ℍ} (hPQ : P.re ≠ Q.re) :
    ∃ θ : ℝ, geodesicBetween P Q = toPoint P * ↑(rotation θ) ∧
      0 < Real.sin θ * Real.cos θ * (P.re - Q.re) ∧
        circleCenter P Q = P.re -
          (Real.cos θ ^ 2 - Real.sin θ ^ 2) * P.im / (2 * (Real.sin θ * Real.cos θ)) := by
  obtain ⟨θ, hgb, hne, hθ⟩ :=
    exists_geodesicBetween_eq_toPoint_mul_rotation (fun h ↦ hPQ (h ▸ rfl) : P ≠ Q)
  set Q' : ℍ := (toPoint P)⁻¹ • Q
  set α := Real.sin θ * Real.cos θ
  set β := Real.cos θ ^ 2 - Real.sin θ ^ 2
  have hQ're : Q'.re = (Q.re - P.re) / P.im := re_toPoint_inv_smul P Q
  have hQ'n : Complex.normSq (Q' : ℂ) = Complex.normSq ((Q : ℂ) - P.re) / P.im ^ 2 :=
    normSq_toPoint_inv_smul P Q
  -- `Q'` lies on the rotated axis: the quadratic form vanishes at it
  have hd : Q' = rotation θ • UpperHalfPlane.mk ⟨0, Real.exp (dist UpperHalfPlane.I Q')⟩
      (Real.exp_pos _) := by
    have h := geodesicLine_geodesicBetween_dist UpperHalfPlane.I Q'
    rw [hθ, geodesicLine_def, UpperHalfPlane.pslMk_smul] at h
    exact h.symm
  have hE1 : α * (Complex.normSq (Q' : ℂ) - 1) + β * Q'.re = 0 := by
    have h0 : (((↑(rotation θ) : PSL(2, ℝ))⁻¹ • Q' : ℍ)).re = 0 := by
      rw [hd, ← UpperHalfPlane.pslMk_smul, inv_smul_smul]
      rfl
    rw [re_rotation_inv_smul, div_eq_zero_iff] at h0
    exact h0.resolve_right (normSq_sin_mul_add_cos_pos θ Q').ne'
  -- the sign of `α` is opposite to the sign of `Q.re - P.re`
  have hE2 : 0 < α * (P.re - Q.re) := by
    have hz : Q'.re ≠ 0 := by
      rw [hQ're]
      exact div_ne_zero (sub_ne_zero.2 (Ne.symm hPQ)) P.im_pos.ne'
    have h := sin_mul_cos_mul_re_rotation_smul_mk_neg θ (Real.exp_pos (dist UpperHalfPlane.I Q'))
      (Real.one_lt_exp_iff.2 (dist_pos.2 hne)) (hd ▸ hz)
    rw [← hd] at h
    rw [hQ're, ← mul_div_assoc, div_neg_iff] at h
    have := (h.resolve_left fun h ↦ P.im_pos.not_gt h.2).1
    linarith
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hE2
  -- identify the centre
  have hP := P.im_pos.ne'
  have hQP : Q.re - P.re ≠ 0 := sub_ne_zero.2 (Ne.symm hPQ)
  have hE1' : α * ((Q.re - P.re) ^ 2 + Q.im ^ 2 - P.im ^ 2) + β * P.im * (Q.re - P.re) = 0 := by
    rw [hQ're, hQ'n, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hE1
    field_simp at hE1
    linear_combination hE1
  have hcc : circleCenter P Q * (2 * (Q.re - P.re)) =
      Q.re ^ 2 + Q.im ^ 2 - (P.re ^ 2 + P.im ^ 2) := by
    rw [circleCenter, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hQP), Complex.normSq_apply,
      Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
    ring
  have hc : circleCenter P Q = P.re - β * P.im / (2 * α) := by
    have h2 : 2 * α * (Q.re - P.re) * (β * P.im / (2 * α)) = (Q.re - P.re) * (β * P.im) := by
      field_simp
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hα0) hQP) ?_
    rw [mul_sub (2 * α * (Q.re - P.re)) P.re, h2]
    linear_combination α * hcc + hE1'
  exact ⟨θ, hgb, hE2, hc⟩

/-- The semicircle case: after applying the inverse of the geodesic from `P` to `Q`, the real
part of a point is a positive multiple of `(P.re - Q.re) · (|z - c|² - |P - c|²)`, where `c` is
the centre of the semicircle through `P` and `Q`. -/
theorem exists_re_inv_geodesicBetween_smul_eq {P Q : ℍ} (hPQ : P.re ≠ Q.re) (z : ℍ) :
    ∃ κ : ℝ, 0 < κ ∧ ((geodesicBetween P Q)⁻¹ • z : ℍ).re =
      κ * ((P.re - Q.re) * (Complex.normSq ((z : ℂ) - circleCenter P Q) -
        Complex.normSq ((P : ℂ) - circleCenter P Q))) := by
  obtain ⟨θ, hgb, hE2, hc⟩ := exists_rotation_of_re_ne hPQ
  set α := Real.sin θ * Real.cos θ
  set β := Real.cos θ ^ 2 - Real.sin θ ^ 2
  have hP := P.im_pos.ne'
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hE2
  have hQP : P.re - Q.re ≠ 0 := sub_ne_zero.2 hPQ
  rw [hgb, mul_inv_rev, mul_smul, re_rotation_inv_smul, re_toPoint_inv_smul,
    normSq_toPoint_inv_smul]
  set N := Complex.normSq ((Real.sin θ : ℂ) * (((toPoint P)⁻¹ • z : ℍ) : ℂ) + Real.cos θ)
  have hN0 : 0 < N := normSq_sin_mul_add_cos_pos θ _
  have key : α * (Complex.normSq ((z : ℂ) - P.re) / P.im ^ 2 - 1) + β * ((z.re - P.re) / P.im) =
      (α / P.im ^ 2) * (Complex.normSq ((z : ℂ) - circleCenter P Q) -
        Complex.normSq ((P : ℂ) - circleCenter P Q)) := by
    rw [hc]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    field_simp
    ring
  rw [key]
  refine ⟨α * (P.re - Q.re) / (P.im ^ 2 * N * (P.re - Q.re) ^ 2),
    div_pos hE2 (by positivity), ?_⟩
  field_simp

/-- The semicircle case of the description of the half-planes of `geodesicBetween P Q`: the
right half-plane is the inside of the disc through `P` and `Q` centred on the real axis when
`Q` is to the right of `P`, and the outside when it is to the left. -/
theorem mem_rightHalfPlane_geodesicBetween_iff_of_re_ne {P Q : ℍ} (hPQ : P.re ≠ Q.re) (z : ℍ) :
    z ∈ rightHalfPlane (geodesicBetween P Q) ↔
      0 < (P.re - Q.re) * (Complex.normSq ((z : ℂ) - circleCenter P Q) -
        Complex.normSq ((P : ℂ) - circleCenter P Q)) := by
  obtain ⟨κ, hκ, h⟩ := exists_re_inv_geodesicBetween_smul_eq hPQ z
  rw [mem_rightHalfPlane_iff, h, mul_pos_iff_of_pos_left hκ]

/-- The left half-plane of the geodesic from `P` to `Q`, in the semicircle case. -/
theorem mem_leftHalfPlane_geodesicBetween_iff_of_re_ne {P Q : ℍ} (hPQ : P.re ≠ Q.re) (z : ℍ) :
    z ∈ leftHalfPlane (geodesicBetween P Q) ↔
      (P.re - Q.re) * (Complex.normSq ((z : ℂ) - circleCenter P Q) -
        Complex.normSq ((P : ℂ) - circleCenter P Q)) < 0 := by
  obtain ⟨κ, hκ, h⟩ := exists_re_inv_geodesicBetween_smul_eq hPQ z
  rw [mem_leftHalfPlane_iff, h]
  exact ⟨fun h ↦ neg_of_mul_neg_right h hκ.le, fun h ↦ mul_neg_of_pos_of_neg hκ h⟩

/-- The geodesic through `P` and `Q`, as a set, is the semicircle through them centred on the
real axis. -/
theorem mem_range_geodesicLine_geodesicBetween_iff_of_re_ne {P Q : ℍ} (hPQ : P.re ≠ Q.re)
    (z : ℍ) :
    z ∈ Set.range (geodesicLine (geodesicBetween P Q)) ↔
      Complex.normSq ((z : ℂ) - circleCenter P Q) =
        Complex.normSq ((P : ℂ) - circleCenter P Q) := by
  obtain ⟨κ, hκ, h⟩ := exists_re_inv_geodesicBetween_smul_eq hPQ z
  rw [mem_range_geodesicLine_iff, h, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [hκ.ne', hPQ]

/-- The geodesic from `P` to a point `Q` to its right runs clockwise along the semicircle through
them, so its right half-plane is the inside of the disc. -/
theorem mem_rightHalfPlane_geodesicBetween_iff_of_re_lt {P Q : ℍ} (hPQ : P.re < Q.re) (z : ℍ) :
    z ∈ rightHalfPlane (geodesicBetween P Q) ↔
      Complex.normSq ((z : ℂ) - circleCenter P Q) <
        Complex.normSq ((P : ℂ) - circleCenter P Q) := by
  rw [mem_rightHalfPlane_geodesicBetween_iff_of_re_ne hPQ.ne, ← neg_mul_neg, neg_sub, neg_sub,
    mul_pos_iff_of_pos_left (sub_pos.2 hPQ), sub_pos]

/-- The geodesic from `P` to a point `Q` to its left runs counterclockwise along the semicircle
through them, so its right half-plane is the outside of the disc. -/
theorem mem_rightHalfPlane_geodesicBetween_iff_of_lt_re {P Q : ℍ} (hPQ : Q.re < P.re) (z : ℍ) :
    z ∈ rightHalfPlane (geodesicBetween P Q) ↔
      Complex.normSq ((P : ℂ) - circleCenter P Q) <
        Complex.normSq ((z : ℂ) - circleCenter P Q) := by
  rw [mem_rightHalfPlane_geodesicBetween_iff_of_re_ne hPQ.ne',
    mul_pos_iff_of_pos_left (sub_pos.2 hPQ), sub_pos]

/-- The geodesic from `P` up to a point `Q` above it is the vertical line through `P`. -/
theorem geodesicBetween_eq_toPoint_of_re_eq {P Q : ℍ} (h : P.re = Q.re) (hPQ : P.im < Q.im) :
    geodesicBetween P Q = toPoint P := by
  symm
  refine eq_geodesicBetween_of_geodesicLine_eq (fun hne ↦ hPQ.ne (hne ▸ rfl)) ?_ ?_
  · rw [geodesicLine_zero, toPoint_smul_I]
  · rw [geodesicLine_def]
    apply UpperHalfPlane.coe_injective
    rw [coe_toPoint_smul, UpperHalfPlane.coe_mk, UpperHalfPlane.dist_of_re_eq h, Real.dist_eq,
      abs_of_neg (sub_neg.2 (Real.log_lt_log P.im_pos hPQ)), neg_sub, Real.exp_sub,
      Real.exp_log Q.im_pos, Real.exp_log P.im_pos]
    apply Complex.ext
    · simp [h]
    · simp
      field_simp

/-- The geodesic from `P` up to a point `Q` above it is a vertical line; its right half-plane is
the side of larger real part. -/
theorem mem_rightHalfPlane_geodesicBetween_iff_of_re_eq {P Q : ℍ} (h : P.re = Q.re)
    (hPQ : P.im < Q.im) (z : ℍ) :
    z ∈ rightHalfPlane (geodesicBetween P Q) ↔ P.re < z.re := by
  rw [geodesicBetween_eq_toPoint_of_re_eq h hPQ, mem_rightHalfPlane_iff, re_toPoint_inv_smul,
    div_pos_iff_of_pos_right P.im_pos, sub_pos]

/-- The velocity at `P` of the geodesic from `P` to `Q` is tangent to the semicircle through
them, with the clockwise orientation exactly when `Q` is to the right of `P`. -/
theorem exists_velocity_geodesicBetween_zero_eq {P Q : ℍ} (hPQ : P.re ≠ Q.re) :
    ∃ μ : ℝ, μ * (Q.re - P.re) < 0 ∧
      velocity (geodesicBetween P Q) 0 = μ * (Complex.I * ((P : ℂ) - circleCenter P Q)) := by
  obtain ⟨θ, hgb, hE2, hc⟩ := exists_rotation_of_re_ne hPQ
  have hα0 : Real.sin θ * Real.cos θ ≠ 0 := fun h ↦ by simp [h] at hE2
  refine ⟨2 * (Real.sin θ * Real.cos θ), ?_, ?_⟩
  · have _ : 2 * (Real.sin θ * Real.cos θ) * (Q.re - P.re) =
        -2 * (Real.sin θ * Real.cos θ * (P.re - Q.re)) := by ring
    linarith
  · rw [hgb, velocity_mul, geodesicLine_zero, UpperHalfPlane.pslMk_smul, rotation_smul_I,
      smulDeriv_toPoint, velocity_rotation_zero, hc, ← UpperHalfPlane.re_add_im P]
    have he : Complex.exp (2 * θ * Complex.I) =
        ((Real.cos θ : ℂ) + Real.sin θ * Complex.I) ^ 2 := by
      have h2θ : (2 * θ * Complex.I : ℂ) = θ * Complex.I + θ * Complex.I := by ring
      rw [h2θ, Complex.exp_add, Complex.exp_mul_I, sq, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [he]
    obtain ⟨hs, hcθ⟩ := mul_ne_zero_iff.1 hα0
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
      field_simp
      ring
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
      field_simp
      ring

/-- The velocity at `P` of the vertical geodesic from `P` to `Q` points up exactly when `Q` is
above `P`. -/
theorem exists_velocity_geodesicBetween_zero_eq_of_re_eq {P Q : ℍ} (h : P.re = Q.re)
    (hPQ : P ≠ Q) :
    ∃ μ : ℝ, 0 < μ ∧ velocity (geodesicBetween P Q) 0 = (μ * (Q.im - P.im)) * Complex.I := by
  rcases lt_trichotomy P.im Q.im with hlt | heq | hgt
  · refine ⟨P.im / (Q.im - P.im), div_pos P.im_pos (sub_pos.2 hlt), ?_⟩
    rw [geodesicBetween_eq_toPoint_of_re_eq h hlt, velocity_def, smulDeriv_toPoint, Real.exp_zero,
      Complex.ofReal_one, mul_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ (sub_pos.2 hlt).ne']
  · exact absurd (UpperHalfPlane.ext (Complex.ext h heq)) hPQ
  · have hne : P.im - Q.im ≠ 0 := (sub_pos.2 hgt).ne'
    refine ⟨Q.im * Real.exp (dist Q P) / (P.im - Q.im), by positivity, ?_⟩
    rw [geodesicBetween_swap hPQ.symm, geodesicBetween_eq_toPoint_of_re_eq h.symm hgt,
      velocity_mul_pslS, neg_zero, velocity_mul_dilation, add_zero, velocity_def,
      smulDeriv_toPoint]
    have hμ : Q.im * Real.exp (dist Q P) / (P.im - Q.im) * (Q.im - P.im) =
        -(Q.im * Real.exp (dist Q P)) := by
      field_simp
      ring
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, hμ]
    push_cast
    ring

/-- Given two points `p` and `q` of distinct real parts on a geodesic line, its velocity at `p`
is a nonzero real multiple of `Complex.I` times the radius from `circleCenter p q` to `p`. -/
theorem exists_velocity_eq_smul_I_mul_sub_circleCenter {g : PSL(2, ℝ)} {p q : ℍ}
    {s : ℝ} (hp : geodesicLine g s = p) (hq : q ∈ Set.range (geodesicLine g))
    (hpq : p.re ≠ q.re) :
    ∃ μ : ℝ, μ ≠ 0 ∧ velocity g s = μ • (Complex.I * ((p : ℂ) - circleCenter p q)) := by
  obtain ⟨t, rfl⟩ := hq
  subst p
  obtain ⟨μ, hμ, hv⟩ := exists_velocity_geodesicBetween_zero_eq hpq
  have hμ' : μ ≠ 0 := left_ne_zero_of_mul hμ.ne
  rw [← Complex.real_smul] at hv
  have hst : s ≠ t := fun h ↦ hpq (h ▸ rfl)
  rcases lt_or_gt_of_ne hst with hst | hts
  · rw [geodesicBetween_geodesicLine_of_lt g hst, velocity_mul_dilation, add_zero] at hv
    exact ⟨μ, hμ', hv⟩
  · have hbetween : geodesicBetween (geodesicLine g s) (geodesicLine g t) =
        (g * pslS) * ↑(dilation (-s)) := by
      simpa only [geodesicLine_mul_pslS, neg_neg] using
        geodesicBetween_geodesicLine_of_lt (g * pslS) (neg_lt_neg hts)
    rw [hbetween, velocity_mul_dilation, add_zero, velocity_mul_pslS, neg_neg] at hv
    exact ⟨-μ, neg_ne_zero.2 hμ', by rw [neg_smul μ (_ : ℂ), ← hv, neg_neg]⟩

/-- The velocity of the geodesic line from the finite ideal endpoint `a` to `b` is a nonzero
real multiple of `Complex.I` times the radius from `(a + b) / 2` to the current point. -/
theorem exists_velocity_eq_smul_I_mul_sub_add_div_two {g : PSL(2, ℝ)} {a b : ℝ}
    (ha : g • ((0 : ℝ) : OnePoint ℝ) = a) (hb : g • (∞ : OnePoint ℝ) = b) {p : ℍ} {s : ℝ}
    (hp : geodesicLine g s = p) :
    ∃ μ : ℝ, μ ≠ 0 ∧ velocity g s = μ • (Complex.I * ((p : ℂ) - ((a + b) / 2 : ℝ))) := by
  let q := geodesicLine g (s + 1)
  have hp' : p ∈ Set.range (geodesicLine g) := ⟨s, hp⟩
  have hq : q ∈ Set.range (geodesicLine g) := Set.mem_range_self (s + 1)
  have hpq : p.re ≠ q.re := fun hre ↦
    (lt_add_one s).ne (geodesicLine_injective g
      (hp.trans (injOn_re_range_geodesicLine ha hb hp' hq hre)))
  have hc : circleCenter p q = (a + b) / 2 := by
    apply circleCenter_eq_of_normSq_eq hpq
    rw [normSq_sub_eq_of_mem_range_geodesicLine ha hb hp',
      normSq_sub_eq_of_mem_range_geodesicLine ha hb hq]
    ring
  simpa only [hc] using exists_velocity_eq_smul_I_mul_sub_circleCenter hp hq hpq

/-! ### Geodesic lines through two points of a semicircle -/

/-- A geodesic line running between two points (other than `∞`) of a circle centred on the real
axis, with distinct real parts, lies on that circle. -/
theorem IsGeodesicFromTo.normSq_geodesicLine_sub {g : PSL(2, ℝ)} {p q : ℍ ⊕ OnePoint ℝ} {m r : ℝ}
    (hg : IsGeodesicFromTo g p q) (hp : p ≠ .inr ∞) (hq : q ≠ .inr ∞)
    (hpm : Complex.normSq (toComplex p - m) = r) (hqm : Complex.normSq (toComplex q - m) = r)
    (hre : (toComplex p).re ≠ (toComplex q).re) (t : ℝ) :
    Complex.normSq ((geodesicLine g t : ℂ) - m) = r := by
  obtain ⟨α, hα, hs⟩ := exists_sideForm_eq_mul_normSq_sub (hg.sideForm_toComplex_left hp)
    (hg.sideForm_toComplex_right hq) hpm hqm hre
  have h := (mem_range_geodesicLine_iff_sideForm_eq_zero g _).1 ⟨t, rfl⟩
  rw [hs, mul_eq_zero, sub_eq_zero] at h
  exact h.resolve_left hα

end TauCeti.UpperHalfPlane
