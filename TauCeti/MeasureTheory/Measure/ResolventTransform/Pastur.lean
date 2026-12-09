/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Pastur equation

For a finite measure `ν` on the real line, `t ≥ 0` and `z` in the upper half-plane, the
*Pastur equation* is the fixed-point equation
`m = ∫ (x - z - t m)⁻¹ dν(x)`, that is `m = m_ν(z + t m)` for the resolvent transform
`m_ν(w) = ∫ (x - w)⁻¹ dν(x)`. It is the self-consistent equation of the resolvent transform of a
deformed Wigner matrix `D + √t H` with `D` of limiting spectral law `ν`, and its solution is the
transform of the free convolution of `ν` with the semicircle law of variance `t`.

This file proves that the Pastur equation has exactly one solution `m` with `0 ≤ Im m`, that
the fixed-point iteration `m ↦ m_ν(z + t m)` converges to it from every starting value in the
closed upper half-plane, and that a solution on the whole upper half-plane is holomorphic there,
with derivative `m_ν'(w) / (1 - t m_ν'(w))` at `z`, where `w = z + t m(z)`.

The key estimate is a Schwarz–Pick type bound for resolvent transforms
(`MeasureTheory.norm_resolventTransform_sub_sq_mul_le`): for `w₁, w₂` in the same open half-plane,
`‖m_ν(w₁) - m_ν(w₂)‖² Im w₁ Im w₂ ≤ ‖w₁ - w₂‖² Im m_ν(w₁) Im m_ν(w₂)`.
It follows from the resolvent identity, the identity `Im m_ν(w) = Im w ∫ ‖(x - w)⁻¹‖² dν(x)` and
the Cauchy–Schwarz inequality. For the Pastur map `F(m) = m_ν(z + t m)` it gives the
contraction `‖F m₁ - F m₂‖² (Im z + t Im m₁)(Im z + t Im m₂) ≤ t² ‖m₁ - m₂‖² Im F(m₁) Im F(m₂)`.
At two fixed points `Im F(mᵢ) = Im mᵢ < Im z + t Im mᵢ`, which forces `m₁ = m₂`. Along the
iteration the imaginary parts stay below `ν(ℝ) / Im z`, so the ratio
`‖mₖ₊₁ - mₖ‖² / (Im mₖ₊₁ Im mₖ)` decays geometrically with ratio `κ²`,
`κ = t ν(ℝ) / ((Im z)² + t ν(ℝ)) < 1`. Hence the iterates form a Cauchy sequence, and their limit
solves the equation by continuity of the transform off the real axis. For the dependence on `z`,
the resolvent identity gives `(m(z') - m(z)) (1 - t J) = (z' - z) J` with
`J = ∫ (x - w')⁻¹ (x - w)⁻¹ dν(x)`, and the same Cauchy–Schwarz bound keeps `‖t J‖` away from `1`.
This makes `m` Lipschitz at `z`, and `J → m_ν'(w)` as `z' → z`.

## Main results

* `MeasureTheory.im_resolventTransform_eq_mul_integral`:
  `Im m_ν(w) = Im w ∫ ‖(x - w)⁻¹‖² dν(x)`.
* `MeasureTheory.norm_integral_resolvent_mul_resolvent_sq_mul_le`: the Cauchy–Schwarz bound
  `‖∫ (x - w₁)⁻¹ (x - w₂)⁻¹ dν‖² Im w₁ Im w₂ ≤ Im m_ν(w₁) Im m_ν(w₂)`.
* `MeasureTheory.norm_resolventTransform_sub_sq_mul_le`: the Schwarz–Pick type bound.
* `MeasureTheory.tendsto_integral_resolvent_mul_resolvent`: the divided difference
  `∫ (x - w')⁻¹ (x - w)⁻¹ dν(x)` tends to `m_ν'(w)` as `w' → w`.
* `TauCeti.Probability.norm_resolventTransform_add_mul_sub_sq_mul_le`: the contraction estimate
  for the Pastur map.
* `TauCeti.Probability.eq_of_resolventTransform_add_mul_eq`: uniqueness of solutions with
  nonnegative imaginary part.
* `TauCeti.Probability.existsUnique_resolventTransform_add_mul_eq`: existence and uniqueness.
* `TauCeti.Probability.tendsto_iterate_resolventTransform_add_mul`: convergence of the
  fixed-point iteration to the solution.
* `TauCeti.Probability.hasDerivAt_of_resolventTransform_add_mul_eq` and
  `TauCeti.Probability.differentiableOn_of_resolventTransform_add_mul_eq`: a solution on the
  upper half-plane is holomorphic there.

## References

* L. A. Pastur, *On the spectrum of random matrices*, Teoret. Mat. Fiz. 10 (1972).
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §5.4, Theorem 5.4.5.
-/

public section

noncomputable section

open Complex Filter Set
open scoped Topology

namespace Complex

/-- The squared norm of the real resolvent kernel is `((x - Re w)² + (Im w)²)⁻¹`. -/
theorem sq_norm_resolvent_real (w : ℂ) (x : ℝ) :
    ‖resolvent (R := ℝ) w x‖ ^ 2 = ((x - w.re) ^ 2 + w.im ^ 2)⁻¹ := by
  rw [resolvent_real_eq_inv, norm_inv, inv_pow, ← normSq_eq_norm_sq, normSq_apply]
  simp [sq]

end Complex

namespace MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The imaginary part of the transform of a finite measure is `Im w ∫ ‖(x - w)⁻¹‖² dμ(x)`. -/
theorem im_resolventTransform_eq_mul_integral (w : ℂ) :
    (resolventTransform μ w).im = w.im * ∫ x, ‖resolvent (R := ℝ) w x‖ ^ 2 ∂μ := by
  rw [im_resolventTransform, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Complex.sq_norm_resolvent_real, div_eq_mul_inv]

/-- **Cauchy–Schwarz for the resolvent product.** For `w₁` and `w₂` in the same open half-plane,
`‖∫ (x - w₁)⁻¹ (x - w₂)⁻¹ dμ(x)‖² Im w₁ Im w₂ ≤ Im m_μ(w₁) Im m_μ(w₂)`. -/
theorem norm_integral_resolvent_mul_resolvent_sq_mul_le {w₁ w₂ : ℂ} (hw : 0 < w₁.im * w₂.im) :
    ‖∫ x, resolvent (R := ℝ) w₁ x * resolvent (R := ℝ) w₂ x ∂μ‖ ^ 2 * (w₁.im * w₂.im) ≤
      (resolventTransform μ w₁).im * (resolventTransform μ w₂).im := by
  have h₁ : w₁.im ≠ 0 := left_ne_zero_of_mul hw.ne'
  have h₂ : w₂.im ≠ 0 := right_ne_zero_of_mul hw.ne'
  set f : ℝ → ℝ := fun x ↦ ‖resolvent (R := ℝ) w₁ x‖
  set g : ℝ → ℝ := fun x ↦ ‖resolvent (R := ℝ) w₂ x‖
  have hfi : Integrable f μ := (integrable_resolvent_of_im_ne_zero h₁).norm
  have hgi : Integrable g μ := (integrable_resolvent_of_im_ne_zero h₂).norm
  have hfm : AEStronglyMeasurable f μ :=
    (Complex.continuous_resolvent_real h₁).norm.aestronglyMeasurable
  have hgm : AEStronglyMeasurable g μ :=
    (Complex.continuous_resolvent_real h₂).norm.aestronglyMeasurable
  have hfb : ∀ᵐ x ∂μ, ‖f x‖ ≤ |w₁.im|⁻¹ :=
    ae_of_all _ fun x ↦ by simpa [f] using Complex.norm_resolvent_real_le w₁ x h₁
  have hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ |w₂.im|⁻¹ :=
    ae_of_all _ fun x ↦ by simpa [g] using Complex.norm_resolvent_real_le w₂ x h₂
  have hff : Integrable (fun x ↦ f x * f x) μ := hfi.mul_bdd hfm hfb
  have hfg : Integrable (fun x ↦ f x * g x) μ := hfi.mul_bdd hgm hgb
  have hgg : Integrable (fun x ↦ g x * g x) μ := hgi.mul_bdd hgm hgb
  -- The Cauchy–Schwarz inequality, from the nonnegativity of `∫ (s f - g)²`.
  have hCS : (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x * f x ∂μ) * ∫ x, g x * g x ∂μ := by
    have key (s : ℝ) : 0 ≤ (∫ x, f x * f x ∂μ) * (s * s) + (-2 * ∫ x, f x * g x ∂μ) * s +
        ∫ x, g x * g x ∂μ := by
      have h0 : 0 ≤ ∫ x, (s * f x - g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have he : ∫ x, (s * f x - g x) ^ 2 ∂μ =
          ∫ x, ((s * s) * (f x * f x) + (-2 * s) * (f x * g x) + g x * g x) ∂μ :=
        integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      have hsum : ∫ x, ((s * s) * (f x * f x) + (-2 * s) * (f x * g x) + g x * g x) ∂μ =
          (s * s) * (∫ x, f x * f x ∂μ) + (-2 * s) * (∫ x, f x * g x ∂μ) +
            ∫ x, g x * g x ∂μ := by
        rw [integral_add _ hgg, integral_add (hff.const_mul _) (hfg.const_mul _),
          integral_const_mul, integral_const_mul]
        exact (hff.const_mul _).add (hfg.const_mul _)
      rw [he, hsum] at h0
      linarith
    have h := discrim_le_zero key
    rw [discrim] at h
    nlinarith
  have hA : (resolventTransform μ w₁).im = w₁.im * ∫ x, f x * f x ∂μ := by
    simpa [f, sq] using im_resolventTransform_eq_mul_integral (μ := μ) w₁
  have hB : (resolventTransform μ w₂).im = w₂.im * ∫ x, g x * g x ∂μ := by
    simpa [g, sq] using im_resolventTransform_eq_mul_integral (μ := μ) w₂
  have hn : ‖∫ x, resolvent (R := ℝ) w₁ x * resolvent (R := ℝ) w₂ x ∂μ‖ ≤
      ∫ x, f x * g x ∂μ :=
    (norm_integral_le_integral_norm _).trans_eq (by simp [f, g])
  rw [hA, hB]
  calc ‖∫ x, resolvent (R := ℝ) w₁ x * resolvent (R := ℝ) w₂ x ∂μ‖ ^ 2 * (w₁.im * w₂.im)
      ≤ (∫ x, f x * g x ∂μ) ^ 2 * (w₁.im * w₂.im) := mul_le_mul_of_nonneg_right (by gcongr) hw.le
    _ ≤ ((∫ x, f x * f x ∂μ) * ∫ x, g x * g x ∂μ) * (w₁.im * w₂.im) :=
        mul_le_mul_of_nonneg_right hCS hw.le
    _ = _ := by ring

/-- **A Schwarz–Pick type bound for resolvent transforms.** For `w₁` and `w₂` in the same open
half-plane,
`‖m_μ(w₁) - m_μ(w₂)‖² Im w₁ Im w₂ ≤ ‖w₁ - w₂‖² Im m_μ(w₁) Im m_μ(w₂)`. -/
theorem norm_resolventTransform_sub_sq_mul_le {w₁ w₂ : ℂ} (hw : 0 < w₁.im * w₂.im) :
    ‖resolventTransform μ w₁ - resolventTransform μ w₂‖ ^ 2 * (w₁.im * w₂.im) ≤
      ‖w₁ - w₂‖ ^ 2 * ((resolventTransform μ w₁).im * (resolventTransform μ w₂).im) := by
  rw [resolventTransform_sub_resolventTransform (left_ne_zero_of_mul hw.ne')
    (right_ne_zero_of_mul hw.ne'), norm_mul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_integral_resolvent_mul_resolvent_sq_mul_le (μ := μ) hw)
    (by positivity)

/-- The divided difference `∫ (x - w')⁻¹ (x - w)⁻¹ dμ(x)` of the transform of a finite measure
tends to the derivative `m_μ'(w)` as `w' → w`, for `w` off the real axis. -/
theorem tendsto_integral_resolvent_mul_resolvent {w : ℂ} (hw : w.im ≠ 0) :
    Tendsto (fun w' ↦ ∫ x, resolvent (R := ℝ) w' x * resolvent (R := ℝ) w x ∂μ) (𝓝 w)
      (𝓝 (deriv (resolventTransform μ) w)) := by
  have hpos : 0 < |w.im| := abs_pos.2 hw
  have hev : ∀ᶠ w' in 𝓝 w, |w.im| / 2 < |w'.im| :=
    continuous_im.abs.continuousAt.eventually (lt_mem_nhds (half_lt_self hpos))
  have hbound {w' : ℂ} (hw' : |w.im| / 2 < |w'.im|) :
      ‖(∫ x, resolvent (R := ℝ) w' x * resolvent (R := ℝ) w x ∂μ) -
          deriv (resolventTransform μ) w‖ ≤
        μ.real univ / (|w.im| ^ 2 * (|w.im| / 2)) * ‖w' - w‖ := by
    rcases eq_or_ne w' w with rfl | hne
    · rw [(hasDerivAt_resolventTransform_of_im_ne_zero hw).deriv]
      simp [sq]
    · have hw'0 : w'.im ≠ 0 := abs_pos.1 ((half_pos hpos).trans hw')
      have hT := norm_resolventTransform_sub_sub_mul_deriv_le (μ := μ) hw hw'0
      rw [resolventTransform_sub_resolventTransform hw'0 hw, ← mul_sub, norm_mul] at hT
      refine le_of_mul_le_mul_left (hT.trans ?_) (norm_pos_iff.2 (sub_ne_zero.2 hne))
      calc ‖w' - w‖ ^ 2 / (|w.im| ^ 2 * |w'.im|) * μ.real univ
          ≤ ‖w' - w‖ ^ 2 / (|w.im| ^ 2 * (|w.im| / 2)) * μ.real univ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _)
              (mul_pos (pow_pos hpos 2) (half_pos hpos))
              (mul_le_mul_of_nonneg_left hw'.le (pow_nonneg (abs_nonneg _) 2)))
              measureReal_nonneg
        _ = ‖w' - w‖ * (μ.real univ / (|w.im| ^ 2 * (|w.im| / 2)) * ‖w' - w‖) := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hev.mono fun w' hw' ↦ hbound hw') ?_
  simpa only [mul_zero] using
    (tendsto_norm_sub_self w).const_mul (μ.real univ / (|w.im| ^ 2 * (|w.im| / 2)))

end MeasureTheory

namespace TauCeti.Probability

open MeasureTheory

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {t : ℝ} {z : ℂ}

private lemma im_add_mul_eq (m : ℂ) : (z + t * m).im = z.im + t * m.im := by
  simp

private lemma im_add_mul_pos (hz : 0 < z.im) (ht : 0 ≤ t) {m : ℂ} (hm : 0 ≤ m.im) :
    0 < (z + t * m).im := by
  rw [im_add_mul_eq]
  positivity

/-- **Contraction estimate for the Pastur map** `F(m) = m_ν(z + t m)`. For `t ≥ 0`, `Im z > 0` and
`m₁, m₂` in the closed upper half-plane,
`‖F m₁ - F m₂‖² (Im z + t Im m₁)(Im z + t Im m₂) ≤ t² ‖m₁ - m₂‖² Im F(m₁) Im F(m₂)`. -/
theorem norm_resolventTransform_add_mul_sub_sq_mul_le (hz : 0 < z.im) (ht : 0 ≤ t) {m₁ m₂ : ℂ}
    (h₁ : 0 ≤ m₁.im) (h₂ : 0 ≤ m₂.im) :
    ‖resolventTransform ν (z + t * m₁) - resolventTransform ν (z + t * m₂)‖ ^ 2 *
        ((z.im + t * m₁.im) * (z.im + t * m₂.im)) ≤
      t ^ 2 * ‖m₁ - m₂‖ ^ 2 *
        ((resolventTransform ν (z + t * m₁)).im * (resolventTransform ν (z + t * m₂)).im) := by
  have h := norm_resolventTransform_sub_sq_mul_le (μ := ν)
    (mul_pos (im_add_mul_pos hz ht h₁) (im_add_mul_pos hz ht h₂))
  rwa [im_add_mul_eq, im_add_mul_eq, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, mul_pow,
    norm_real, Real.norm_eq_abs, sq_abs] at h

/-- **Uniqueness for the Pastur equation.** For `t ≥ 0` and `Im z > 0`, the equation
`m = m_ν(z + t m)` has at most one solution with `0 ≤ Im m`. -/
theorem eq_of_resolventTransform_add_mul_eq (hz : 0 < z.im) (ht : 0 ≤ t) {m₁ m₂ : ℂ}
    (h₁ : 0 ≤ m₁.im) (h₂ : 0 ≤ m₂.im) (hm₁ : resolventTransform ν (z + t * m₁) = m₁)
    (hm₂ : resolventTransform ν (z + t * m₂) = m₂) : m₁ = m₂ := by
  have h := norm_resolventTransform_add_mul_sub_sq_mul_le (ν := ν) hz ht h₁ h₂
  rw [hm₁, hm₂] at h
  have ha₁ : 0 ≤ t * m₁.im := mul_nonneg ht h₁
  have ha₂ : 0 ≤ t * m₂.im := mul_nonneg ht h₂
  have hP : t ^ 2 * (m₁.im * m₂.im) < (z.im + t * m₁.im) * (z.im + t * m₂.im) := by
    nlinarith
  have hD : ‖m₁ - m₂‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖m₁ - m₂‖]
  rw [← sub_eq_zero, ← norm_eq_zero]
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hD (sq_nonneg _))

/-- For a nonzero finite measure, a solution of the Pastur equation with `0 ≤ Im m` has
`0 < Im m`. -/
theorem im_pos_of_resolventTransform_add_mul_eq (hν : ν ≠ 0) (hz : 0 < z.im) (ht : 0 ≤ t)
    {m : ℂ} (hm : 0 ≤ m.im) (heq : resolventTransform ν (z + t * m) = m) : 0 < m.im :=
  heq ▸ im_resolventTransform_pos hν (im_add_mul_pos hz ht hm)

/-- The imaginary part of `m_ν(z + t m)` is at most `ν(ℝ) / Im z` for `0 ≤ Im m`. -/
private lemma im_resolventTransform_add_mul_le (hz : 0 < z.im) (ht : 0 ≤ t) {m : ℂ}
    (hm : 0 ≤ m.im) : (resolventTransform ν (z + t * m)).im ≤ ν.real univ / z.im := by
  have hw := im_add_mul_pos hz ht hm
  refine (im_le_norm _).trans ((norm_resolventTransform_le hw.ne').trans ?_)
  rw [abs_of_pos hw, im_add_mul_eq, div_eq_inv_mul]
  gcongr
  exact le_add_of_nonneg_right (mul_nonneg ht hm)

/-- One step of the Pastur map contracts `‖a - b‖² / (Im a Im b)` by the factor `κ²`, where
`κ = t ν(ℝ) / ((Im z)² + t ν(ℝ)) < 1`, on the strip `0 ≤ Im ≤ ν(ℝ) / Im z`. -/
private lemma norm_sub_sq_le_of_le_mul (hν : ν ≠ 0) (hz : 0 < z.im) (ht : 0 ≤ t) {a b : ℂ}
    (ha : 0 ≤ a.im) (hb : 0 ≤ b.im) (ha' : a.im ≤ ν.real univ / z.im)
    (hb' : b.im ≤ ν.real univ / z.im) {r : ℝ} (hr : 0 ≤ r)
    (hab : ‖a - b‖ ^ 2 ≤ r * (a.im * b.im)) :
    ‖resolventTransform ν (z + t * a) - resolventTransform ν (z + t * b)‖ ^ 2 ≤
      (t * ν.real univ / (z.im ^ 2 + t * ν.real univ)) ^ 2 * r *
        ((resolventTransform ν (z + t * a)).im * (resolventTransform ν (z + t * b)).im) := by
  set κ := t * ν.real univ / (z.im ^ 2 + t * ν.real univ)
  have hden : 0 < z.im ^ 2 + t * ν.real univ := by positivity
  -- The factor `t y / (Im z + t y)` is at most `κ` for `y ≤ ν(ℝ) / Im z`.
  have hkey {y : ℝ} (hy : y ≤ ν.real univ / z.im) : t * y ≤ κ * (z.im + t * y) := by
    have hyη : y * z.im ≤ ν.real univ := (le_div_iff₀ hz).1 hy
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    nlinarith [mul_le_mul_of_nonneg_left hyη (mul_nonneg ht hz.le)]
  have hQ : 0 < (z.im + t * a.im) * (z.im + t * b.im) := by positivity
  have hFa := (im_resolventTransform_pos hν (im_add_mul_pos hz ht ha)).le
  have hFb := (im_resolventTransform_pos hν (im_add_mul_pos hz ht hb)).le
  have h2 : t ^ 2 * (a.im * b.im) ≤ κ ^ 2 * ((z.im + t * a.im) * (z.im + t * b.im)) := by
    calc t ^ 2 * (a.im * b.im) = (t * a.im) * (t * b.im) := by ring
      _ ≤ (κ * (z.im + t * a.im)) * (κ * (z.im + t * b.im)) :=
        mul_le_mul (hkey ha') (hkey hb') (mul_nonneg ht hb) (by positivity)
      _ = _ := by ring
  refine le_of_mul_le_mul_right ?_ hQ
  calc ‖resolventTransform ν (z + t * a) - resolventTransform ν (z + t * b)‖ ^ 2 *
        ((z.im + t * a.im) * (z.im + t * b.im))
      ≤ t ^ 2 * ‖a - b‖ ^ 2 *
          ((resolventTransform ν (z + t * a)).im * (resolventTransform ν (z + t * b)).im) :=
        norm_resolventTransform_add_mul_sub_sq_mul_le hz ht ha hb
    _ ≤ t ^ 2 * (r * (a.im * b.im)) *
          ((resolventTransform ν (z + t * a)).im * (resolventTransform ν (z + t * b)).im) := by
        gcongr
    _ = r * ((resolventTransform ν (z + t * a)).im * (resolventTransform ν (z + t * b)).im) *
          (t ^ 2 * (a.im * b.im)) := by ring
    _ ≤ r * ((resolventTransform ν (z + t * a)).im * (resolventTransform ν (z + t * b)).im) *
          (κ ^ 2 * ((z.im + t * a.im) * (z.im + t * b.im))) := by gcongr
    _ = _ := by ring

/-- A limit of a Pastur iteration in the closed upper half-plane solves the Pastur equation. -/
private lemma resolventTransform_add_mul_eq_of_tendsto (hz : 0 < z.im) (ht : 0 ≤ t)
    {u : ℕ → ℂ} {m : ℂ} (hu : ∀ k, u (k + 1) = resolventTransform ν (z + t * u k))
    (hpos : ∀ k, 0 ≤ (u k).im) (hm : Tendsto u atTop (𝓝 m)) :
    0 ≤ m.im ∧ resolventTransform ν (z + t * m) = m := by
  have hmim : 0 ≤ m.im :=
    ge_of_tendsto ((continuous_im.tendsto m).comp hm) (Eventually.of_forall hpos)
  have hcont : ContinuousAt (fun m : ℂ ↦ resolventTransform ν (z + t * m)) m :=
    ContinuousAt.comp (f := fun m : ℂ ↦ z + t * m)
      (continuousAt_resolventTransform_of_im_ne_zero (im_add_mul_pos hz ht hmim).ne')
      (by fun_prop)
  refine ⟨hmim, tendsto_nhds_unique (hcont.tendsto.comp hm) ?_⟩
  have : (fun m : ℂ ↦ resolventTransform ν (z + t * m)) ∘ u = fun k ↦ u (k + 1) :=
    funext fun k ↦ (hu k).symm
  rw [this]
  exact hm.comp (tendsto_add_atTop_nat 1)

/-- Along the Pastur iteration started in the closed upper half-plane, the ratio
`‖mₖ₊₁ - mₖ‖² / (Im mₖ₊₁ Im mₖ)` decays geometrically, so the iterates converge to a solution. -/
private lemma exists_tendsto_iterate (hν : ν ≠ 0) (hz : 0 < z.im) (ht : 0 ≤ t) {m₀ : ℂ}
    (hm₀ : 0 ≤ m₀.im) : ∃ m : ℂ, 0 ≤ m.im ∧ resolventTransform ν (z + t * m) = m ∧
      Tendsto (fun k ↦ (fun m ↦ resolventTransform ν (z + t * m))^[k] m₀) atTop (𝓝 m) := by
  set F : ℂ → ℂ := fun m ↦ resolventTransform ν (z + t * m)
  have hiter (k : ℕ) : 0 ≤ (F^[k] m₀).im := by
    induction k with
    | zero => exact hm₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (im_resolventTransform_pos hν (im_add_mul_pos hz ht ih)).le
  set u : ℕ → ℂ := fun k ↦ F^[k + 1] m₀ with hu
  have hu_succ (k : ℕ) : u (k + 1) = resolventTransform ν (z + t * u k) :=
    Function.iterate_succ_apply' F (k + 1) m₀
  have hupos (k : ℕ) : 0 < (u k).im := by
    simp only [hu, Function.iterate_succ_apply']
    exact im_resolventTransform_pos hν (im_add_mul_pos hz ht (hiter k))
  have hule (k : ℕ) : (u k).im ≤ ν.real univ / z.im := by
    simp only [hu, Function.iterate_succ_apply']
    exact im_resolventTransform_add_mul_le hz ht (hiter k)
  set κ := t * ν.real univ / (z.im ^ 2 + t * ν.real univ) with hκ
  have hκ1 : κ < 1 := (div_lt_one (by positivity)).2 (by nlinarith)
  set M := ‖u 1 - u 0‖ ^ 2 / ((u 1).im * (u 0).im)
  have hM : 0 ≤ M := div_nonneg (sq_nonneg _) (mul_pos (hupos 1) (hupos 0)).le
  have hstep (k : ℕ) :
      ‖u (k + 1) - u k‖ ^ 2 ≤ κ ^ (2 * k) * M * ((u (k + 1)).im * (u k).im) := by
    induction k with
    | zero => simp [M, div_mul_cancel₀ _ (mul_pos (hupos 1) (hupos 0)).ne']
    | succ k ih =>
      have h := norm_sub_sq_le_of_le_mul hν hz ht (hupos (k + 1)).le (hupos k).le (hule _)
        (hule _) (by positivity) ih
      rw [← hu_succ, ← hu_succ, ← hκ] at h
      exact h.trans_eq (by ring)
  have hbound (k : ℕ) : dist (u k) (u (k + 1)) ≤ √M * (ν.real univ / z.im) * κ ^ k := by
    rw [dist_comm, dist_eq_norm]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    calc ‖u (k + 1) - u k‖ ^ 2 ≤ κ ^ (2 * k) * M * ((u (k + 1)).im * (u k).im) := hstep k
      _ ≤ κ ^ (2 * k) * M * ((ν.real univ / z.im) * (ν.real univ / z.im)) := by
          gcongr
          exacts [(hupos _).le, hule _, hule _]
      _ = (√M * (ν.real univ / z.im) * κ ^ k) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hM]
          ring
  obtain ⟨m, hm⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric κ _ hκ1 hbound)
  obtain ⟨hmim, hFm⟩ := resolventTransform_add_mul_eq_of_tendsto hz ht hu_succ
    (fun k ↦ (hupos k).le) hm
  exact ⟨m, hmim, hFm, (tendsto_add_atTop_iff_nat (f := fun k ↦ F^[k] m₀) 1).1 hm⟩

/-- **Existence and uniqueness for the Pastur equation.** For a finite measure `ν` on the real
line, `t ≥ 0` and `Im z > 0`, the equation `m = m_ν(z + t m)` has exactly one solution with
`0 ≤ Im m`. -/
theorem existsUnique_resolventTransform_add_mul_eq (hz : 0 < z.im) (ht : 0 ≤ t) :
    ∃! m : ℂ, 0 ≤ m.im ∧ resolventTransform ν (z + t * m) = m := by
  obtain ⟨m, hm, heq⟩ : ∃ m : ℂ, 0 ≤ m.im ∧ resolventTransform ν (z + t * m) = m := by
    rcases eq_or_ne ν 0 with rfl | hν
    · exact ⟨0, le_rfl, by simp⟩
    · obtain ⟨m, hm, heq, -⟩ := exists_tendsto_iterate hν hz ht (m₀ := 0) le_rfl
      exact ⟨m, hm, heq⟩
  exact ⟨m, ⟨hm, heq⟩, fun m' ⟨hm', heq'⟩ ↦
    eq_of_resolventTransform_add_mul_eq hz ht hm' hm heq' heq⟩

/-- **Convergence of the Pastur iteration.** For `t ≥ 0` and `Im z > 0`, the iterates of
`m ↦ m_ν(z + t m)` started anywhere in the closed upper half-plane converge to the solution of
the Pastur equation. -/
theorem tendsto_iterate_resolventTransform_add_mul (hz : 0 < z.im) (ht : 0 ≤ t) {m₀ m : ℂ}
    (hm₀ : 0 ≤ m₀.im) (hm : 0 ≤ m.im) (heq : resolventTransform ν (z + t * m) = m) :
    Tendsto (fun k ↦ (fun m ↦ resolventTransform ν (z + t * m))^[k] m₀) atTop (𝓝 m) := by
  rcases eq_or_ne ν 0 with rfl | hν
  · obtain rfl : m = 0 := by simpa using heq.symm
    refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_const_nhds.congr fun k ↦ ?_)
    simp [Function.iterate_succ_apply']
  · obtain ⟨m', hm', heq', hlim⟩ := exists_tendsto_iterate hν hz ht hm₀
    rwa [eq_of_resolventTransform_add_mul_eq hz ht hm hm' heq heq']

section Analytic

variable {f : ℂ → ℂ}

/-- The resolvent identity along a solution `f` of the Pastur equation:
`(f z' - f z) (1 - t J) = (z' - z) J` with `J = ∫ (x - w')⁻¹ (x - w)⁻¹ dν(x)`,
`w = z + t f z` and `w' = z' + t f z'`. -/
private lemma sub_mul_one_sub_eq (ht : 0 ≤ t)
    (hf : ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im ∧ resolventTransform ν (z + t * f z) = f z)
    {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im) :
    (f z' - f z) * (1 - t * ∫ x, resolvent (R := ℝ) (z' + t * f z') x *
        resolvent (R := ℝ) (z + t * f z) x ∂ν) =
      (z' - z) * ∫ x, resolvent (R := ℝ) (z' + t * f z') x *
        resolvent (R := ℝ) (z + t * f z) x ∂ν := by
  have h := resolventTransform_sub_resolventTransform (μ := ν)
    (im_add_mul_pos hz' ht (hf z' hz').1).ne' (im_add_mul_pos hz ht (hf z hz).1).ne'
  rw [(hf z' hz').2, (hf z hz).2] at h
  linear_combination h

/-- Along a solution `f` of the Pastur equation, `‖1 - t J‖ ≥ (1 - q) / 2` with
`q = t Im f(z) / Im w < 1`, in the notation of `sub_mul_one_sub_eq`. -/
private lemma one_sub_div_two_le_norm (ht : 0 ≤ t)
    (hf : ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im ∧ resolventTransform ν (z + t * f z) = f z)
    {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im) :
    (1 - t * (f z).im / (z + t * f z).im) / 2 ≤
      ‖1 - t * ∫ x, resolvent (R := ℝ) (z' + t * f z') x *
        resolvent (R := ℝ) (z + t * f z) x ∂ν‖ := by
  obtain ⟨hfz, hfeq⟩ := hf z hz
  obtain ⟨hfz', hfeq'⟩ := hf z' hz'
  have hw := im_add_mul_pos hz ht hfz
  have hw' := im_add_mul_pos hz' ht hfz'
  have h := norm_integral_resolvent_mul_resolvent_sq_mul_le (μ := ν) (mul_pos hw' hw)
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ x, resolvent (R := ℝ) (z' + t * f z') x *
      resolvent (R := ℝ) (z + t * f z) x ∂ν := ⟨_, rfl⟩
  rw [← hI, hfeq', hfeq] at h
  rw [← hI]
  have h1 : t * (f z').im ≤ (z' + t * f z').im := by
    rw [im_add_mul_eq]
    linarith
  -- Cauchy–Schwarz gives `‖t I‖² ≤ q`.
  have hx : ‖(t : ℂ) * I‖ ^ 2 * (z + t * f z).im ≤ t * (f z).im := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht, mul_pow]
    refine le_of_mul_le_mul_right ?_ hw'
    have := mul_nonneg ht hfz
    calc t ^ 2 * ‖I‖ ^ 2 * (z + t * f z).im * (z' + t * f z').im
        = t ^ 2 * (‖I‖ ^ 2 * ((z' + t * f z').im * (z + t * f z).im)) := by ring
      _ ≤ t ^ 2 * ((f z').im * (f z).im) := by gcongr
      _ = (t * (f z').im) * (t * (f z).im) := by ring
      _ ≤ (z' + t * f z').im * (t * (f z).im) := by gcongr
      _ = t * (f z).im * (z' + t * f z').im := by ring
  have hq : ‖(t : ℂ) * I‖ ^ 2 ≤ t * (f z).im / (z + t * f z).im := (le_div_iff₀ hw).2 hx
  have h2 := norm_sub_norm_le (1 : ℂ) (t * I)
  rw [norm_one] at h2
  nlinarith [sq_nonneg (‖(t : ℂ) * I‖ - 1)]

/-- A solution of the Pastur equation on the upper half-plane is continuous there. -/
theorem continuousAt_of_resolventTransform_add_mul_eq (ht : 0 ≤ t)
    (hf : ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im ∧ resolventTransform ν (z + t * f z) = f z)
    (hz : 0 < z.im) : ContinuousAt f z := by
  have hw := im_add_mul_pos hz ht (hf z hz).1
  obtain ⟨q, hq⟩ : ∃ q, q = t * (f z).im / (z + t * f z).im := ⟨_, rfl⟩
  have hq1 : q < 1 := hq ▸ (div_lt_one hw).2 (by rw [im_add_mul_eq]; linarith)
  obtain ⟨K, hK⟩ : ∃ K, K = 2 / z.im * (z + t * f z).im⁻¹ * ν.real univ := ⟨_, rfl⟩
  have hbound {z' : ℂ} (hz' : z.im / 2 < z'.im) :
      ‖f z' - f z‖ ≤ K / ((1 - q) / 2) * ‖z' - z‖ := by
    have hz'0 : 0 < z'.im := (half_pos hz).trans hz'
    have hw' := im_add_mul_pos hz'0 ht (hf z' hz'0).1
    obtain ⟨J, hJ⟩ : ∃ J, J = ∫ x, resolvent (R := ℝ) (z' + t * f z') x *
        resolvent (R := ℝ) (z + t * f z) x ∂ν := ⟨_, rfl⟩
    have hid := sub_mul_one_sub_eq ht hf hz hz'0
    have hlow := one_sub_div_two_le_norm ht hf hz hz'0
    rw [← hJ] at hid hlow
    rw [← hq] at hlow
    have hJK : ‖J‖ ≤ K := by
      rw [hJ, hK]
      refine norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul]
      refine mul_le_mul ((Complex.norm_resolvent_real_le _ x hw'.ne').trans ?_)
        ((Complex.norm_resolvent_real_le _ x hw.ne').trans_eq (by rw [abs_of_pos hw]))
        (norm_nonneg _) (by positivity)
      rw [abs_of_pos hw', inv_le_comm₀ hw' (by positivity), inv_div, im_add_mul_eq]
      nlinarith [mul_nonneg ht (hf z' hz'0).1]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    calc ‖f z' - f z‖ * ((1 - q) / 2) ≤ ‖f z' - f z‖ * ‖1 - t * J‖ :=
          mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
      _ = ‖z' - z‖ * ‖J‖ := by rw [← norm_mul, ← norm_mul, hid]
      _ ≤ ‖z' - z‖ * K := mul_le_mul_of_nonneg_left hJK (norm_nonneg _)
      _ = K * ‖z' - z‖ := by ring
  have hev : ∀ᶠ z' in 𝓝 z, z.im / 2 < z'.im :=
    continuous_im.continuousAt.eventually (lt_mem_nhds (half_lt_self hz))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hev.mono fun z' hz' ↦ hbound hz') ?_
  simpa only [mul_zero] using (tendsto_norm_sub_self z).const_mul (K / ((1 - q) / 2))

/-- **The solution of the Pastur equation is analytic.** Let `t ≥ 0` and let `f` solve the Pastur
equation `f z = m_ν(z + t f z)` with `0 ≤ Im f z` at every point of the upper half-plane. Then `f`
is complex differentiable at each such `z`, with derivative `m_ν'(w) / (1 - t m_ν'(w))`, where
`w = z + t f z`. -/
theorem hasDerivAt_of_resolventTransform_add_mul_eq (ht : 0 ≤ t)
    (hf : ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im ∧ resolventTransform ν (z + t * f z) = f z)
    (hz : 0 < z.im) :
    HasDerivAt f (deriv (resolventTransform ν) (z + t * f z) /
      (1 - t * deriv (resolventTransform ν) (z + t * f z))) z := by
  have hw := im_add_mul_pos hz ht (hf z hz).1
  obtain ⟨J, hJ⟩ : ∃ J : ℂ → ℂ, ∀ z', J z' = ∫ x, resolvent (R := ℝ) (z' + t * f z') x *
      resolvent (R := ℝ) (z + t * f z) x ∂ν := ⟨_, fun _ ↦ rfl⟩
  have hne {z' : ℂ} (hz' : 0 < z'.im) : 1 - t * J z' ≠ 0 := fun h0 ↦ by
    have h := one_sub_div_two_le_norm ht hf hz hz'
    rw [← hJ, h0, norm_zero] at h
    have : t * (f z).im / (z + t * f z).im < 1 :=
      (div_lt_one hw).2 (by rw [im_add_mul_eq]; linarith [hz, (hf z hz).1])
    linarith
  -- `J z' → m_ν'(w)` as `z' → z`, by continuity of `f`.
  have hJt : Tendsto J (𝓝 z) (𝓝 (deriv (resolventTransform ν) (z + t * f z))) :=
    ((tendsto_integral_resolvent_mul_resolvent (μ := ν) hw.ne').comp (tendsto_id.add
      (tendsto_const_nhds.mul (continuousAt_of_resolventTransform_add_mul_eq ht hf hz)))).congr
      fun z' ↦ (hJ z').symm
  have hJz : J z = deriv (resolventTransform ν) (z + t * f z) := by
    rw [hJ, (hasDerivAt_resolventTransform_of_im_ne_zero hw.ne').deriv]
    simp [sq]
  -- Off `z`, the slope of `f` is `J / (1 - t J)`.
  have hev : ∀ᶠ z' in 𝓝 z, 0 < z'.im := continuous_im.continuousAt.eventually (lt_mem_nhds hz)
  have hslope : (fun z' ↦ J z' / (1 - t * J z')) =ᶠ[𝓝[≠] z] slope f z := by
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with z' hz' hzz
    have hid := sub_mul_one_sub_eq ht hf hz hz'
    rw [← hJ] at hid
    rw [slope_def_field, div_eq_div_iff (hne hz') (sub_ne_zero.2 hzz)]
    linear_combination -hid
  rw [hasDerivAt_iff_tendsto_slope]
  refine Tendsto.congr' hslope ?_
  exact (hJt.div (tendsto_const_nhds.sub (tendsto_const_nhds.mul hJt))
    (by rw [← hJz]; exact hne hz)).mono_left nhdsWithin_le_nhds

/-- A solution of the Pastur equation on the upper half-plane is holomorphic there. -/
theorem differentiableOn_of_resolventTransform_add_mul_eq (ht : 0 ≤ t)
    (hf : ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im ∧ resolventTransform ν (z + t * f z) = f z) :
    DifferentiableOn ℂ f {z : ℂ | 0 < z.im} := fun _ hz ↦
  (hasDerivAt_of_resolventTransform_add_mul_eq ht hf hz).differentiableAt.differentiableWithinAt

end Analytic

end TauCeti.Probability
