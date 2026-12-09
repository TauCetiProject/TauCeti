/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Basic.Complex.OneAddOfRealMul
public import TauCeti.Probability.Distributions.MarchenkoPastur.Companion
import TauCeti.Basic.Complex.OfRealSub
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Silverstein's equation

Let `ν` be a finite measure on `ℝ`, `y ≥ 0` and `z` in the upper half-plane. *Silverstein's
equation* asks for `m` in the upper half-plane with

`z = -m⁻¹ + y ∫ t / (1 + t m) dν(t)`.

When `ν` is the limiting spectral law of population covariance matrices `T_p` and `p / n → y`,
the companion transform `-(1 - y) / z + y m(z)` of the limiting spectral law of
`T_p^{1/2} X Xᴴ T_p^{1/2} / n` solves it (Bai 1999, (3.9)). This file proves that the solution is
unique and, when `ν` has a finite second moment, that it exists and is the limit of the fixed-point
iteration `m ↦ -(z - y ∫ t / (1 + t m) dν)⁻¹` from any point of the upper half-plane. For `ν = δ₁`
the equation is the companion quadratic equation of the Marchenko–Pastur law, and its unique
solution is `TauCeti.Probability.marchenkoPasturCompanion`.

Write `f(t) = t / (1 + t m)`. Taking imaginary parts gives
`Im z = Im m (|m|⁻² - y ∫ |f|² dν)`, so `y |m|² ∫ |f|² dν < 1` at every solution. Two solutions
`m₁ ≠ m₂` would satisfy `1 = y m₁ m₂ ∫ f₁ f₂ dν`. By the Cauchy–Schwarz inequality the right side
has modulus at most `(y |m₁|² ∫ |f₁|² dν)^(1/2) (y |m₂|² ∫ |f₂|² dν)^(1/2) < 1`.

For existence, let `Φ(m) = -(z - y ∫ f dν)⁻¹`. Then `Im Φ(m) = |Φ(m)|² (Im z + y Im m ∫ |f|² dν)`,
so `Φ` maps the upper half-plane into the region `Im z |m|² ≤ Im m`. The same Cauchy–Schwarz
argument gives `|Φ m₁ - Φ m₂|² / (Im Φ m₁ Im Φ m₂) ≤ c² |m₁ - m₂|² / (Im m₁ Im m₂)`. In that
region the ratio `c = D / (Im z + D)`, with `D = y (Im z)⁻¹ ∫ t² dν`, is uniform. So the iterates
form a Cauchy sequence whose limit is a fixed point.

## Main definitions

* `TauCeti.Probability.IsSilversteinSolution ν y z m`: `m` lies in the upper half-plane and
  solves Silverstein's equation.
* `TauCeti.Probability.silversteinMap ν y z`: the fixed-point map
  `m ↦ -(z - y ∫ t / (1 + t m) dν)⁻¹`.

## Main results

* `TauCeti.Probability.IsSilversteinSolution.im_eq`: the imaginary part of the equation.
* `TauCeti.Probability.IsSilversteinSolution.mul_sq_norm_mul_integral_lt_one`: the strict
  bound `y |m|² ∫ |f|² dν < 1`.
* `TauCeti.Probability.IsSilversteinSolution.norm_le_inv_im`: every solution has
  `|m| ≤ (Im z)⁻¹`.
* `TauCeti.Probability.IsSilversteinSolution.unique`: there is at most one solution.
* `TauCeti.Probability.existsUnique_isSilversteinSolution`: if `∫ t² dν < ∞`, there is exactly
  one solution.
* `TauCeti.Probability.IsSilversteinSolution.tendsto_iterate_silversteinMap`: if
  `∫ t² dν < ∞`, the iterates of `silversteinMap` converge to the solution from any starting
  point of the upper half-plane.
* `TauCeti.Probability.isSilversteinSolution_dirac_one_iff`: for `ν = δ₁` the equation is
  `z m² + (z + 1 - y) m + 1 = 0`.
* `TauCeti.Probability.isSilversteinSolution_dirac_one_iff_eq_marchenkoPasturCompanion`: for
  `ν = δ₁` the unique solution is the companion transform of the Marchenko–Pastur law `MP_y`.

## References

* Z. D. Bai, *Methodologies in spectral analysis of large dimensional random matrices, a review*,
  Statistica Sinica 9 (1999), §3.1.3, (3.9).
* J. W. Silverstein, Z. D. Bai, *On the empirical distribution of eigenvalues of a class of large
  dimensional random matrices*, J. Multivariate Anal. 54 (1995), 175–192, §5.
-/

public section

noncomputable section

open MeasureTheory Complex Filter
open scoped NNReal Topology

namespace TauCeti.Probability

variable {ν : Measure ℝ} {y : ℝ≥0} {z m m₁ m₂ : ℂ}

/-- For a finite measure `ν` and `m` off the real axis, `t ↦ t / (1 + t m)` is `ν`-integrable. -/
theorem integrable_ofReal_div_one_add_ofReal_mul [IsFiniteMeasure ν] (hm : m.im ≠ 0) :
    Integrable (fun t : ℝ ↦ (t : ℂ) / (1 + t * m)) ν :=
  Integrable.of_bound
    (continuous_ofReal.div (by fun_prop)
      (Complex.one_add_ofReal_mul_ne_zero hm)).aestronglyMeasurable
    _ (ae_of_all _ (Complex.norm_ofReal_div_one_add_ofReal_mul_le hm))

/-- For a finite measure `ν` and `m` off the real axis, `t ↦ |t / (1 + t m)|` is in `L²(ν)`. -/
theorem memLp_norm_ofReal_div_one_add_ofReal_mul [IsFiniteMeasure ν] (hm : m.im ≠ 0) :
    MemLp (fun t : ℝ ↦ ‖(t : ℂ) / (1 + t * m)‖) 2 ν :=
  MemLp.of_bound (integrable_ofReal_div_one_add_ofReal_mul hm).1.norm _
    (ae_of_all _ fun t ↦ by
      simpa using Complex.norm_ofReal_div_one_add_ofReal_mul_le hm t)

/-- The imaginary part of `∫ t / (1 + t m) dν` is `-Im m ∫ |t / (1 + t m)|² dν`. -/
theorem im_integral_ofReal_div_one_add_ofReal_mul [IsFiniteMeasure ν] (hm : m.im ≠ 0) :
    (∫ t, (t : ℂ) / (1 + t * m) ∂ν).im = -m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν := by
  have h := (integral_im (integrable_ofReal_div_one_add_ofReal_mul (ν := ν) hm)).symm
  simp only [RCLike.im_eq_complex_im, Complex.im_ofReal_div_one_add_ofReal_mul] at h
  rw [h, integral_const_mul]

/-- The difference of `∫ t / (1 + t m) dν` at two points off the real axis factors through the
difference of the points:
`∫ t / (1 + t m₁) dν - ∫ t / (1 + t m₂) dν = -(m₁ - m₂) ∫ t / (1 + t m₁) · t / (1 + t m₂) dν`. -/
theorem integral_sub_integral_ofReal_div_one_add_ofReal_mul [IsFiniteMeasure ν]
    (hm₁ : m₁.im ≠ 0) (hm₂ : m₂.im ≠ 0) :
    ∫ t, (t : ℂ) / (1 + t * m₁) ∂ν - ∫ t, (t : ℂ) / (1 + t * m₂) ∂ν =
      -(m₁ - m₂) * ∫ t, (t : ℂ) / (1 + t * m₁) * ((t : ℂ) / (1 + t * m₂)) ∂ν := by
  rw [← integral_sub (integrable_ofReal_div_one_add_ofReal_mul hm₁)
    (integrable_ofReal_div_one_add_ofReal_mul hm₂), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have d₁ := Complex.one_add_ofReal_mul_ne_zero hm₁ t
  have d₂ := Complex.one_add_ofReal_mul_ne_zero hm₂ t
  field_simp
  ring

/-- The Cauchy–Schwarz inequality for the integrands `t / (1 + t mᵢ)`:
`|∫ t / (1 + t m₁) · t / (1 + t m₂) dν|² ≤ ∫ |t / (1 + t m₁)|² dν ∫ |t / (1 + t m₂)|² dν`. -/
theorem norm_integral_ofReal_div_one_add_ofReal_mul_mul_sq_le [IsFiniteMeasure ν]
    (hm₁ : m₁.im ≠ 0) (hm₂ : m₂.im ≠ 0) :
    ‖∫ t, (t : ℂ) / (1 + t * m₁) * ((t : ℂ) / (1 + t * m₂)) ∂ν‖ ^ 2 ≤
      (∫ t, ‖(t : ℂ) / (1 + t * m₁)‖ ^ 2 ∂ν) * ∫ t, ‖(t : ℂ) / (1 + t * m₂)‖ ^ 2 ∂ν := by
  calc _ ≤ (∫ t, ‖(t : ℂ) / (1 + t * m₁)‖ * ‖(t : ℂ) / (1 + t * m₂)‖ ∂ν) ^ 2 := by
        gcongr
        exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [norm_mul])
    _ ≤ _ := sq_integral_mul_le_integral_sq_mul_integral_sq
        (memLp_norm_ofReal_div_one_add_ofReal_mul hm₁)
        (memLp_norm_ofReal_div_one_add_ofReal_mul hm₂)

/-- `m` solves *Silverstein's equation* for the measure `ν`, the ratio `y` and the spectral
parameter `z`: it lies in the upper half-plane and `z = -m⁻¹ + y ∫ t / (1 + t m) dν(t)`.
For population covariance matrices `T_p` with limiting spectral law `ν` and `p / n → y`, the
companion transform `-(1 - y) / z + y m(z)` of the limiting spectral law of
`T_p^{1/2} X Xᴴ T_p^{1/2} / n` solves it (Bai 1999, (3.9)). -/
@[mk_iff]
structure IsSilversteinSolution (ν : Measure ℝ) (y : ℝ≥0) (z m : ℂ) : Prop where
  /-- The solution lies in the upper half-plane. -/
  im_pos : 0 < m.im
  /-- Silverstein's equation. -/
  eq_neg_inv_add_mul_integral : z = -m⁻¹ + y * ∫ t, (t : ℂ) / (1 + t * m) ∂ν

namespace IsSilversteinSolution

variable [IsFiniteMeasure ν]

/-- The imaginary part of Silverstein's equation: `Im z = Im m (|m|⁻² - y ∫ |t / (1 + t m)|² dν)`.
-/
theorem im_eq (h : IsSilversteinSolution ν y z m) :
    z.im = m.im * ((‖m‖ ^ 2)⁻¹ - y * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν) := by
  conv_lhs => rw [h.eq_neg_inv_add_mul_integral]
  rw [add_im, neg_im, inv_im, im_ofReal_mul,
    im_integral_ofReal_div_one_add_ofReal_mul h.im_pos.ne', ← Complex.sq_norm]
  ring

/-- At a solution with `Im z > 0`, `y |m|² ∫ |t / (1 + t m)|² dν < 1`. -/
theorem mul_sq_norm_mul_integral_lt_one (h : IsSilversteinSolution ν y z m) (hz : 0 < z.im) :
    y * ‖m‖ ^ 2 * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν < 1 := by
  have hm : 0 < ‖m‖ ^ 2 := by
    have : m ≠ 0 := fun h' ↦ by simpa [h'] using h.im_pos
    positivity
  have hlt : (y : ℝ) * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν < (‖m‖ ^ 2)⁻¹ := by
    have := h.im_eq ▸ hz
    exact sub_pos.1 (pos_of_mul_pos_right this h.im_pos.le)
  calc _ = ‖m‖ ^ 2 * ((y : ℝ) * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν) := by ring
    _ < ‖m‖ ^ 2 * (‖m‖ ^ 2)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hm.ne'

/-- Every solution of Silverstein's equation satisfies `|m| ≤ (Im z)⁻¹`: by the equation `m⁻¹` is
`y ∫ t / (1 + t m) dν - z`, whose imaginary part is at most `-Im z`. -/
theorem norm_le_inv_im (h : IsSilversteinSolution ν y z m) (hz : 0 < z.im) : ‖m‖ ≤ z.im⁻¹ := by
  have hm0 : m ≠ 0 := fun h' ↦ by simpa [h'] using h.im_pos
  have hinv : m⁻¹ = y * ∫ t, (t : ℂ) / (1 + t * m) ∂ν - z := by
    linear_combination h.eq_neg_inv_add_mul_integral
  have him : z.im ≤ -(m⁻¹).im := by
    rw [hinv, sub_im, im_ofReal_mul, im_integral_ofReal_div_one_add_ofReal_mul h.im_pos.ne']
    have : 0 ≤ (y : ℝ) * (m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν) :=
      mul_nonneg y.coe_nonneg (mul_nonneg h.im_pos.le (integral_nonneg fun _ ↦ by positivity))
    linarith
  have hle : z.im ≤ ‖m‖⁻¹ := by
    rw [← norm_inv]
    exact him.trans ((neg_le_abs _).trans (abs_im_le_norm _))
  exact (le_inv_comm₀ hz (norm_pos_iff.2 hm0)).1 hle

/-- *Uniqueness of the solution of Silverstein's equation*: for a finite measure `ν`, `y ≥ 0` and
`z` in the upper half-plane, the equation `z = -m⁻¹ + y ∫ t / (1 + t m) dν(t)` has at most one
solution `m` in the upper half-plane (Silverstein–Bai 1995, §5). -/
theorem unique (h₁ : IsSilversteinSolution ν y z m₁) (h₂ : IsSilversteinSolution ν y z m₂)
    (hz : 0 < z.im) : m₁ = m₂ := by
  by_contra hne
  have hm₁ : m₁ ≠ 0 := fun h ↦ by simpa [h] using h₁.im_pos
  have hm₂ : m₂ ≠ 0 := fun h ↦ by simpa [h] using h₂.im_pos
  set I := ∫ t, (t : ℂ) / (1 + t * m₁) * ((t : ℂ) / (1 + t * m₂)) ∂ν
  -- Subtracting the two equations gives `1 = y m₁ m₂ ∫ f₁ f₂ dν`.
  have hone : 1 = (y : ℂ) * m₁ * m₂ * I := by
    have h : (m₁ - m₂) * (m₁⁻¹ * m₂⁻¹ - y * I) = 0 := by
      have e := h₁.eq_neg_inv_add_mul_integral.symm.trans h₂.eq_neg_inv_add_mul_integral
      have hinv : -m₁⁻¹ + m₂⁻¹ = (m₁ - m₂) * (m₁⁻¹ * m₂⁻¹) := by field_simp; ring
      linear_combination e - hinv -
        (y : ℂ) * integral_sub_integral_ofReal_div_one_add_ofReal_mul (ν := ν)
          h₁.im_pos.ne' h₂.im_pos.ne'
    have h' := (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne)
    field_simp at h'
    linear_combination h'
  -- Bound the right side by the Cauchy–Schwarz inequality.
  have ha₁ := h₁.mul_sq_norm_mul_integral_lt_one hz
  have ha₂ := h₂.mul_sq_norm_mul_integral_lt_one hz
  have hb₂ : 0 ≤ y * ‖m₂‖ ^ 2 * ∫ t, ‖(t : ℂ) / (1 + t * m₂)‖ ^ 2 ∂ν := by
    have := integral_nonneg (μ := ν) fun t : ℝ ↦ sq_nonneg ‖(t : ℂ) / (1 + t * m₂)‖
    positivity
  have hsq : (1 : ℝ) ≤ (y * ‖m₁‖ ^ 2 * ∫ t, ‖(t : ℂ) / (1 + t * m₁)‖ ^ 2 ∂ν) *
      (y * ‖m₂‖ ^ 2 * ∫ t, ‖(t : ℂ) / (1 + t * m₂)‖ ^ 2 ∂ν) := by
    have hn : ‖(y : ℂ) * m₁ * m₂ * I‖ ^ 2 = (y : ℝ) ^ 2 * ‖m₁‖ ^ 2 * ‖m₂‖ ^ 2 * ‖I‖ ^ 2 := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq]
      ring
    have hCS := norm_integral_ofReal_div_one_add_ofReal_mul_mul_sq_le (ν := ν)
      h₁.im_pos.ne' h₂.im_pos.ne'
    have h0 : 0 ≤ (y : ℝ) ^ 2 * ‖m₁‖ ^ 2 * ‖m₂‖ ^ 2 := by positivity
    calc (1 : ℝ) = ‖(y : ℂ) * m₁ * m₂ * I‖ ^ 2 := by rw [← hone, norm_one, one_pow]
      _ ≤ _ := by rw [hn]; nlinarith [mul_le_mul_of_nonneg_left hCS h0]
  nlinarith [mul_nonneg (sub_nonneg.2 ha₁.le) hb₂]

end IsSilversteinSolution

/-! ### Existence by iteration -/

/-- The map `m ↦ -(z - y ∫ t / (1 + t m) dν)⁻¹`. Its fixed points in the upper half-plane are the
solutions of Silverstein's equation, and it maps the upper half-plane into itself. -/
def silversteinMap (ν : Measure ℝ) (y : ℝ≥0) (z m : ℂ) : ℂ :=
  -(z - y * ∫ t, (t : ℂ) / (1 + t * m) ∂ν)⁻¹

/-- The defining formula of `silversteinMap`. -/
theorem silversteinMap_def (ν : Measure ℝ) (y : ℝ≥0) (z m : ℂ) :
    silversteinMap ν y z m = -(z - y * ∫ t, (t : ℂ) / (1 + t * m) ∂ν)⁻¹ :=
  (rfl)

/-- A point of the upper half-plane solves Silverstein's equation iff it is a fixed point of
`silversteinMap`. -/
theorem isSilversteinSolution_iff_silversteinMap_eq (hm : 0 < m.im) :
    IsSilversteinSolution ν y z m ↔ silversteinMap ν y z m = m := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hm, ?_⟩⟩
  · rw [silversteinMap_def]
    conv_lhs => rw [h.eq_neg_inv_add_mul_integral]
    simp
  · rw [silversteinMap_def, neg_eq_iff_eq_neg] at h
    have hw := inv_eq_iff_eq_inv.1 h
    rw [inv_neg] at hw
    linear_combination hw

section Existence

variable [IsFiniteMeasure ν]

/-- In the upper half-plane, the imaginary part of `z - y ∫ t / (1 + t m) dν` is
`Im z + y Im m ∫ |t / (1 + t m)|² dν`. -/
private lemma im_sub_mul_integral (hm : m.im ≠ 0) :
    (z - y * ∫ t, (t : ℂ) / (1 + t * m) ∂ν).im =
      z.im + y * (m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν) := by
  rw [sub_im, im_ofReal_mul, im_integral_ofReal_div_one_add_ofReal_mul hm]
  ring

/-- For `Im z > 0` and `m` in the upper half-plane, `z - y ∫ t / (1 + t m) dν ≠ 0`. -/
private lemma sub_mul_integral_ne_zero (hz : 0 < z.im) (hm : 0 < m.im) :
    z - y * ∫ t, (t : ℂ) / (1 + t * m) ∂ν ≠ 0 := by
  intro h
  have := im_sub_mul_integral (ν := ν) (y := y) (z := z) hm.ne'
  rw [h, zero_im] at this
  have : 0 ≤ (y : ℝ) * (m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν) :=
    mul_nonneg y.coe_nonneg (mul_nonneg hm.le (integral_nonneg fun _ ↦ by positivity))
  linarith

/-- The imaginary part of `silversteinMap ν y z m` is
`|silversteinMap ν y z m|² (Im z + y Im m ∫ |t / (1 + t m)|² dν)`. -/
theorem im_silversteinMap (hm : m.im ≠ 0) :
    (silversteinMap ν y z m).im = ‖silversteinMap ν y z m‖ ^ 2 *
      (z.im + y * (m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν)) := by
  rw [silversteinMap_def, neg_im, inv_im, norm_neg, norm_inv, inv_pow, Complex.sq_norm,
    im_sub_mul_integral hm]
  ring

/-- For `Im z > 0`, `silversteinMap` sends the upper half-plane into the region
`Im z |m|² ≤ Im m` of the upper half-plane. -/
theorem im_pos_and_im_mul_sq_norm_le_im_silversteinMap (hz : 0 < z.im) (hm : 0 < m.im) :
    0 < (silversteinMap ν y z m).im ∧
      z.im * ‖silversteinMap ν y z m‖ ^ 2 ≤ (silversteinMap ν y z m).im := by
  have hJ : 0 ≤ (y : ℝ) * (m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν) :=
    mul_nonneg y.coe_nonneg (mul_nonneg hm.le (integral_nonneg fun _ ↦ by positivity))
  have hne : silversteinMap ν y z m ≠ 0 := by
    rw [silversteinMap_def, neg_ne_zero]
    exact inv_ne_zero (sub_mul_integral_ne_zero hz hm)
  rw [im_silversteinMap hm.ne']
  have : 0 < ‖silversteinMap ν y z m‖ ^ 2 := by positivity
  constructor <;> nlinarith

/-- `Im m ∫ |t / (1 + t m)|² dν ≤ (Im z)⁻¹ ∫ t² dν` in the region `Im z |m|² ≤ Im m`. -/
private lemma im_mul_integral_le (hν : Integrable (fun t : ℝ ↦ t ^ 2) ν) (hz : 0 < z.im)
    (hm : 0 < m.im) (hP : z.im * ‖m‖ ^ 2 ≤ m.im) :
    m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν ≤ (∫ t, t ^ 2 ∂ν) / z.im := by
  have hpt (t : ℝ) : m.im ^ 2 * ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ≤ ‖m‖ ^ 2 * t ^ 2 := by
    have hd := Complex.im_le_norm_mul_norm_one_add_ofReal_mul m t
    have hpos := norm_pos_iff.2 (Complex.one_add_ofReal_mul_ne_zero hm.ne' t)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs, ← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    have := mul_le_mul hd hd hm.le (by positivity)
    nlinarith [sq_nonneg t]
  have hint := (memLp_norm_ofReal_div_one_add_ofReal_mul (ν := ν) hm.ne').integrable_sq
  have hle : m.im ^ 2 * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν ≤ ‖m‖ ^ 2 * ∫ t, t ^ 2 ∂ν := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_mono (hint.const_mul _) (hν.const_mul _) hpt
  have hM : 0 ≤ ∫ t, t ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  rw [le_div_iff₀ hz]
  have h2 : ‖m‖ ^ 2 * (∫ t, t ^ 2 ∂ν) * z.im ≤ m.im * ∫ t, t ^ 2 ∂ν := by
    nlinarith [mul_le_mul_of_nonneg_right hP hM]
  nlinarith

/-- In the region `Im z |m|² ≤ Im m`, `|t / (1 + t m)| ≤ |t| + t² / Im z`. -/
private lemma norm_ofReal_div_one_add_ofReal_mul_le_abs_add (hz : 0 < z.im) (hm : 0 < m.im)
    (hP : z.im * ‖m‖ ^ 2 ≤ m.im) (t : ℝ) :
    ‖(t : ℂ) / (1 + t * m)‖ ≤ |t| + t ^ 2 / z.im := by
  have hd := Complex.one_add_ofReal_mul_ne_zero hm.ne' t
  have hsplit : (t : ℂ) / (1 + t * m) = t - t * (t * m / (1 + t * m)) := by
    field_simp
    ring
  have hbd : ‖(t : ℂ) * m / (1 + t * m)‖ ≤ |t| / z.im := by
    -- `Im m ≤ |m| |1 + t m|`, so `|t m / (1 + t m)| ≤ |t| |m|² / Im m ≤ |t| / Im z`.
    have hd' := Complex.im_le_norm_mul_norm_one_add_ofReal_mul m t
    have hpos := norm_pos_iff.2 hd
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, div_le_div_iff₀ hpos hz]
    have := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ |t| * ‖m‖)
    nlinarith [abs_nonneg t, norm_nonneg m, mul_le_mul_of_nonneg_left hP (abs_nonneg t)]
  rw [hsplit]
  calc ‖(t : ℂ) - t * (t * m / (1 + t * m))‖ ≤ ‖(t : ℂ)‖ + ‖(t : ℂ)‖ * (|t| / z.im) := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]
        gcongr
    _ = |t| + t ^ 2 / z.im := by
        rw [Complex.norm_real, Real.norm_eq_abs, mul_div_assoc', ← sq, sq_abs]

/-- The contraction estimate for `silversteinMap`: writing `Φ = silversteinMap ν y z` and
`Jᵢ = ∫ |t / (1 + t mᵢ)|² dν`,
`|Φ m₁ - Φ m₂|² Im m₁ Im m₂ ≤ |m₁ - m₂|² (y Im m₁ J₁ |Φ m₁|²) (y Im m₂ J₂ |Φ m₂|²)`. -/
private lemma sq_norm_silversteinMap_sub_mul_le (hz : 0 < z.im) (hm₁ : 0 < m₁.im)
    (hm₂ : 0 < m₂.im) :
    ‖silversteinMap ν y z m₁ - silversteinMap ν y z m₂‖ ^ 2 * (m₁.im * m₂.im) ≤
      ‖m₁ - m₂‖ ^ 2 *
        ((y * (m₁.im * ∫ t, ‖(t : ℂ) / (1 + t * m₁)‖ ^ 2 ∂ν) * ‖silversteinMap ν y z m₁‖ ^ 2) *
          (y * (m₂.im * ∫ t, ‖(t : ℂ) / (1 + t * m₂)‖ ^ 2 ∂ν) *
            ‖silversteinMap ν y z m₂‖ ^ 2)) := by
  set Φ₁ := silversteinMap ν y z m₁ with hΦ₁
  set Φ₂ := silversteinMap ν y z m₂ with hΦ₂
  set I := ∫ t, (t : ℂ) / (1 + t * m₁) * ((t : ℂ) / (1 + t * m₂)) ∂ν
  have e₁ : Φ₁ * (z - y * ∫ t, (t : ℂ) / (1 + t * m₁) ∂ν) = -1 := by
    rw [hΦ₁, silversteinMap_def, neg_mul, inv_mul_cancel₀ (sub_mul_integral_ne_zero hz hm₁)]
  have e₂ : Φ₂ * (z - y * ∫ t, (t : ℂ) / (1 + t * m₂) ∂ν) = -1 := by
    rw [hΦ₂, silversteinMap_def, neg_mul, inv_mul_cancel₀ (sub_mul_integral_ne_zero hz hm₂)]
  have hdiff := integral_sub_integral_ofReal_div_one_add_ofReal_mul (ν := ν) hm₁.ne' hm₂.ne'
  have heq : Φ₁ - Φ₂ = Φ₁ * Φ₂ * (y * ((m₁ - m₂) * I)) := by
    linear_combination (-(Φ₁ * Φ₂ * y)) * hdiff - Φ₂ * e₁ + Φ₁ * e₂
  have hn : ‖Φ₁ - Φ₂‖ ^ 2 = ‖Φ₁‖ ^ 2 * ‖Φ₂‖ ^ 2 * (y : ℝ) ^ 2 * ‖m₁ - m₂‖ ^ 2 * ‖I‖ ^ 2 := by
    rw [heq]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq]
    ring
  have hCS := norm_integral_ofReal_div_one_add_ofReal_mul_mul_sq_le (ν := ν)
    hm₁.ne' hm₂.ne'
  have h0 : 0 ≤ ‖Φ₁‖ ^ 2 * ‖Φ₂‖ ^ 2 * (y : ℝ) ^ 2 * ‖m₁ - m₂‖ ^ 2 * (m₁.im * m₂.im) := by
    have := mul_pos hm₁ hm₂
    positivity
  rw [hn]
  linarith [mul_le_mul_of_nonneg_left hCS h0]

/-- The iterates of `silversteinMap` from a point of the region `Im z |m|² ≤ Im m` of the upper
half-plane stay in that region. -/
private lemma iterate_silversteinMap_mem (hz : 0 < z.im) {m₀ : ℂ} (hm₀ : 0 < m₀.im)
    (hP₀ : z.im * ‖m₀‖ ^ 2 ≤ m₀.im) (n : ℕ) :
    0 < ((silversteinMap ν y z)^[n] m₀).im ∧
      z.im * ‖(silversteinMap ν y z)^[n] m₀‖ ^ 2 ≤ ((silversteinMap ν y z)^[n] m₀).im := by
  induction n with
  | zero => exact ⟨hm₀, hP₀⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact im_pos_and_im_mul_sq_norm_le_im_silversteinMap hz ih.1

/-- In the region `Im z |m|² ≤ Im m`, `Im m ≤ |m| ≤ (Im z)⁻¹`. -/
private lemma im_le_inv_im (hz : 0 < z.im) (hm : 0 < m.im) (hP : z.im * ‖m‖ ^ 2 ≤ m.im) :
    m.im ≤ z.im⁻¹ := by
  have h2 : m.im ≤ ‖m‖ := (le_abs_self _).trans (abs_im_le_norm _)
  have hpos : 0 < ‖m‖ := norm_pos_iff.2 fun h ↦ by simp [h] at hm
  have : z.im * ‖m‖ ≤ 1 := le_of_mul_le_mul_right (by nlinarith : z.im * ‖m‖ * ‖m‖ ≤ 1 * ‖m‖) hpos
  calc m.im ≤ z.im * ‖m‖ / z.im := by field_simp; exact h2
    _ ≤ 1 / z.im := by gcongr
    _ = z.im⁻¹ := one_div _

/-- In the region `Im z |m|² ≤ Im m`, the factor of `|Φ m|²` in the contraction estimate is at
most `c Im Φ(m)`, where `c = D / (Im z + D) < 1` and `D = y (Im z)⁻¹ ∫ t² dν`. -/
private lemma mul_sq_norm_silversteinMap_le (hν : Integrable (fun t : ℝ ↦ t ^ 2) ν)
    (hz : 0 < z.im) (hm : 0 < m.im) (hP : z.im * ‖m‖ ^ 2 ≤ m.im) :
    y * (m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν) * ‖silversteinMap ν y z m‖ ^ 2 ≤
      y * ((∫ t, t ^ 2 ∂ν) / z.im) / (z.im + y * ((∫ t, t ^ 2 ∂ν) / z.im)) *
        (silversteinMap ν y z m).im := by
  have ha := mul_le_mul_of_nonneg_left (im_mul_integral_le hν hz hm hP) y.coe_nonneg
  have ha0 : 0 ≤ (y : ℝ) * (m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν) :=
    mul_nonneg y.coe_nonneg (mul_nonneg hm.le (integral_nonneg fun _ ↦ by positivity))
  have hD : 0 ≤ (y : ℝ) * ((∫ t, t ^ 2 ∂ν) / z.im) :=
    mul_nonneg y.coe_nonneg (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) hz.le)
  rw [im_silversteinMap hm.ne']
  set a := (y : ℝ) * (m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν)
  set D := (y : ℝ) * ((∫ t, t ^ 2 ∂ν) / z.im)
  have hca : a ≤ D / (z.im + D) * (z.im + a) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have := mul_le_mul_of_nonneg_left hca (sq_nonneg ‖silversteinMap ν y z m‖)
  nlinarith

/-- Geometric decay of the steps of the iteration: from a point of the region
`Im z |m|² ≤ Im m`, `|mₙ - mₙ₊₁| ≤ K cⁿ` for some `K` and some `c < 1`. By
`sq_norm_silversteinMap_sub_mul_le` and `mul_sq_norm_silversteinMap_le`, the quantity
`|mₙ - mₙ₊₁|² / (Im mₙ Im mₙ₊₁)` decreases geometrically with ratio `c²`. -/
private lemma exists_dist_iterate_silversteinMap_le (hν : Integrable (fun t : ℝ ↦ t ^ 2) ν)
    (hz : 0 < z.im) {m₀ : ℂ} (hm₀ : 0 < m₀.im) (hP₀ : z.im * ‖m₀‖ ^ 2 ≤ m₀.im) :
    ∃ K c : ℝ, c < 1 ∧ ∀ n, dist ((silversteinMap ν y z)^[n] m₀)
      ((silversteinMap ν y z)^[n + 1] m₀) ≤ K * c ^ n := by
  set u : ℕ → ℂ := fun n ↦ (silversteinMap ν y z)^[n] m₀
  have hu (n : ℕ) : u (n + 1) = silversteinMap ν y z (u n) := Function.iterate_succ_apply' _ _ _
  have hP := iterate_silversteinMap_mem (ν := ν) (y := y) hz hm₀ hP₀
  set c := y * ((∫ t, t ^ 2 ∂ν) / z.im) / (z.im + y * ((∫ t, t ^ 2 ∂ν) / z.im))
  have hc0 : 0 ≤ c := by positivity
  have hfac (n : ℕ) := hu n ▸ mul_sq_norm_silversteinMap_le hν hz (hP n).1 (hP n).2
  set δ := ‖u 0 - u 1‖ ^ 2 / ((u 0).im * (u 1).im)
  have hdec (n : ℕ) : ‖u n - u (n + 1)‖ ^ 2 ≤ c ^ (2 * n) * δ * ((u n).im * (u (n + 1)).im) := by
    induction n with
    | zero => rw [mul_zero, pow_zero, one_mul, div_mul_cancel₀ _ (mul_pos (hP 0).1 (hP 1).1).ne']
    | succ n ih =>
      have hkey := sq_norm_silversteinMap_sub_mul_le (ν := ν) (y := y) hz (hP n).1 (hP (n + 1)).1
      rw [← hu, ← hu] at hkey
      have hf := mul_le_mul (hfac n) (hfac (n + 1)) (mul_nonneg (mul_nonneg y.coe_nonneg
        (mul_nonneg (hP (n + 1)).1.le (integral_nonneg fun _ ↦ by positivity))) (sq_nonneg _))
        (mul_nonneg hc0 (hP (n + 1)).1.le)
      have hk : ‖u (n + 1) - u (n + 1 + 1)‖ ^ 2 * ((u n).im * (u (n + 1)).im) ≤
          c ^ (2 * (n + 1)) * δ * ((u (n + 1)).im * (u (n + 1 + 1)).im) *
            ((u n).im * (u (n + 1)).im) := by
        calc _ ≤ ‖u n - u (n + 1)‖ ^ 2 * (c * (u (n + 1)).im * (c * (u (n + 1 + 1)).im)) :=
              hkey.trans (mul_le_mul_of_nonneg_left hf (sq_nonneg _))
          _ ≤ c ^ (2 * n) * δ * ((u n).im * (u (n + 1)).im) *
                (c * (u (n + 1)).im * (c * (u (n + 1 + 1)).im)) := by
              gcongr
              exact mul_nonneg (mul_nonneg hc0 (hP (n + 1)).1.le)
                (mul_nonneg hc0 (hP (n + 1 + 1)).1.le)
          _ = _ := by ring
      exact le_of_mul_le_mul_right hk (mul_pos (hP n).1 (hP (n + 1)).1)
  have hδ : 0 ≤ δ := div_nonneg (sq_nonneg _) (mul_pos (hP 0).1 (hP 1).1).le
  refine ⟨√δ * z.im⁻¹, c, (div_lt_one (by positivity)).2 (by linarith), fun n ↦ ?_⟩
  rw [dist_eq_norm]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  calc ‖u n - u (n + 1)‖ ^ 2 ≤ c ^ (2 * n) * δ * ((u n).im * (u (n + 1)).im) := hdec n
    _ ≤ c ^ (2 * n) * δ * (z.im⁻¹ * z.im⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (im_le_inv_im hz (hP n).1 (hP n).2)
          (im_le_inv_im hz (hP (n + 1)).1 (hP (n + 1)).2) (hP (n + 1)).1.le
          (inv_nonneg.2 hz.le)) (mul_nonneg (pow_nonneg hc0 _) hδ)
    _ = (√δ * z.im⁻¹ * c ^ n) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hδ, ← pow_mul]
        ring

/-- A lower bound for the imaginary part of `silversteinMap` on the region `Im z |m|² ≤ Im m`:
there `|z - y ∫ t / (1 + t m) dν| ≤ A := |z| + y ∫ (|t| + t² / Im z) dν`, so
`Im Φ(m) ≥ Im z |Φ(m)|² ≥ Im z / A²`. -/
private lemma div_sq_le_im_silversteinMap (hν : Integrable (fun t : ℝ ↦ t ^ 2) ν)
    (hz : 0 < z.im) (hm : 0 < m.im) (hP : z.im * ‖m‖ ^ 2 ≤ m.im) :
    z.im / (‖z‖ + y * ∫ t, (|t| + t ^ 2 / z.im) ∂ν) ^ 2 ≤ (silversteinMap ν y z m).im := by
  set A := ‖z‖ + y * ∫ t, (|t| + t ^ 2 / z.im) ∂ν
  have hint : Integrable (fun t : ℝ ↦ |t| + t ^ 2 / z.im) ν :=
    (((memLp_two_iff_integrable_sq (by fun_prop)).2 hν).integrable one_le_two).abs.add
      (hν.div_const _)
  have hw : ‖z - y * ∫ t, (t : ℂ) / (1 + t * m) ∂ν‖ ≤ A := by
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq]
    gcongr
    exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) hint (ae_of_all _
        (norm_ofReal_div_one_add_ofReal_mul_le_abs_add hz hm hP)))
  have hn : A⁻¹ ≤ ‖silversteinMap ν y z m‖ := by
    rw [silversteinMap_def, norm_neg, norm_inv]
    exact inv_anti₀ (norm_pos_iff.2 (sub_mul_integral_ne_zero hz hm)) hw
  calc z.im / A ^ 2 = z.im * A⁻¹ ^ 2 := by rw [inv_pow, div_eq_mul_inv]
    _ ≤ z.im * ‖silversteinMap ν y z m‖ ^ 2 := by gcongr
    _ ≤ _ := (im_pos_and_im_mul_sq_norm_le_im_silversteinMap hz hm).2

/-- The iterates of `silversteinMap` from a point of the region `Im z |m|² ≤ Im m` of the upper
half-plane converge to a solution of Silverstein's equation: they form a Cauchy sequence by
`exists_dist_iterate_silversteinMap_le`, their imaginary parts stay above a positive constant by
`div_sq_le_im_silversteinMap`, and dominated convergence passes the iteration to the limit. -/
private lemma exists_tendsto_iterate_silversteinMap (hν : Integrable (fun t : ℝ ↦ t ^ 2) ν)
    (hz : 0 < z.im) {m₀ : ℂ} (hm₀ : 0 < m₀.im) (hP₀ : z.im * ‖m₀‖ ^ 2 ≤ m₀.im) :
    ∃ m, IsSilversteinSolution ν y z m ∧
      Tendsto (fun n ↦ (silversteinMap ν y z)^[n] m₀) atTop (𝓝 m) := by
  set u : ℕ → ℂ := fun n ↦ (silversteinMap ν y z)^[n] m₀
  have hu (n : ℕ) : u (n + 1) = silversteinMap ν y z (u n) := Function.iterate_succ_apply' _ _ _
  have hP := iterate_silversteinMap_mem (ν := ν) (y := y) hz hm₀ hP₀
  obtain ⟨K, c, hc1, hdist⟩ := exists_dist_iterate_silversteinMap_le (y := y) hν hz hm₀ hP₀
  obtain ⟨m, hm⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric c K hc1 hdist)
  set A := ‖z‖ + y * ∫ t, (|t| + t ^ 2 / z.im) ∂ν
  have hlow (n : ℕ) : z.im / A ^ 2 ≤ (u (n + 1)).im :=
    hu n ▸ div_sq_le_im_silversteinMap hν hz (hP n).1 (hP n).2
  have hA : 0 < A := add_pos_of_pos_of_nonneg (norm_pos_iff.2 fun h ↦ by simp [h] at hz)
    (mul_nonneg y.coe_nonneg (integral_nonneg fun t ↦ by positivity))
  have hb : 0 < z.im / A ^ 2 := by positivity
  have hmim : 0 < m.im := hb.trans_le <| ge_of_tendsto'
    ((continuous_im.tendsto m).comp ((tendsto_add_atTop_iff_nat 1).2 hm)) hlow
  refine ⟨m, (isSilversteinSolution_iff_silversteinMap_eq hmim).2 ?_, hm⟩
  -- Pass to the limit in `u (n + 1) = silversteinMap ν y z (u n)` by dominated convergence.
  have hg : Tendsto (fun n ↦ ∫ t, (t : ℂ) / (1 + t * u n) ∂ν) atTop
      (𝓝 (∫ t, (t : ℂ) / (1 + t * m) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (z.im / A ^ 2)⁻¹)
      (Eventually.of_forall fun n ↦ (integrable_ofReal_div_one_add_ofReal_mul
        (hP n).1.ne').aestronglyMeasurable) ?_ (integrable_const _)
      (ae_of_all _ fun t ↦ ?_)
    · refine eventually_atTop.2 ⟨1, fun n hn ↦ ae_of_all _ fun t ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      refine (Complex.norm_ofReal_div_one_add_ofReal_mul_le (hP (k + 1)).1.ne' t).trans ?_
      rw [abs_of_pos (hP (k + 1)).1]
      exact inv_anti₀ hb (hlow k)
    · exact tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.mul hm))
        (Complex.one_add_ofReal_mul_ne_zero hmim.ne' t)
  have hΦ : Tendsto (fun n ↦ u (n + 1)) atTop (𝓝 (silversteinMap ν y z m)) := by
    simp_rw [hu, silversteinMap_def]
    exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hg)).inv₀
      (sub_mul_integral_ne_zero hz hmim)).neg
  exact tendsto_nhds_unique hΦ ((tendsto_add_atTop_iff_nat 1).2 hm)

/-- *Existence of the solution of Silverstein's equation*: for a finite measure `ν` with finite
second moment, `y ≥ 0` and `z` in the upper half-plane, the equation
`z = -m⁻¹ + y ∫ t / (1 + t m) dν(t)` has a solution `m` in the upper half-plane. -/
theorem exists_isSilversteinSolution (hν : Integrable (fun t : ℝ ↦ t ^ 2) ν) (hz : 0 < z.im) :
    ∃ m, IsSilversteinSolution ν y z m := by
  have hi : (I * (z.im⁻¹ : ℝ)).im = z.im⁻¹ := by simp
  have hn : ‖I * (z.im⁻¹ : ℝ)‖ = z.im⁻¹ := by simp [abs_of_pos hz]
  obtain ⟨m, hm, -⟩ := exists_tendsto_iterate_silversteinMap (ν := ν) (y := y) hν hz
    (hi ▸ inv_pos.2 hz) (by rw [hi, hn, sq, ← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul])
  exact ⟨m, hm⟩

/-- *Existence and uniqueness for Silverstein's equation*: for a finite measure `ν` with finite
second moment, `y ≥ 0` and `z` in the upper half-plane, the equation
`z = -m⁻¹ + y ∫ t / (1 + t m) dν(t)` has exactly one solution in the upper half-plane. -/
theorem existsUnique_isSilversteinSolution (hν : Integrable (fun t : ℝ ↦ t ^ 2) ν)
    (hz : 0 < z.im) : ∃! m, IsSilversteinSolution ν y z m :=
  let ⟨m, hm⟩ := exists_isSilversteinSolution hν hz
  ⟨m, hm, fun _ h ↦ h.unique hm hz⟩

/-- From any point of the upper half-plane, the iterates of `silversteinMap` converge to the
solution of Silverstein's equation, when `ν` is a finite measure with finite second moment. -/
theorem IsSilversteinSolution.tendsto_iterate_silversteinMap (h : IsSilversteinSolution ν y z m)
    (hν : Integrable (fun t : ℝ ↦ t ^ 2) ν) (hz : 0 < z.im) {m₀ : ℂ} (hm₀ : 0 < m₀.im) :
    Tendsto (fun n ↦ (silversteinMap ν y z)^[n] m₀) atTop (𝓝 m) := by
  obtain ⟨hpos, hP⟩ := im_pos_and_im_mul_sq_norm_le_im_silversteinMap (ν := ν) (y := y) hz hm₀
  obtain ⟨m', hm', hlim⟩ := exists_tendsto_iterate_silversteinMap hν hz hpos hP
  rw [hm'.unique h hz] at hlim
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  simpa only [Function.iterate_succ_apply] using hlim

end Existence

/-- For `ν = δ₁`, Silverstein's equation is the companion quadratic equation
`z m² + (z + 1 - y) m + 1 = 0` of the Marchenko–Pastur law `MP_y`. -/
theorem isSilversteinSolution_dirac_one_iff :
    IsSilversteinSolution (Measure.dirac 1) y z m ↔
      0 < m.im ∧ z * (m * m) + (z + 1 - y) * m + 1 = 0 := by
  have hint : ∫ t : ℝ, (t : ℂ) / (1 + t * m) ∂(Measure.dirac 1) = (1 + m)⁻¹ := by
    simp [integral_dirac]
  refine ⟨fun h ↦ ⟨h.im_pos, ?_⟩, fun ⟨hm, hq⟩ ↦ ⟨hm, ?_⟩⟩
  · have hm0 : m ≠ 0 := fun h' ↦ by simpa [h'] using h.im_pos
    have hm1 : 1 + m ≠ 0 := by
      simpa using Complex.one_add_ofReal_mul_ne_zero h.im_pos.ne' 1
    have e := h.eq_neg_inv_add_mul_integral
    rw [hint] at e
    field_simp at e
    linear_combination e
  · have hm0 : m ≠ 0 := fun h' ↦ by simp [h'] at hm
    have hm1 : 1 + m ≠ 0 := by
      simpa using Complex.one_add_ofReal_mul_ne_zero hm.ne' 1
    rw [hint]
    field_simp
    linear_combination hq

/-- In the upper half-plane, the companion transform of the Marchenko–Pastur law `MP_y` solves
Silverstein's equation for `ν = δ₁`. -/
theorem isSilversteinSolution_marchenkoPasturCompanion (hz : 0 < z.im) :
    IsSilversteinSolution (Measure.dirac 1) y z (marchenkoPasturCompanion y z) :=
  isSilversteinSolution_dirac_one_iff.2
    ⟨im_marchenkoPasturCompanion_pos hz,
      marchenkoPasturCompanion_quadratic_eq_zero_of_notMem_image_support
        (Complex.notMem_image_ofReal_of_im_ne_zero hz.ne') fun h ↦ by simp [h] at hz⟩

/-- For `ν = δ₁` and `z` in the upper half-plane, the unique solution of Silverstein's equation is
the companion transform `y m_{MP_y}(z) - (1 - y) z⁻¹` of the Marchenko–Pastur law. -/
theorem isSilversteinSolution_dirac_one_iff_eq_marchenkoPasturCompanion (hz : 0 < z.im) :
    IsSilversteinSolution (Measure.dirac 1) y z m ↔ m = marchenkoPasturCompanion y z :=
  ⟨fun h ↦ h.unique (isSilversteinSolution_marchenkoPasturCompanion hz) hz,
    fun h ↦ h ▸ isSilversteinSolution_marchenkoPasturCompanion hz⟩

end TauCeti.Probability
