/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.MarchenkoPastur.Companion
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.OneAddOfRealMul.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.UpperHalfPlane.IterateContraction
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Basic.Complex.OfRealSub
import TauCeti.MeasureTheory.Integral.OneAddOfRealMul.Basic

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
`Im z = Im m (|m|⁻² - y ∫ |f|² dν)`, so `y |m|² ∫ |f|² dν < 1` at every solution when
`Im z > 0`. For such `z`, two solutions `m₁ ≠ m₂` would satisfy `1 = y m₁ m₂ ∫ f₁ f₂ dν`. By the
Cauchy–Schwarz inequality the right side has modulus at most
`(y |m₁|² ∫ |f₁|² dν)^(1/2) (y |m₂|² ∫ |f₂|² dν)^(1/2) < 1`. The kernel estimates behind these
steps are in `TauCeti.MeasureTheory.Integral.OneAddOfRealMul.Basic`.

For existence, let `Φ(m) = -(z - y ∫ f dν)⁻¹`. Then `Im Φ(m) = |Φ(m)|² (Im z + y Im m ∫ |f|² dν)`,
so `Φ` maps the upper half-plane into the region `Im z |m|² ≤ Im m`. The same Cauchy–Schwarz
argument gives `|Φ m₁ - Φ m₂|² / (Im Φ m₁ Im Φ m₂) ≤ c² |m₁ - m₂|² / (Im m₁ Im m₂)`. In that
region the ratio `c = D / (Im z + D)`, with `D = y (Im z)⁻¹ ∫ t² dν`, is uniform. So the iterates
converge (`Complex.exists_tendsto_iterate_of_sq_norm_sub_mul_im_le`), and their limit is a fixed
point.

The solution depends analytically on `z`. The derivative of `m ↦ z + m⁻¹ - y ∫ t / (1 + t m) dν`
is `-m⁻² + y ∫ (t / (1 + t m))² dν`, which does not vanish at a solution because
`y |m|² ∫ |f|² dν < 1`, so the analytic implicit function theorem applies; by uniqueness its local
solutions are the solution.

## Main definitions

* `TauCeti.Probability.IsSilversteinSolution ν y z m`: `m` lies in the upper half-plane and
  solves Silverstein's equation.
* `TauCeti.Probability.silversteinMap ν y z`: the fixed-point map
  `m ↦ -(z - y ∫ t / (1 + t m) dν)⁻¹`.

## Main results

* `TauCeti.Probability.IsSilversteinSolution.im_eq`: the imaginary part of the equation.
* `TauCeti.Probability.IsSilversteinSolution.mul_sq_norm_mul_integral_lt_one`: the strict
  bound `y |m|² ∫ |f|² dν < 1`.
* `TauCeti.Probability.IsSilversteinSolution.norm_le_inv_im`: for `Im z > 0`, every solution has
  `|m| ≤ (Im z)⁻¹`.
* `TauCeti.Probability.IsSilversteinSolution.unique`: there is at most one solution.
* `TauCeti.Probability.existsUnique_isSilversteinSolution`: if `∫ t² dν < ∞`, there is exactly
  one solution.
* `TauCeti.Probability.isSilversteinSolution_iff_mul_integral_inv_one_add`: for `Im m ≥ 0` the
  equation is equivalent to `y ∫ (1 + t m)⁻¹ dν(t) = y - 1 - z m`.
* `TauCeti.Probability.IsSilversteinSolution.im_mul_nonneg`: if `ν` lives on `[0, ∞)`, every
  solution satisfies `0 ≤ Im (z m)`.
* `TauCeti.Probability.IsSilversteinSolution.exists_analyticAt`,
  `TauCeti.Probability.exists_analyticOnNhd_isSilversteinSolution`: the solution depends
  analytically on `z`, so if `∫ t² dν < ∞` it is an analytic function on the upper half-plane.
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

/-- For `Im m ≥ 0`, `y Im m ∫ |t / (1 + t m)|² dν ≥ 0`. -/
private lemma mul_im_mul_integral_nonneg (hm : 0 ≤ m.im) :
    0 ≤ (y : ℝ) * (m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν) :=
  mul_nonneg y.coe_nonneg (im_mul_integral_sq_norm_ofReal_div_one_add_ofReal_mul_nonneg hm)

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

/-- A solution of Silverstein's equation is nonzero. -/
theorem ne_zero (h : IsSilversteinSolution ν y z m) : m ≠ 0 :=
  fun h' ↦ by simpa [h'] using h.im_pos

/-- For `Im z > 0`, every solution of Silverstein's equation satisfies `|m| ≤ (Im z)⁻¹`. -/
theorem norm_le_inv_im (h : IsSilversteinSolution ν y z m) (hz : 0 < z.im) : ‖m‖ ≤ z.im⁻¹ := by
  -- By the equation, `-m⁻¹ = z - y ∫ t / (1 + t m) dν` has imaginary part at least `Im z`.
  have hw : z - y * ∫ t, (t : ℂ) / (1 + t * m) ∂ν = -m⁻¹ := by
    linear_combination h.eq_neg_inv_add_mul_integral
  have him := im_le_im_sub_mul_integral_ofReal_div_one_add_ofReal_mul (ν := ν) (z := z)
    y.coe_nonneg h.im_pos.le
  rw [hw, neg_im] at him
  have hle : z.im ≤ ‖m‖⁻¹ := by
    rw [← norm_inv]
    exact him.trans ((neg_le_abs _).trans (abs_im_le_norm _))
  exact (le_inv_comm₀ hz (norm_pos_iff.2 h.ne_zero)).1 hle

variable [IsFiniteMeasure ν]

/-- The imaginary part of Silverstein's equation: `Im z = Im m (|m|⁻² - y ∫ |t / (1 + t m)|² dν)`.
-/
theorem im_eq (h : IsSilversteinSolution ν y z m) :
    z.im = m.im * ((‖m‖ ^ 2)⁻¹ - y * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν) := by
  have hw : z - y * ∫ t, (t : ℂ) / (1 + t * m) ∂ν = -m⁻¹ := by
    linear_combination h.eq_neg_inv_add_mul_integral
  have him := im_sub_mul_integral_ofReal_div_one_add_ofReal_mul (ν := ν) z y m
  rw [hw, neg_im, inv_im, ← Complex.sq_norm] at him
  linear_combination -him

/-- At a solution with `Im z > 0`, `y |m|² ∫ |t / (1 + t m)|² dν < 1`. -/
theorem mul_sq_norm_mul_integral_lt_one (h : IsSilversteinSolution ν y z m) (hz : 0 < z.im) :
    y * ‖m‖ ^ 2 * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν < 1 := by
  have hm : 0 < ‖m‖ ^ 2 := pow_pos (norm_pos_iff.2 h.ne_zero) 2
  have hlt : (y : ℝ) * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν < (‖m‖ ^ 2)⁻¹ := by
    have := h.im_eq ▸ hz
    exact sub_pos.1 (pos_of_mul_pos_right this h.im_pos.le)
  calc _ = ‖m‖ ^ 2 * ((y : ℝ) * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν) := by ring
    _ < ‖m‖ ^ 2 * (‖m‖ ^ 2)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hm.ne'

/-- *Uniqueness of the solution of Silverstein's equation*: for a finite measure `ν`, `y ≥ 0` and
`z` in the upper half-plane, the equation `z = -m⁻¹ + y ∫ t / (1 + t m) dν(t)` has at most one
solution `m` in the upper half-plane (Silverstein–Bai 1995, §5). -/
theorem unique (h₁ : IsSilversteinSolution ν y z m₁) (h₂ : IsSilversteinSolution ν y z m₂)
    (hz : 0 < z.im) : m₁ = m₂ := by
  by_contra hne
  have hm₁ := h₁.ne_zero
  have hm₂ := h₂.ne_zero
  set I := ∫ t, (t : ℂ) / (1 + t * m₁) * ((t : ℂ) / (1 + t * m₂)) ∂ν
  -- Subtracting the two equations gives `1 = y m₁ m₂ ∫ f₁ f₂ dν`.
  have hone : 1 = (y : ℂ) * m₁ * m₂ * I := by
    have h : (m₁ - m₂) * (m₁⁻¹ * m₂⁻¹ - y * I) = 0 := by
      have e := h₁.eq_neg_inv_add_mul_integral.symm.trans h₂.eq_neg_inv_add_mul_integral
      linear_combination e - inv_sub_inv' hm₂ hm₁ -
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

/-- **The solution of Silverstein's equation depends analytically on `z`.** For a finite measure
`ν`, a solution `m` at `z` in the upper half-plane is the value at `z` of a function `g`, analytic
at `z`, such that `g w` solves Silverstein's equation at `w` for every `w` near `z`. -/
theorem exists_analyticAt (h : IsSilversteinSolution ν y z m) (hz : 0 < z.im) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z = m ∧ ∀ᶠ w in 𝓝 z, IsSilversteinSolution ν y w (g w) := by
  obtain ⟨G, hGdef⟩ : ∃ G : ℂ → ℂ, G = fun m ↦ ∫ t, (t : ℂ) / (1 + t * m) ∂ν := ⟨_, rfl⟩
  have hGm (w : ℂ) : G w = ∫ t, (t : ℂ) / (1 + t * w) ∂ν := by rw [hGdef]
  have hG : AnalyticAt ℂ G m :=
    hGdef ▸ analyticOnNhd_integral_ofReal_div_one_add_ofReal_mul (ν := ν) m h.im_pos.ne'
  -- Silverstein's equation is `Φ (z, m) = 0` for `Φ (w, m) = w + m⁻¹ - y ∫ t / (1 + t m) dν`.
  set Φ : ℂ × ℂ → ℂ := fun p ↦ p.1 + p.2⁻¹ - (y : ℂ) * G p.2
  have hΦ : AnalyticAt ℂ Φ (z, m) :=
    (analyticAt_fst.add ((analyticAt_inv h.ne_zero).comp analyticAt_snd)).sub
      (analyticAt_const.mul (hG.comp analyticAt_snd))
  have hΦ0 : Φ (z, m) = 0 := by
    simp only [Φ, hGm]
    linear_combination h.eq_neg_inv_add_mul_integral
  -- Its derivative in `m` is `-m⁻² + y ∫ (t / (1 + t m))² dν`, which does not vanish since
  -- `y |m|² ∫ |t / (1 + t m)|² dν < 1`.
  have hd : HasDerivAt (fun w ↦ Φ (z, w))
      (-(m ^ 2)⁻¹ - y * -∫ t, ((t : ℂ) / (1 + t * m)) ^ 2 ∂ν) m :=
    ((hasDerivAt_inv h.ne_zero).const_add z).sub ((hGdef ▸
      hasDerivAt_integral_ofReal_div_one_add_ofReal_mul (ν := ν) h.im_pos.ne').const_mul _)
  have hd0 : deriv (fun w ↦ Φ (z, w)) m ≠ 0 := by
    rw [hd.deriv]
    intro h0
    have h1 : (y : ℂ) * m ^ 2 * ∫ t, ((t : ℂ) / (1 + t * m)) ^ 2 ∂ν = 1 := by
      linear_combination m ^ 2 * h0 + mul_inv_cancel₀ (pow_ne_zero 2 h.ne_zero)
    have hle : ‖(y : ℂ) * m ^ 2 * ∫ t, ((t : ℂ) / (1 + t * m)) ^ 2 ∂ν‖ ≤
        y * ‖m‖ ^ 2 * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg y.coe_nonneg]
      gcongr
      exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [norm_pow])
    have := h.mul_sq_norm_mul_integral_lt_one hz
    rw [h1, norm_one] at hle
    linarith
  obtain ⟨g, hg, hgz, hgΦ, -⟩ := hΦ.exists_analyticAt_eventually_eq_zero_iff hΦ0 hd0
  refine ⟨g, hg, hgz, ?_⟩
  have him : ∀ᶠ w in 𝓝 z, 0 < (g w).im :=
    continuousAt_const.eventually_lt (Complex.continuous_im.continuousAt.comp hg.continuousAt)
      (by simpa [Function.comp_apply, hgz] using h.im_pos)
  filter_upwards [hgΦ, him] with w hw hwi
  refine ⟨hwi, ?_⟩
  simp only [Φ, hGm] at hw
  linear_combination hw

end IsSilversteinSolution

/-! ### An equivalent form of the equation -/

/-- For `Im m > 0`, `(1 + t m)⁻¹` integrates to `1 - m ∫ t / (1 + t m) dν` against a probability
measure `ν`. -/
private lemma integral_inv_one_add_eq [IsProbabilityMeasure ν] (hm : 0 < m.im) :
    ∫ t, (1 + (t : ℂ) * m)⁻¹ ∂ν = 1 - m * ∫ t, (t : ℂ) / (1 + t * m) ∂ν := by
  have h (t : ℝ) : (1 + (t : ℂ) * m)⁻¹ = 1 - m * ((t : ℂ) / (1 + t * m)) := by
    have := slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane hm.ne' t)
    field_simp
    ring
  simp_rw [h]
  rw [integral_sub (integrable_const _)
    ((integrable_ofReal_div_one_add_ofReal_mul hm.ne').const_mul _), integral_const_mul]
  simp

/-- For `Im z > 0` and `0 ≤ Im m`, Silverstein's equation is equivalent to
`y ∫ (1 + t m)⁻¹ dν(t) = y - 1 - z m`. In particular, for `Im z > 0` the latter equation has no real
solutions `m`. -/
theorem isSilversteinSolution_iff_mul_integral_inv_one_add [IsProbabilityMeasure ν]
    (hz : 0 < z.im) (hm : 0 ≤ m.im) :
    IsSilversteinSolution ν y z m ↔ (y : ℂ) * ∫ t, (1 + (t : ℂ) * m)⁻¹ ∂ν = y - 1 - z * m := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [integral_inv_one_add_eq h.im_pos]
    linear_combination m * h.eq_neg_inv_add_mul_integral - mul_inv_cancel₀ h.ne_zero
  · have hm' : 0 < m.im := by
      refine hm.lt_of_ne' fun hm0 ↦ ?_
      -- For real `m` the left side is real, so `Im (z m) = 0`, hence `m = 0` and `y = y - 1`.
      obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = m := ⟨m.re, Complex.ext rfl (by simp [hm0])⟩
      have hreal : ∫ t, (1 + (t : ℂ) * r)⁻¹ ∂ν = ((∫ t, (1 + t * r)⁻¹ ∂ν : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        simp
      rw [hreal] at h
      have him := congrArg Complex.im h
      have hr : r = 0 := by simpa [hz.ne'] using him
      simp [hr, eq_sub_iff_add_eq] at h
    refine ⟨hm', ?_⟩
    have hm0 : m ≠ 0 := Complex.ne_zero_of_im_pos hm'
    rw [integral_inv_one_add_eq hm'] at h
    apply mul_left_cancel₀ hm0
    linear_combination h + mul_inv_cancel₀ hm0

/-- If `ν` lives on `[0, ∞)`, then every solution `m` of Silverstein's equation at `z` satisfies
`0 ≤ Im (z m)`. -/
theorem IsSilversteinSolution.im_mul_nonneg [IsProbabilityMeasure ν]
    (h : IsSilversteinSolution ν y z m) (hν : ∀ᵐ t ∂ν, 0 ≤ t) : 0 ≤ (z * m).im := by
  have hint := integrable_ofReal_div_one_add_ofReal_mul (ν := ν) h.im_pos.ne'
  have hzm : z * m = -1 + y * ∫ t, m * ((t : ℂ) / (1 + t * m)) ∂ν := by
    rw [integral_const_mul]
    linear_combination m * h.eq_neg_inv_add_mul_integral - mul_inv_cancel₀ h.ne_zero
  have him := integral_im (hint.const_mul m)
  simp only [RCLike.im_eq_complex_im] at him
  rw [hzm, add_im, neg_im, one_im, neg_zero, zero_add, im_ofReal_mul, ← him]
  refine mul_nonneg y.coe_nonneg (integral_nonneg_of_ae ?_)
  filter_upwards [hν] with t ht
  -- `m t / (1 + t m) = 1 - (1 + t m)⁻¹` has imaginary part `t Im m / |1 + t m|²`.
  have hne := slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane h.im_pos.ne' t)
  have he : m * ((t : ℂ) / (1 + t * m)) = 1 - (1 + (t : ℂ) * m)⁻¹ := by
    rw [mul_div_assoc', div_eq_iff hne, sub_mul, inv_mul_cancel₀ hne]
    ring
  rw [he]
  simp only [Pi.zero_apply, sub_im, one_im, inv_im, zero_sub, add_im, im_ofReal_mul, zero_add,
    neg_div, neg_neg]
  exact div_nonneg (mul_nonneg ht h.im_pos.le) (normSq_nonneg _)

/-! ### Existence by iteration -/

/-- The map `m ↦ -(z - y ∫ t / (1 + t m) dν)⁻¹`. Its fixed points in the upper half-plane are the
solutions of Silverstein's equation, and for `Im z > 0` it maps the upper half-plane into itself.
-/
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

/-- For `Im z > 0`, `silversteinMap` sends the closed upper half-plane into the region
`Im z |m|² ≤ Im m` of the upper half-plane. -/
theorem im_pos_and_im_mul_sq_norm_le_im_silversteinMap (hz : 0 < z.im) (hm : 0 ≤ m.im) :
    0 < (silversteinMap ν y z m).im ∧
      z.im * ‖silversteinMap ν y z m‖ ^ 2 ≤ (silversteinMap ν y z m).im := by
  -- `silversteinMap ν y z m = -w⁻¹`, where `Im w ≥ Im z > 0`.
  have hle := im_le_im_sub_mul_integral_ofReal_div_one_add_ofReal_mul (ν := ν) (z := z)
    y.coe_nonneg hm
  have hne := sub_mul_integral_ofReal_div_one_add_ofReal_mul_ne_zero (ν := ν) y.coe_nonneg hz hm
  rw [silversteinMap_def]
  generalize z - y * ∫ t, (t : ℂ) / (1 + t * m) ∂ν = w at hle hne ⊢
  have hw : 0 < normSq w := normSq_pos.2 hne
  have him : (-w⁻¹).im = w.im / normSq w := by simp [neg_div]
  have hn : ‖-w⁻¹‖ ^ 2 = (normSq w)⁻¹ := by simp [Complex.sq_norm]
  rw [him, hn, ← div_eq_mul_inv]
  exact ⟨div_pos (hz.trans_le hle) hw, div_le_div_of_nonneg_right hle hw.le⟩

section Existence

variable [IsFiniteMeasure ν]

/-- The imaginary part of `silversteinMap ν y z m` is
`|silversteinMap ν y z m|² (Im z + y Im m ∫ |t / (1 + t m)|² dν)`. -/
theorem im_silversteinMap :
    (silversteinMap ν y z m).im = ‖silversteinMap ν y z m‖ ^ 2 *
      (z.im + y * (m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν)) := by
  rw [silversteinMap_def, ← im_sub_mul_integral_ofReal_div_one_add_ofReal_mul]
  simp [inv_im, Complex.sq_norm]
  ring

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
  set w₁ := z - y * ∫ t, (t : ℂ) / (1 + t * m₁) ∂ν
  set w₂ := z - y * ∫ t, (t : ℂ) / (1 + t * m₂) ∂ν
  have hdiff := integral_sub_integral_ofReal_div_one_add_ofReal_mul (ν := ν) hm₁.ne' hm₂.ne'
  have heq : Φ₁ - Φ₂ = Φ₁ * Φ₂ * (y * ((m₁ - m₂) * I)) := by
    rw [hΦ₁, hΦ₂, silversteinMap_def, silversteinMap_def, neg_sub_neg,
      inv_sub_inv' (sub_mul_integral_ofReal_div_one_add_ofReal_mul_ne_zero y.coe_nonneg hz hm₂.le)
        (sub_mul_integral_ofReal_div_one_add_ofReal_mul_ne_zero y.coe_nonneg hz hm₁.le)]
    linear_combination (-(y : ℂ) * w₁⁻¹ * w₂⁻¹) * hdiff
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

/-- In the region `Im z |m|² ≤ Im m`, the factor of `|Φ m|²` in the contraction estimate is at
most `c Im Φ(m)`, where `c = D / (Im z + D) < 1` and `D = y (Im z)⁻¹ ∫ t² dν`. -/
private lemma mul_sq_norm_silversteinMap_le (hν : Integrable (fun t : ℝ ↦ t ^ 2) ν)
    (hz : 0 < z.im) (hm : 0 < m.im) (hP : z.im * ‖m‖ ^ 2 ≤ m.im) :
    y * (m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν) * ‖silversteinMap ν y z m‖ ^ 2 ≤
      y * ((∫ t, t ^ 2 ∂ν) / z.im) / (z.im + y * ((∫ t, t ^ 2 ∂ν) / z.im)) *
        (silversteinMap ν y z m).im := by
  have ha := mul_le_mul_of_nonneg_left
    (im_mul_integral_sq_norm_ofReal_div_one_add_ofReal_mul_le hν hz hP) y.coe_nonneg
  have ha0 := mul_im_mul_integral_nonneg (ν := ν) (y := y) hm.le
  have hD : 0 ≤ (y : ℝ) * ((∫ t, t ^ 2 ∂ν) / z.im) :=
    mul_nonneg y.coe_nonneg (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) hz.le)
  rw [im_silversteinMap]
  set a := (y : ℝ) * (m.im * ∫ t, ‖(t : ℂ) / (1 + t * m)‖ ^ 2 ∂ν)
  set D := (y : ℝ) * ((∫ t, t ^ 2 ∂ν) / z.im)
  have hca : a ≤ D / (z.im + D) * (z.im + a) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have := mul_le_mul_of_nonneg_left hca (sq_nonneg ‖silversteinMap ν y z m‖)
  nlinarith

/-- The contraction estimate on the region `Im z |m|² ≤ Im m`: by
`sq_norm_silversteinMap_sub_mul_le` and `mul_sq_norm_silversteinMap_le`,
`|Φ m₁ - Φ m₂|² Im m₁ Im m₂ ≤ c² |m₁ - m₂|² Im Φ(m₁) Im Φ(m₂)`, where `c = D / (Im z + D) < 1`
and `D = y (Im z)⁻¹ ∫ t² dν`. -/
private lemma sq_norm_silversteinMap_sub_mul_le_sq_mul (hν : Integrable (fun t : ℝ ↦ t ^ 2) ν)
    (hz : 0 < z.im) (hm₁ : 0 < m₁.im) (hP₁ : z.im * ‖m₁‖ ^ 2 ≤ m₁.im) (hm₂ : 0 < m₂.im)
    (hP₂ : z.im * ‖m₂‖ ^ 2 ≤ m₂.im) :
    ‖silversteinMap ν y z m₁ - silversteinMap ν y z m₂‖ ^ 2 * (m₁.im * m₂.im) ≤
      (y * ((∫ t, t ^ 2 ∂ν) / z.im) / (z.im + y * ((∫ t, t ^ 2 ∂ν) / z.im))) ^ 2 *
        ‖m₁ - m₂‖ ^ 2 * ((silversteinMap ν y z m₁).im * (silversteinMap ν y z m₂).im) := by
  set c := y * ((∫ t, t ^ 2 ∂ν) / z.im) / (z.im + y * ((∫ t, t ^ 2 ∂ν) / z.im))
  have hc0 : 0 ≤ c := by positivity
  have hf₁ := mul_sq_norm_silversteinMap_le (y := y) hν hz hm₁ hP₁
  have hf₂ := mul_sq_norm_silversteinMap_le (y := y) hν hz hm₂ hP₂
  have h₀ := mul_nonneg (mul_im_mul_integral_nonneg (ν := ν) (y := y) hm₂.le)
    (sq_nonneg ‖silversteinMap ν y z m₂‖)
  have hc₁ := mul_nonneg hc0
    (im_pos_and_im_mul_sq_norm_le_im_silversteinMap (ν := ν) (y := y) hz hm₁.le).1.le
  calc _ ≤ _ := sq_norm_silversteinMap_sub_mul_le (ν := ν) (y := y) hz hm₁ hm₂
    _ ≤ ‖m₁ - m₂‖ ^ 2 *
          ((c * (silversteinMap ν y z m₁).im) * (c * (silversteinMap ν y z m₂).im)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hf₁ hf₂ h₀ hc₁) (sq_nonneg _)
    _ = _ := by ring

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
        (Complex.norm_ofReal_div_one_add_ofReal_mul_le_abs_add hz hP)))
  have hn : A⁻¹ ≤ ‖silversteinMap ν y z m‖ := by
    rw [silversteinMap_def, norm_neg, norm_inv]
    exact inv_anti₀ (norm_pos_iff.2
      (sub_mul_integral_ofReal_div_one_add_ofReal_mul_ne_zero y.coe_nonneg hz hm.le)) hw
  calc z.im / A ^ 2 = z.im * A⁻¹ ^ 2 := by rw [inv_pow, div_eq_mul_inv]
    _ ≤ z.im * ‖silversteinMap ν y z m‖ ^ 2 := by gcongr
    _ ≤ _ := (im_pos_and_im_mul_sq_norm_le_im_silversteinMap hz hm.le).2

/-- The iterates of `silversteinMap` from a point of the region `Im z |m|² ≤ Im m` of the upper
half-plane converge to a solution of Silverstein's equation: they converge by
`Complex.exists_tendsto_iterate_of_sq_norm_sub_mul_im_le` and
`sq_norm_silversteinMap_sub_mul_le_sq_mul`, their imaginary parts stay above a positive constant
by `div_sq_le_im_silversteinMap`, and dominated convergence passes the iteration to the limit. -/
private lemma exists_tendsto_iterate_silversteinMap (hν : Integrable (fun t : ℝ ↦ t ^ 2) ν)
    (hz : 0 < z.im) {m₀ : ℂ} (hm₀ : 0 < m₀.im) (hP₀ : z.im * ‖m₀‖ ^ 2 ≤ m₀.im) :
    ∃ m, IsSilversteinSolution ν y z m ∧
      Tendsto (fun n ↦ (silversteinMap ν y z)^[n] m₀) atTop (𝓝 m) := by
  set u : ℕ → ℂ := fun n ↦ (silversteinMap ν y z)^[n] m₀
  have hu (n : ℕ) : u (n + 1) = silversteinMap ν y z (u n) := Function.iterate_succ_apply' _ _ _
  set S : Set ℂ := {w | 0 < w.im ∧ z.im * ‖w‖ ^ 2 ≤ w.im}
  have hS : Set.MapsTo (silversteinMap ν y z) S S := fun _ hw ↦
    im_pos_and_im_mul_sq_norm_le_im_silversteinMap hz hw.1.le
  have hP (n : ℕ) : u n ∈ S := hS.iterate n ⟨hm₀, hP₀⟩
  have hc : |y * ((∫ t, t ^ 2 ∂ν) / z.im) / (z.im + y * ((∫ t, t ^ 2 ∂ν) / z.im))| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_lt_one (by positivity)).2 (by linarith)
  obtain ⟨m, hm⟩ := Complex.exists_tendsto_iterate_of_sq_norm_sub_mul_im_le hS
    (fun a ha ↦ ⟨ha.1, (im_le_norm a).trans (Complex.norm_le_inv_of_mul_sq_norm_le_im hz ha.2)⟩)
    hc (fun _ ha _ hb ↦ sq_norm_silversteinMap_sub_mul_le_sq_mul hν hz ha.1 ha.2 hb.1 hb.2)
    ⟨hm₀, hP₀⟩
  set A := ‖z‖ + y * ∫ t, (|t| + t ^ 2 / z.im) ∂ν
  have hlow (n : ℕ) : z.im / A ^ 2 ≤ (u (n + 1)).im :=
    hu n ▸ div_sq_le_im_silversteinMap hν hz (hP n).1 (hP n).2
  have hA : 0 < A := add_pos_of_pos_of_nonneg (hz.trans_le (im_le_norm z))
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
        (slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane hmim.ne' t))
  have hΦ : Tendsto (fun n ↦ u (n + 1)) atTop (𝓝 (silversteinMap ν y z m)) := by
    simp_rw [hu, silversteinMap_def]
    exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hg)).inv₀
      (sub_mul_integral_ofReal_div_one_add_ofReal_mul_ne_zero y.coe_nonneg hz hmim.le)).neg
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

/-- **The solution of Silverstein's equation is analytic on the upper half-plane.** For a finite
measure `ν` with finite second moment and `y ≥ 0`, there is a function `s`, analytic on the upper
half-plane, such that `s z` solves Silverstein's equation at every `z` with `Im z > 0`. -/
theorem exists_analyticOnNhd_isSilversteinSolution (hν : Integrable (fun t : ℝ ↦ t ^ 2) ν) :
    ∃ s : ℂ → ℂ, AnalyticOnNhd ℂ s {z | 0 < z.im} ∧
      ∀ z, 0 < z.im → IsSilversteinSolution ν y z (s z) := by
  classical
  let s : ℂ → ℂ := fun z ↦
    if hz : 0 < z.im then (exists_isSilversteinSolution (y := y) hν hz).choose else 0
  have hs (z : ℂ) (hz : 0 < z.im) : IsSilversteinSolution ν y z (s z) := by
    simp only [s, hz, ↓reduceDIte]
    exact (exists_isSilversteinSolution hν hz).choose_spec
  -- Near each point, `s` agrees with the analytic local solution, by uniqueness.
  refine ⟨s, fun z hz ↦ ?_, hs⟩
  obtain ⟨g, hg, -, hgs⟩ := (hs z hz).exists_analyticAt hz
  refine hg.congr ?_
  filter_upwards [hgs, (isOpen_lt continuous_const continuous_im).mem_nhds hz] with w hw hwU
  exact hw.unique (hs w hwU) hwU

/-- From any point of the upper half-plane, the iterates of `silversteinMap` converge to the
solution of Silverstein's equation, when `ν` is a finite measure with finite second moment. -/
theorem IsSilversteinSolution.tendsto_iterate_silversteinMap (h : IsSilversteinSolution ν y z m)
    (hν : Integrable (fun t : ℝ ↦ t ^ 2) ν) (hz : 0 < z.im) {m₀ : ℂ} (hm₀ : 0 < m₀.im) :
    Tendsto (fun n ↦ (silversteinMap ν y z)^[n] m₀) atTop (𝓝 m) := by
  obtain ⟨hpos, hP⟩ := im_pos_and_im_mul_sq_norm_le_im_silversteinMap (ν := ν) (y := y) hz hm₀.le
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
  · have hm0 := h.ne_zero
    have hm1 : 1 + m ≠ 0 := by
      simpa using slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane h.im_pos.ne' 1)
    have e := h.eq_neg_inv_add_mul_integral
    rw [hint] at e
    field_simp at e
    linear_combination e
  · have hm0 : m ≠ 0 := fun h' ↦ by simp [h'] at hq
    have hm1 : 1 + m ≠ 0 := by
      simpa using slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane hm.ne' 1)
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
        (Complex.notMem_image_ofReal_of_im_ne_zero hz.ne') (Complex.ne_zero_of_im_pos hz)⟩

/-- For `ν = δ₁` and `z` in the upper half-plane, the unique solution of Silverstein's equation is
the companion transform `y m_{MP_y}(z) - (1 - y) z⁻¹` of the Marchenko–Pastur law. -/
@[simp]
theorem isSilversteinSolution_dirac_one_iff_eq_marchenkoPasturCompanion (hz : 0 < z.im) :
    IsSilversteinSolution (Measure.dirac 1) y z m ↔ m = marchenkoPasturCompanion y z :=
  ⟨fun h ↦ h.unique (isSilversteinSolution_marchenkoPasturCompanion hz) hz,
    fun h ↦ h ▸ isSilversteinSolution_marchenkoPasturCompanion hz⟩

end TauCeti.Probability
