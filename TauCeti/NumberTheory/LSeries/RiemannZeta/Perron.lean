/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.Rectangle
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Vertical
import TauCeti.NumberTheory.LFunctions.Continued.RiemannZeta
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic

/-!
# The finite Perron contour for the Riemann zeta function

Shifting the contour for `-(ζ′/ζ)(s) x^s/s` crosses the pole of `ζ` at `1`, the pole of the
kernel at `0`, and the trivial and nontrivial zeros of `ζ`. The horizontal and shifted vertical
integrals are kept explicitly. The nontrivial zeros enter with their multiplicities in the
completed function. The trivial zero contributions sum to `-½ log (1 - x⁻²)` for `|x| > 1`.

On the right edge `c > 1`, `riemannZetaPerronIntegral_eq_integral_LSeries` identifies
the normalized integral with the truncated Perron integral for the von Mangoldt function.
Absolute convergence gives `norm_riemannZetaPerronIntegral_sub_le`, which bounds the cost of
increasing the height from `T > 0` to `H ≥ T` for `x ≥ 0`.

See H. Davenport, *Multiplicative Number Theory*, 3rd ed., §17.
-/

public section

open Complex Set
open scoped Real Interval

namespace TauCeti

open Contour LFunctions

/-- The complex integrand for sharp Perron inversion of the zeta logarithmic derivative. -/
noncomputable def riemannZetaPerronIntegrand (x : ℝ) (s : ℂ) : ℂ :=
  -logDeriv riemannZeta s * ((x : ℂ) ^ s / s)

/-- The negative logarithmic derivative times the un-subtracted Perron kernel. -/
theorem riemannZetaPerronIntegrand_def (x : ℝ) (s : ℂ) :
    riemannZetaPerronIntegrand x s = -logDeriv riemannZeta s * ((x : ℂ) ^ s / s) := (rfl)

/-- On a vertical line the zeta integrand factors through the usual Perron kernel. -/
theorem riemannZetaPerronIntegrand_add_mul_I (x c t : ℝ) :
    riemannZetaPerronIntegrand x (c + t * I) =
      -logDeriv riemannZeta (c + t * I) * perronIntegrand x c t := by
  rw [riemannZetaPerronIntegrand_def, perronIntegrand_def]

/-- The normalized vertical integral of `-(ζ′/ζ)(s) x^s/s` from `c - iT` to `c + iT`.
Parametrizing by the imaginary part cancels the `i` in the factor `1/(2πi)`. -/
noncomputable def riemannZetaPerronIntegral (x c T : ℝ) : ℂ :=
  (∫ t in -T..T, riemannZetaPerronIntegrand x (c + t * I)) / (2 * π : ℂ)

/-- Defining equation: `riemannZetaPerronIntegral x c T` is `(2π)⁻¹` times the integral over `-T..T`
of the zeta Perron integrand on `Re s = c`. -/
theorem riemannZetaPerronIntegral_def (x c T : ℝ) :
    riemannZetaPerronIntegral x c T =
      (∫ t in -T..T, riemannZetaPerronIntegrand x (c + t * I)) / (2 * π : ℂ) := (rfl)

/-- A segment of height zero has zero integral. -/
@[simp] theorem riemannZetaPerronIntegral_height_zero (x c : ℝ) :
    riemannZetaPerronIntegral x c 0 = 0 := by
  simp [riemannZetaPerronIntegral_def]

/-- At cutoff `x = 0` the normalized zeta Perron integral is zero, for every abscissa and height. -/
@[simp] theorem riemannZetaPerronIntegral_zero (c T : ℝ) :
    riemannZetaPerronIntegral 0 c T = 0 := by
  simp [riemannZetaPerronIntegral_def, riemannZetaPerronIntegrand_add_mul_I]

open scoped ArithmeticFunction in
/-- To the right of the pole, the zeta Perron integral is the truncated Perron integral
of the Dirichlet series of the von Mangoldt function. -/
theorem riemannZetaPerronIntegral_eq_integral_LSeries {c : ℝ} (hc : 1 < c) (x T : ℝ) :
    riemannZetaPerronIntegral x c T =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -T..T,
        LSeries (fun n ↦ (Λ n : ℂ)) (c + t * I) * perronIntegrand x c t := by
  rw [riemannZetaPerronIntegral_def, div_eq_inv_mul, ofReal_mul, ofReal_ofNat]
  apply congrArg ((2 * π : ℂ)⁻¹ * ·)
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  have hs : 1 < ((c : ℂ) + t * I).re := by simpa using hc
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    riemannZetaPerronIntegrand_add_mul_I, logDeriv_apply, neg_div]

/-- For `x ≥ 0` on the line `c > 1`, raising the height of the normalized zeta Perron integral
from `T > 0` to `H ≥ T` costs at most the total length of the added segments times the
absolute convergence bound for the integrand, divided by `2π`. -/
theorem norm_riemannZetaPerronIntegral_sub_le {x c T H : ℝ}
    (hx : 0 ≤ x) (hc : 1 < c) (hT : 0 < T) (hH : T ≤ H) :
    ‖riemannZetaPerronIntegral x c H - riemannZetaPerronIntegral x c T‖ ≤
      -(logDeriv riemannZeta c).re * (x ^ c / T) * (H - T) / π := by
  have hc₀ : c ≠ 0 := (zero_lt_one.trans hc).ne'
  rcases hx.eq_or_lt with rfl | hx₀
  · simp [Real.zero_rpow hc₀]
  have hB (t : ℝ) (_ : T ≤ |t|) (_ : |t| ≤ H) :
      ‖-logDeriv riemannZeta (c + t * I)‖ ≤ -(logDeriv riemannZeta c).re := by
    rw [norm_neg]
    exact norm_logDeriv_riemannZeta_le_of_le_re hc (by simp)
  have hsegments := norm_integral_mul_perronIntegrand_sub_integral_le
    (F := fun s ↦ -logDeriv riemannZeta s) hx hT hH
    (((continuous_logDeriv_riemannZeta_add_mul_I hc).neg.mul
      (continuous_perronIntegrand hx₀.ne' hc₀)).intervalIntegrable ..)
    (Filter.Eventually.of_forall hB)
  simp only [riemannZetaPerronIntegral_def, riemannZetaPerronIntegrand_add_mul_I]
  rw [← sub_div, norm_div, norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine (div_le_div_of_nonneg_right hsegments (by positivity)).trans_eq ?_
  ring

/-- Away from zero, the residue is minus the meromorphic order of zeta times `x^s/s`. -/
theorem residue_riemannZetaPerronIntegrand_of_ne_zero (x : ℝ) {s : ℂ}
    (hs : s ≠ 0) {m : ℤ} (hm : meromorphicOrderAt riemannZeta s = (m : WithTop ℤ)) :
    residue (riemannZetaPerronIntegrand x) s = -(m : ℂ) * ((x : ℂ) ^ s / s) := by
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ -((x : ℂ) ^ z / z)) s :=
    ((analyticAt_id.const_cpow (.inr hs)).div analyticAt_id hs).neg
  have hζ := meromorphic_riemannZeta s
  have hres := residue_mul_of_neg_one_le hζ.logDeriv (neg_one_le_meromorphicOrderAt_logDeriv hζ) ha
  rw [residue_logDeriv_eq_meromorphicOrderAt hζ hm] at hres
  simpa only [funext (riemannZetaPerronIntegrand_def x), neg_mul, mul_neg] using hres

/-- At `0` the residue of the Perron integrand for nonzero `x` is `-log (2π)`. -/
@[simp] theorem residue_riemannZetaPerronIntegrand_zero {x : ℝ} (hx : x ≠ 0) :
    residue (riemannZetaPerronIntegrand x) 0 = -(Real.log (2 * π) : ℂ) := by
  have hz : riemannZeta 0 ≠ 0 := by simp [riemannZeta_zero]
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z) 0 :=
    ((analyticOn_riemannZeta 0 zero_ne_one).logDeriv hz).neg.mul
      (analyticAt_id.const_cpow (.inl (ofReal_ne_zero.mpr hx)))
  rw [residue_eq_of_eventuallyEq_div_sub ha (Filter.Eventually.of_forall fun s ↦ by
    rw [riemannZetaPerronIntegrand_def, sub_zero, mul_div_assoc]), cpow_zero, mul_one]
  simp only [logDeriv_apply, riemannZeta_zero, deriv_riemannZeta_zero,
    ofReal_log (by positivity : 0 ≤ 2 * π), ofReal_mul, ofReal_ofNat]
  ring

/-- At the simple pole of zeta, the Perron residue is `x`. -/
@[simp] theorem residue_riemannZetaPerronIntegrand_one (x : ℝ) :
    residue (riemannZetaPerronIntegrand x) 1 = x := by
  simpa using residue_riemannZetaPerronIntegrand_of_ne_zero x one_ne_zero
    (m := -1) (by simp)

/-- At the simple trivial zero `-2(j + 1)`, the Perron residue is `(x⁻²)^(j + 1) / (2(j + 1))`. -/
@[simp] theorem residue_riemannZetaPerronIntegrand_neg_two_mul_nat_add_one (x : ℝ) (j : ℕ) :
    residue (riemannZetaPerronIntegrand x) (-(2 * (j + 1))) =
      ((x : ℂ)⁻¹ ^ 2) ^ (j + 1) / (2 * (j + 1)) := by
  rw [← neg_mul]
  have hnonzero : (-2 * (j + 1) : ℂ) ≠ 0 :=
    ne_of_apply_ne re (by simpa using (re_neg_two_mul_nat_add_one_lt_zero j).ne)
  have hm : meromorphicOrderAt riemannZeta (-2 * (j + 1)) = (1 : WithTop ℤ) := by
    rw [meromorphicOrderAt_riemannZeta_eq_sub,
      meromorphicOrderAt_completedRiemannZeta_neg_two_mul_nat_add_one,
      (meromorphicOrderAt_Gammaℝ_eq_neg_one_iff _).2 ⟨j + 1, by push_cast; ring⟩]
    norm_num
  rw [residue_riemannZetaPerronIntegrand_of_ne_zero x hnonzero (m := 1) (by simpa using hm)]
  have hpow : ((x : ℂ) ^ (-2 * (j + 1) : ℂ)) = ((x : ℂ)⁻¹ ^ 2) ^ (j + 1) := by
    have h := cpow_mul_nat (x : ℂ) (-2) (j + 1)
    push_cast at h
    simpa [cpow_neg, inv_pow] using h
  rw [hpow]
  simp [div_neg]

/-- At a point of the open critical strip the Perron residue uses the multiplicity in the
completed zeta function, with a minus sign. -/
theorem residue_riemannZetaPerronIntegrand_of_re_mem_Ioo (x : ℝ) {s : ℂ}
    (hs : s.re ∈ Ioo 0 1) :
    residue (riemannZetaPerronIntegrand x) s =
      -(zetaZeroMult s : ℂ) * ((x : ℂ) ^ s / s) := by
  have h₀ := ne_zero_of_re_pos hs.1
  have h₁ : s ≠ 1 := ne_of_apply_ne re (by simpa using hs.2.ne)
  have hΓ := (meromorphicOrderAt_Gammaℝ_eq_zero_iff s).2 (Gammaℝ_ne_zero_of_re_pos hs.1)
  simpa using residue_riemannZetaPerronIntegrand_of_ne_zero x h₀ (m := zetaZeroMult s) (by
    rw [meromorphicOrderAt_riemannZeta_eq_sub]
    simp [hΓ, meromorphicOrderAt_completedRiemannZeta_eq_zetaZeroMult h₀ h₁])

/-- For `|x| > 1`, the series of trivial zero residues converges to the logarithmic term in the
sharp explicit formula. -/
theorem hasSum_residue_riemannZetaPerronIntegrand_neg_two_mul_nat_add_one {x : ℝ} (hx : 1 < |x|) :
    HasSum (fun j : ℕ ↦ residue (riemannZetaPerronIntegrand x) (-2 * (j + 1)))
      (-(1 / 2 : ℂ) * (Real.log (1 - x⁻¹ ^ 2) : ℂ)) := by
  have hr : x⁻¹ ^ 2 < 1 := by
    rw [← sq_abs x⁻¹, abs_inv]
    simpa only [one_pow] using pow_lt_pow_left₀ (inv_lt_one_of_one_lt₀ hx)
      (by positivity : 0 ≤ |x|⁻¹) (by decide : (2 : ℕ) ≠ 0)
  have hz : ‖(x : ℂ)⁻¹ ^ 2‖ < 1 := by
    simpa [norm_pow, ← abs_inv, sq_abs] using hr
  have hlog : Complex.log (1 - (x : ℂ)⁻¹ ^ 2) = (Real.log (1 - x⁻¹ ^ 2) : ℂ) := by
    simpa only [ofReal_sub, ofReal_one, ofReal_pow, ofReal_inv] using
      (ofReal_log (sub_nonneg.mpr hr.le)).symm
  have hs := (hasSum_taylorSeries_neg_log' hz).mul_left (1 / 2 : ℂ)
  rw [hlog] at hs
  simp only [mul_neg, ← neg_mul] at hs
  refine hs.congr_fun fun j ↦ ?_
  simp only [neg_mul, residue_riemannZetaPerronIntegrand_neg_two_mul_nat_add_one,
    div_eq_mul_inv, mul_inv_rev]
  ring

private noncomputable def perronLeft (M : ℕ) : ℝ := -(2 * M + 1 / 2)

private lemma perronLeft_def (M : ℕ) : perronLeft M = -(2 * M + 1 / 2 : ℝ) := rfl

private def trivialZero (j : ℕ) : ℂ := -2 * (j + 1)

private lemma trivialZero_re (j : ℕ) : (trivialZero j).re = -2 * ((j : ℝ) + 1) := by
  simp [trivialZero, mul_re]

private lemma trivialZero_injective : Function.Injective trivialZero := by
  intro i j hij
  have h := congrArg re hij
  rw [trivialZero_re, trivialZero_re] at h
  exact_mod_cast (by linarith : (i : ℝ) = j)

private lemma trivialZero_im (j : ℕ) : (trivialZero j).im = 0 := by
  simp [trivialZero, mul_im]

private lemma trivialZero_mem_image_range {j M : ℕ} (h : perronLeft M ≤ (trivialZero j).re) :
    trivialZero j ∈ (Finset.range M).image trivialZero := by
  rw [perronLeft, trivialZero_re] at h
  have hj : j < M := by
    by_contra! hle
    have : (M : ℝ) ≤ j := by exact_mod_cast hle
    linarith
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)

open Classical in
private noncomputable def perronPoles (M : ℕ) (T : ℝ) : Finset ℂ :=
  insert 0 (insert 1 (zetaZerosWithinHeight T ∪ (Finset.range M).image trivialZero))

private lemma perronPoles_subset {M : ℕ} {c T : ℝ} (hc : 1 < c) (hT : 0 < T)
    (hclear : ∀ z ∈ zetaZerosWithinHeight T, |z.im| < T) :
    ∀ z ∈ perronPoles M T, z ∈ Ioo (perronLeft M) c ×ℂ Ioo (-T) T := by
  have hleft : perronLeft M < 0 := neg_lt_zero.mpr (by positivity)
  intro z hz
  simp only [perronPoles, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_range] at hz
  rcases hz with rfl | rfl | hz | ⟨j, hj, rfl⟩
  · simp [mem_reProdIm, hleft, zero_lt_one.trans hc, hT]
  · simp [mem_reProdIm, hleft.trans zero_lt_one, hc, hT]
  · have hr := re_mem_Ioo_of_zetaZeroMult_ne_zero (mem_zetaZerosWithinHeight.mp hz).1
    exact ⟨⟨hleft.trans hr.1, hr.2.trans hc⟩, abs_lt.mp (hclear z hz)⟩
  · have hj' : (j : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt hj
    rw [mem_reProdIm, mem_Ioo, mem_Ioo, trivialZero_re, trivialZero_im, perronLeft]
    exact ⟨⟨by linarith, by linarith [j.cast_nonneg (α := ℝ)]⟩, by constructor <;> linarith⟩

private lemma analyticAt_riemannZetaPerronIntegrand_off_poles (x : ℝ) {c T : ℝ}
    {M : ℕ} {z : ℂ} (hz : z ∈ Icc (perronLeft M) c ×ℂ Icc (-T) T \ perronPoles M T) :
    AnalyticAt ℂ (riemannZetaPerronIntegrand x) z := by
  have hnot : z ≠ 0 ∧ z ≠ 1 ∧ z ∉ zetaZerosWithinHeight T ∧
      z ∉ (Finset.range M).image trivialZero := by
    simpa [perronPoles, not_or] using hz.2
  have hζ : riemannZeta z ≠ 0 := by
    intro h
    rcases le_or_gt z.re 0 with hle | hlt
    · obtain ⟨j, rfl⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hle).mp h
      exact hnot.2.2.2 (trivialZero_mem_image_range hz.1.1.1)
    · have hm : zetaZeroMult z ≠ 0 := zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.mpr
        ⟨h, fun ⟨j, hj⟩ ↦ hlt.not_gt (hj ▸ re_neg_two_mul_nat_add_one_lt_zero j), hnot.2.1⟩
      exact hnot.2.2.1 (mem_zetaZerosWithinHeight.mpr ⟨hm, abs_le.mpr hz.1.2⟩)
  simp only [funext (riemannZetaPerronIntegrand_def x)]
  exact ((analyticOn_riemannZeta z hnot.2.1).logDeriv hζ).neg.mul
    ((analyticAt_id.const_cpow (.inr hnot.1)).div analyticAt_id hnot.1)

open Classical in
private lemma sum_residue_perronPoles {x T : ℝ} (hx : x ≠ 0) (M : ℕ) :
    ∑ z ∈ perronPoles M T, residue (riemannZetaPerronIntegrand x) z =
      (x : ℂ) - (Real.log (2 * π) : ℂ) -
        (∑ z ∈ zetaZerosWithinHeight T, (zetaZeroMult z : ℂ) * ((x : ℂ) ^ z / z)) +
        ∑ j ∈ Finset.range M, ((x : ℂ)⁻¹ ^ 2) ^ (j + 1) / (2 * (j + 1)) := by
  have hneg (z) (hz : z ∈ (Finset.range M).image trivialZero) : z.re < 0 := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
    exact re_neg_two_mul_nat_add_one_lt_zero j
  have hpos (z) (hz : z ∈ zetaZerosWithinHeight T) : 0 < z.re :=
    (re_mem_Ioo_of_zetaZeroMult_ne_zero (mem_zetaZerosWithinHeight.mp hz).1).1
  have hdisj : Disjoint (zetaZerosWithinHeight T) ((Finset.range M).image trivialZero) :=
    Finset.disjoint_left.mpr fun z hz hz' ↦ (hpos z hz).not_gt (hneg z hz')
  have h₁ : (1 : ℂ) ∉ zetaZerosWithinHeight T ∪ (Finset.range M).image trivialZero := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · simp at h
    · exact (not_lt_of_ge zero_le_one) (by simpa only [one_re] using hneg 1 h)
  have h₀ : (0 : ℂ) ∉ insert 1 (zetaZerosWithinHeight T ∪ (Finset.range M).image trivialZero) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact zero_ne_one h
    rcases Finset.mem_union.mp h with h | h
    · simpa using hpos 0 h
    · simpa using hneg 0 h
  have hsum : ∑ z ∈ zetaZerosWithinHeight T, residue (riemannZetaPerronIntegrand x) z =
      -(∑ z ∈ zetaZerosWithinHeight T, (zetaZeroMult z : ℂ) * ((x : ℂ) ^ z / z)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [residue_riemannZetaPerronIntegrand_of_re_mem_Ioo x
      (re_mem_Ioo_of_zetaZeroMult_ne_zero (mem_zetaZerosWithinHeight.mp hz).1), neg_mul]
  rw [perronPoles, Finset.sum_insert h₀, Finset.sum_insert h₁, Finset.sum_union hdisj,
    Finset.sum_image trivialZero_injective.injOn, hsum, residue_riemannZetaPerronIntegrand_zero hx,
    residue_riemannZetaPerronIntegrand_one x]
  simp only [trivialZero, neg_mul, residue_riemannZetaPerronIntegrand_neg_two_mul_nat_add_one]
  ring

/-- Shift the truncated zeta Perron integral from `c > 1` to `d = -(2M + 1/2)` at a positive
height `T` which is not the absolute ordinate of a nontrivial zero. The residue at `1` contributes
`x`, the one at `0` contributes `-log (2π)`, and all zeros inside the rectangle are counted with
their multiplicities. Both horizontal connectors and the shifted vertical integral are retained. -/
theorem intervalIntegral_riemannZetaPerronIntegrand_eq_uShaped_add_two_pi_mul_sum_residue
    {x c T : ℝ} (hx : x ≠ 0) (hc : 1 < c) (hT : 0 < T)
    (hclear : ∀ z ∈ zetaZerosWithinHeight T, |z.im| < T) (M : ℕ) :
    (∫ t in (-T)..T, riemannZetaPerronIntegrand x (c + t * I)) =
      (∫ t in (-T)..T, riemannZetaPerronIntegrand x (↑(-(2 * M + 1 / 2 : ℝ)) + t * I)) +
      ((∫ u in (-(2 * M + 1 / 2 : ℝ))..c, riemannZetaPerronIntegrand x (u + T * I)) -
        (∫ u in (-(2 * M + 1 / 2 : ℝ))..c,
          riemannZetaPerronIntegrand x (u + (-T : ℝ) * I))) / I +
      2 * π * ((x : ℂ) - (Real.log (2 * π) : ℂ) -
        (∑ z ∈ zetaZerosWithinHeight T, (zetaZeroMult z : ℂ) * ((x : ℂ) ^ z / z)) +
        ∑ j ∈ Finset.range M, ((x : ℂ)⁻¹ ^ 2) ^ (j + 1) / (2 * (j + 1))) := by
  have hd : perronLeft M ≤ c :=
    (neg_nonpos.mpr (by positivity)).trans (zero_lt_one.trans hc).le
  have hA := intervalIntegral_vertical_eq_uShaped_add_two_pi_mul_sum_residue hd
    (by linarith : -T ≤ T) (perronPoles_subset hc hT hclear)
    (fun _ hz ↦
      (analyticAt_riemannZetaPerronIntegrand_off_poles x hz).continuousAt.continuousWithinAt)
    (fun _ hz ↦
      (analyticAt_riemannZetaPerronIntegrand_off_poles x
        ⟨⟨Ioo_subset_Icc_self hz.1.1, Ioo_subset_Icc_self hz.1.2⟩, hz.2⟩).differentiableAt
        |>.differentiableWithinAt)
  rw [sum_residue_perronPoles hx, perronLeft_def] at hA
  exact hA

end TauCeti
