/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Basic
/-!
# Density API for the real Gaussian distribution

This file connects nondegenerate real Gaussian laws to `HasPDF` and identifies `pdf` at every
variance, including the singular zero-variance boundary. It also computes the logarithm of the
density and, for a nonzero variance, writes the real mass of a set as the integral of the density
over it (`measureReal_gaussianReal_eq_setIntegral`), and shows that a weighted geometric mean of
two Gaussian densities of a common variance is a multiple of a Gaussian density
(`gaussianPDFReal_rpow_mul_rpow_one_sub`, `gaussianPDF_rpow_mul_rpow_one_sub`), as is the geometric
mean of two Gaussian densities of arbitrary variances (`sqrt_gaussianPDFReal_mul_gaussianPDFReal`).
The product `p_v(a, x) p_w(x, b)` of two transition densities is `p_{v+w}(a, b)` times a Gaussian
density in `x` (`gaussianPDFReal_mul_gaussianPDFReal`, and
`gaussianPDFReal_toNNReal_mul_gaussianPDFReal_toNNReal` for variances proportional to the lengths of
two successive time intervals). In particular the square of a density is a
multiple of the density of half the variance (`sq_gaussianPDFReal`).
For `w ≠ 0` it also shows that the law `N(m, v)` weighted by `p_w(x, y) / p_{v+w}(m, y)`, with
`p_t(x, y)` the Gaussian density of mean `x` and variance `t` at `y`, is the Gaussian law of mean
`(w m + v y) / (v + w)` and variance `v w / (v + w)`
(`withDensity_gaussianPDFReal_div_gaussianReal`).
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
namespace TauCeti.Probability
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
/-- A variable with a nondegenerate Gaussian law has a density.

`v ≠ 0` is required, not merely convenient: `gaussianReal m 0` is `Measure.dirac m`, which is
singular with respect to `volume`. -/
theorem hasPDF_of_hasLaw_gaussianReal {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hX : HasLaw X (gaussianReal m v) P) : HasPDF X P :=
  HasLaw.hasPDF (by rwa [gaussianReal_of_var_ne_zero _ hv] at hX)
    (measurable_gaussianPDF m v).aemeasurable
/-- The density of a Gaussian law is `gaussianPDF`, at **every** variance. -/
theorem pdf_eq_gaussianPDF_of_hasLaw_gaussianReal {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) P) : pdf X P =ᵐ[volume] gaussianPDF m v := by
  rw [pdf_def, hX.map_eq]
  exact rnDeriv_gaussianReal m v
/-- The logarithm of the Gaussian density is
`log (gaussianPDFReal m w y) = -log (2πw) / 2 - (y - m)² / (2w)`. At `w = 0` both sides are `0`,
since `Real.log 0 = 0` and division by `0` gives `0`. -/
theorem log_gaussianPDFReal (m : ℝ) (w : ℝ≥0) (y : ℝ) :
    Real.log (gaussianPDFReal m w y) = -Real.log (2 * π * w) / 2 - (y - m) ^ 2 / (2 * w) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [gaussianPDFReal_zero_var]
  rw [gaussianPDFReal_def, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_exp]
  ring
/-- Derivative of the Gaussian log density in the location parameter. -/
theorem hasDerivAt_log_gaussianPDFReal (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (fun t ↦ Real.log (gaussianPDFReal t v x)) ((x - m) / v) m := by
  simp_rw [log_gaussianPDFReal]
  have h := ((((hasDerivAt_id' m).const_sub x).pow 2).div_const (2 * (v : ℝ))).const_sub
    (-Real.log (2 * Real.pi * v) / 2)
  apply h.congr_deriv
  ring
/-- For a nonzero variance, the real mass of a set `s` under `gaussianReal m v` is the integral
of the Gaussian density over `s`. -/
theorem measureReal_gaussianReal_eq_setIntegral (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (s : Set ℝ) :
    (gaussianReal m v).real s = ∫ t in s, gaussianPDFReal m v t := by
  rw [measureReal_def, gaussianReal_apply_eq_integral m hv,
    ENNReal.toReal_ofReal (integral_nonneg fun t => gaussianPDFReal_nonneg m v t)]
/-- A weighted geometric mean of two Gaussian densities of a common variance `v` is a
multiple of the Gaussian density at the weighted mean:
`φ_{m₀}^α φ_{m₁}^(1-α) = exp (α (α - 1) (m₀ - m₁)² / (2v)) φ_{α m₀ + (1 - α) m₁}`, for every real
`α`. This is completing the square in the exponent. At `v = 0` both sides are `0`. -/
theorem gaussianPDFReal_rpow_mul_rpow_one_sub (m₀ m₁ : ℝ) (v : ℝ≥0) (α y : ℝ) :
    gaussianPDFReal m₀ v y ^ α * gaussianPDFReal m₁ v y ^ (1 - α) =
      Real.exp (α * (α - 1) * (m₀ - m₁) ^ 2 / (2 * v)) *
        gaussianPDFReal (α * m₀ + (1 - α) * m₁) v y := by
  rcases eq_or_ne v 0 with rfl | hv
  · rcases eq_or_ne α 0 with rfl | hα
    · simp [gaussianPDFReal_zero_var]
    · simp [gaussianPDFReal_zero_var, Real.zero_rpow hα]
  rw [Real.rpow_def_of_pos (gaussianPDFReal_pos _ _ _ hv),
    Real.rpow_def_of_pos (gaussianPDFReal_pos _ _ _ hv), ← Real.exp_add,
    ← Real.exp_log (gaussianPDFReal_pos (α * m₀ + (1 - α) * m₁) v y hv), ← Real.exp_add,
    log_gaussianPDFReal, log_gaussianPDFReal, log_gaussianPDFReal]
  congr 1
  ring
/-- The `ℝ≥0∞`-valued form of `gaussianPDFReal_rpow_mul_rpow_one_sub`:
`φ_{m₀}^α φ_{m₁}^(1-α) = exp (α (α - 1) (m₀ - m₁)² / (2v)) φ_{α m₀ + (1 - α) m₁}` for every
variance `v` and every real `α`. At `v = 0` both sides are `0`. -/
theorem gaussianPDF_rpow_mul_rpow_one_sub (m₀ m₁ : ℝ) (v : ℝ≥0) (α y : ℝ) :
    gaussianPDF m₀ v y ^ α * gaussianPDF m₁ v y ^ (1 - α) =
      ENNReal.ofReal (Real.exp (α * (α - 1) * (m₀ - m₁) ^ 2 / (2 * v))) *
        gaussianPDF (α * m₀ + (1 - α) * m₁) v y := by
  rcases eq_or_ne v 0 with rfl | hv
  · rcases lt_trichotomy α 0 with hα | rfl | hα
    · simp [gaussianPDF_zero_var, ENNReal.zero_rpow_of_neg hα,
        ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < 1 - α)]
    · simp [gaussianPDF_zero_var]
    · simp [gaussianPDF_zero_var, ENNReal.zero_rpow_of_pos hα]
  rw [gaussianPDF, gaussianPDF, gaussianPDF,
    ENNReal.ofReal_rpow_of_pos (gaussianPDFReal_pos _ _ _ hv),
    ENNReal.ofReal_rpow_of_pos (gaussianPDFReal_pos _ _ _ hv),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (gaussianPDFReal_nonneg _ _ _) _),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    gaussianPDFReal_rpow_mul_rpow_one_sub m₀ m₁ v]
/-- The geometric mean of the Gaussian densities `φ_{a,v}` and `φ_{b,w}` is a multiple of a
Gaussian density: `√(φ_{a,v} φ_{b,w}) = √(2√(vw)/(v + w)) exp(-(a - b)²/(4(v + w))) φ_{c,u}`, with
mean `c = (w a + v b)/(v + w)` and variance `u = 2vw/(v + w)`. This is completing the square in
the exponent. It holds for all variances: when `v = 0` or `w = 0` both sides are `0`. -/
theorem sqrt_gaussianPDFReal_mul_gaussianPDFReal (a b : ℝ) (v w : ℝ≥0) (x : ℝ) :
    √(gaussianPDFReal a v x * gaussianPDFReal b w x) =
      √(2 * √((v : ℝ) * w) / (v + w)) * Real.exp (-(a - b) ^ 2 / (4 * (v + w))) *
        gaussianPDFReal ((w * a + v * b) / (v + w)) (2 * v * w / (v + w)) x := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  rw [Real.sqrt_eq_iff_eq_sq (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
    (gaussianPDFReal_nonneg _ _ _)) (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _)),
    gaussianPDFReal, gaussianPDFReal, gaussianPDFReal]
  push_cast
  have hV : 0 < (v : ℝ) := by positivity
  have hW : 0 < (w : ℝ) := by positivity
  set V : ℝ := (v : ℝ)
  set W : ℝ := (w : ℝ)
  set U : ℝ := 2 * V * W / (V + W)
  set c : ℝ := (W * a + V * b) / (V + W)
  -- The normalizing constants match.
  have hconst : (√(2 * π * V))⁻¹ * (√(2 * π * W))⁻¹ =
      (√(2 * √(V * W) / (V + W)) * (√(2 * π * U))⁻¹) ^ 2 := by
    have hs2 : √(V * W) ^ 2 = V * W := Real.sq_sqrt (by positivity)
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← mul_inv,
      ← Real.sqrt_mul (by positivity),
      show 2 * π * V * (2 * π * W) = (2 * π * √(V * W)) ^ 2 by rw [mul_pow, hs2]; ring,
      Real.sqrt_sq (by positivity)]
    simp only [U]
    field_simp
    rw [hs2]
  -- The exponents match after completing the square.
  have hexp : rexp (-(x - a) ^ 2 / (2 * V)) * rexp (-(x - b) ^ 2 / (2 * W)) =
      (rexp (-(a - b) ^ 2 / (4 * (V + W))) * rexp (-(x - c) ^ 2 / (2 * U))) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul]
    congr 1
    simp only [U, c]
    field_simp
    ring
  linear_combination rexp (-(x - a) ^ 2 / (2 * V)) * rexp (-(x - b) ^ 2 / (2 * W)) * hconst +
    (√(2 * √(V * W) / (V + W)) * (√(2 * π * U))⁻¹) ^ 2 * hexp

/-- **Completing the square in a product of transition densities**: with `p_t(x, y)` the Gaussian
density of mean `x` and variance `t` at `y`, the product `p_v(a, x) p_w(x, b)` is `p_{v+w}(a, b)`
times the Gaussian density of mean `(w a + v b) / (v + w)` and variance `v w / (v + w)` at `x`. If
`v = 0` or `w = 0`, both sides are `0`. -/
theorem gaussianPDFReal_mul_gaussianPDFReal (a b x : ℝ) (v w : ℝ≥0) :
    gaussianPDFReal a v x * gaussianPDFReal x w b =
      gaussianPDFReal a (v + w) b *
        gaussianPDFReal ((w * a + v * b) / (v + w)) (v * w / (v + w)) x := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  simp only [gaussianPDFReal, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add]
  -- The normalizing constants match.
  have hconst : (√(2 * π * v))⁻¹ * (√(2 * π * w))⁻¹ =
      (√(2 * π * (v + w)))⁻¹ * (√(2 * π * (v * w / (v + w))))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp
  -- The exponents match after completing the square.
  have hexp : rexp (-(x - a) ^ 2 / (2 * v)) * rexp (-(b - x) ^ 2 / (2 * w)) =
      rexp (-(b - a) ^ 2 / (2 * (v + w))) *
        rexp (-(x - (w * a + v * b) / (v + w)) ^ 2 / (2 * (v * w / (v + w)))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [mul_mul_mul_comm, hconst, hexp, mul_mul_mul_comm]

/-- **Completing the square between three times**: `gaussianPDFReal_mul_gaussianPDFReal` for the
transition densities `p_{θ(t-r)}(w, v)` and `p_{θ(b-t)}(v, y)`, written in the increments of the
position. The mean of the Gaussian density in `v` interpolates at the time `t` between `(r, w)` and
`(b, y)`. The identity holds for all real `θ`, `r`, `t`, `b`: if `θ(t-r) ≤ 0` or `θ(b-t) ≤ 0`, both
sides are `0`. -/
theorem gaussianPDFReal_toNNReal_mul_gaussianPDFReal_toNNReal (θ r t b w v y : ℝ) :
    gaussianPDFReal 0 (θ * (t - r)).toNNReal (v - w) *
        gaussianPDFReal 0 (θ * (b - t)).toNNReal (y - v) =
      gaussianPDFReal 0 (θ * (b - r)).toNNReal (y - w) *
        gaussianPDFReal (y + (b - t) / (b - r) * (w - y))
          (θ * ((t - r) * (b - t) / (b - r))).toNNReal v := by
  have hadd : θ * (t - r) + θ * (b - t) = θ * (b - r) := by ring
  have hvar : θ * ((t - r) * (b - t) / (b - r)) =
      θ * (t - r) * (θ * (b - t)) / (θ * (b - r)) := by
    rcases eq_or_ne θ 0 with rfl | hθ
    · simp
    · rw [mul_mul_mul_comm, mul_assoc θ θ, mul_div_mul_left _ _ hθ, mul_div_assoc θ]
  by_cases h : 0 < θ * (t - r) ∧ 0 < θ * (b - t)
  · obtain ⟨h1, h2⟩ := h
    have h3 : 0 < θ * (b - r) := hadd ▸ add_pos h1 h2
    have hθ : θ ≠ 0 := left_ne_zero_of_mul h1.ne'
    have hbr : b - r ≠ 0 := right_ne_zero_of_mul h3.ne'
    have hsum : (θ * (t - r)).toNNReal + (θ * (b - t)).toNNReal = (θ * (b - r)).toNNReal := by
      rw [← Real.toNNReal_add h1.le h2.le, hadd]
    have hquot : (θ * (t - r)).toNNReal * (θ * (b - t)).toNNReal / (θ * (b - r)).toNNReal =
        (θ * ((t - r) * (b - t) / (b - r))).toNNReal := by
      rw [hvar, Real.toNNReal_div (mul_pos h1 h2).le, Real.toNNReal_mul h1.le]
    simp only [gaussianPDFReal_sub, zero_add]
    rw [gaussianPDFReal_mul_gaussianPDFReal, hsum, hquot]
    congr 2
    rw [Real.coe_toNNReal _ h1.le, Real.coe_toNNReal _ h2.le, hadd]
    field_simp
    ring
  · -- One of the two variances on the left is `0`, and then one of those on the right.
    have hl : θ * (t - r) ≤ 0 ∨ θ * (b - t) ≤ 0 := by
      simpa only [not_and_or, not_lt] using h
    have hr : θ * (b - r) ≤ 0 ∨ θ * ((t - r) * (b - t) / (b - r)) ≤ 0 := by
      refine (le_or_gt (θ * (b - r)) 0).imp_right fun h3 ↦ ?_
      rw [hvar]
      refine div_nonpos_of_nonpos_of_nonneg ?_ h3.le
      rcases hl with h1 | h2
      · exact mul_nonpos_of_nonpos_of_nonneg h1 (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h2
    rcases hl with hl | hl <;> rcases hr with hr | hr <;> simp [Real.toNNReal_of_nonpos, hl, hr]

/-- The square of a Gaussian density is a multiple of the density of half the variance:
`p_v(a, x)² = (2 √(π v))⁻¹ p_{v/2}(a, x)`. For `v = 0` both sides are `0`. -/
theorem sq_gaussianPDFReal (a x : ℝ) (v : ℝ≥0) :
    gaussianPDFReal a v x ^ 2 = (2 * √(π * v))⁻¹ * gaussianPDFReal a (v / 2) x := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hmean : ((v : ℝ) * a + v * a) / (v + v) = a := by field_simp
  have hvar : v * v / (v + v) = v / 2 := by field_simp; norm_num
  have hsqrt : √(2 * π * ((v + v : ℝ≥0) : ℝ)) = 2 * √(π * v) := by
    rw [show 2 * π * ((v + v : ℝ≥0) : ℝ) = 2 ^ 2 * (π * v) by push_cast; ring, Real.sqrt_sq_mul,
      abs_two]
  calc gaussianPDFReal a v x ^ 2 = gaussianPDFReal a v x * gaussianPDFReal x v a := by
        rw [sq, gaussianPDFReal_comm x v a]
    _ = _ := by
        rw [gaussianPDFReal_mul_gaussianPDFReal, gaussianPDFReal_self, hmean, hvar, hsqrt]

/-- **Completing the square for Gaussian laws.** For `w ≠ 0`, the Gaussian law `N(m, v)` with
density `x ↦ p_w(x, y) / p_{v+w}(m, y)` is `N((w m + v y) / (v + w), v w / (v + w))`, where
`p_t(x, y)` is `gaussianPDFReal x t y`. This is the law of a Gaussian variable `X` of law `N(m, v)`
given that `X + Z = y`, for an independent `Z` of law `N(0, w)`. The variance `v = 0` is included:
both sides are the Dirac law at `m`. -/
theorem withDensity_gaussianPDFReal_div_gaussianReal (m y : ℝ) (v : ℝ≥0) {w : ℝ≥0} (hw : w ≠ 0) :
    (gaussianReal m v).withDensity
        (fun x ↦ ENNReal.ofReal (gaussianPDFReal x w y / gaussianPDFReal m (v + w) y)) =
      gaussianReal ((w * m + v * y) / (v + w)) (v * w / (v + w)) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have h : gaussianPDFReal m w y ≠ 0 := (gaussianPDFReal_pos m w y hw).ne'
    have hd : (fun x ↦ ENNReal.ofReal (gaussianPDFReal x w y / gaussianPDFReal m (0 + w) y))
        =ᵐ[Measure.dirac m] 1 := by
      rw [ae_dirac_eq, Filter.EventuallyEq, Filter.eventually_pure]
      simp [h]
    rw [gaussianReal_zero_var, withDensity_congr_ae hd, withDensity_one]
    simp [hw]
  have hu : v * w / (v + w) ≠ 0 := by positivity
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hu,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [mul_div_assoc', div_eq_iff (gaussianPDFReal_pos _ _ _ (by positivity)).ne']
  rw [gaussianPDFReal_mul_gaussianPDFReal, mul_comm]

end TauCeti.Probability
