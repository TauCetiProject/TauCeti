/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Distributions.Gaussian.Real
/-!
# Density API for the real Gaussian distribution

This file connects nondegenerate real Gaussian laws to `HasPDF` and identifies `pdf` at every
variance, including the singular zero-variance boundary. It also computes the logarithm of the
density and, for a nonzero variance, writes the real mass of a set as the integral of the density
over it (`measureReal_gaussianReal_eq_setIntegral`), and shows that a weighted geometric mean of
two Gaussian densities of a common variance is a multiple of a Gaussian density
(`gaussianPDFReal_rpow_mul_rpow_one_sub`, `gaussianPDF_rpow_mul_rpow_one_sub`), as is the geometric
mean of two Gaussian densities of arbitrary variances (`sqrt_gaussianPDFReal_mul_gaussianPDFReal`).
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

/-- **The bridge marginal as a weighted Brownian marginal.** For `0 ≤ a < 1`, the Gaussian law
`N(0, a)` with density `x ↦ p_{1-a}(x, 0) / p_1(0, 0)` is `N(0, a (1 - a))`: the law at time `a`
of Brownian motion conditioned on `B 1 = 0`. Here `p_t(x, y)` is `gaussianPDFReal x t y`. -/
theorem withDensity_gaussianReal_eq_gaussianReal_mul_one_sub {a : ℝ} (ha₀ : 0 ≤ a)
    (ha₁ : a < 1) :
    (gaussianReal 0 a.toNNReal).withDensity
        (fun x ↦ ENNReal.ofReal (gaussianPDFReal x (1 - a).toNNReal 0 / gaussianPDFReal 0 1 0)) =
      gaussianReal 0 (a * (1 - a)).toNNReal := by
  have h1 : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos _ _ _ one_ne_zero
  rcases ha₀.eq_or_lt with rfl | ha
  · simp only [Real.toNNReal_zero, zero_mul, gaussianReal_zero_var, sub_zero, Real.toNNReal_one]
    rw [withDensity_congr_ae (g := 1) ?_, withDensity_one]
    rw [Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure]
    simp [h1.ne']
  have hv : a.toNNReal ≠ 0 := by simpa using ha
  have hu : (a * (1 - a)).toNNReal ≠ 0 := by simpa using mul_pos ha (sub_pos.2 ha₁)
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hu,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  have hb : 0 < 1 - a := sub_pos.2 ha₁
  simp only [gaussianPDFReal, Real.coe_toNNReal _ ha₀, Real.coe_toNNReal _ hb.le,
    Real.coe_toNNReal _ (mul_pos ha hb).le, NNReal.coe_one, sub_zero, zero_sub, sub_self, neg_sq]
  have he : Real.exp (-x ^ 2 / (2 * a)) * Real.exp (-x ^ 2 / (2 * (1 - a))) =
      Real.exp (-x ^ 2 / (2 * (a * (1 - a)))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hs : √(2 * Real.pi * a) * √(2 * Real.pi * (1 - a)) =
      √(2 * Real.pi * 1) * √(2 * Real.pi * (a * (1 - a))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    ring_nf
  have hD : √(2 * Real.pi * (a * (1 - a))) =
      √(2 * Real.pi * a) * √(2 * Real.pi * (1 - a)) / √(2 * Real.pi * 1) := by
    rw [hs]
    field_simp
  rw [← he, hD]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  field_simp

end TauCeti.Probability
