/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Probability.Distributions.Steinhaus.PhaseLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.RingTheory.Binomial

/-!
# Affine functions of one uniform phase

For a uniform phase `z` (`TauCeti.Probability.phaseLaw`) and vectors `x`, `y` of a complex
normed space, the dilation `x + z • y ↦ x + ρ z • y` is contractive from `Lᵖ` to `L^q`,
`0 < p < q`, exactly when `ρ ^ 2 * q ≤ p`. This file proves that the condition is necessary.

On the complex line through a unit vector the affine function `1 + t z` has moments
`𝔼 |1 + t z| ^ p = 1 + p ^ 2 / 4 * t ^ 2 + O(t ^ 3)`
(`TauCeti.Probability.isBigO_integral_norm_one_add_mul_rpow_phaseLaw_sub`), so its `Lᵖ` norm is
`1 + p / 4 * t ^ 2 + o(t ^ 2)` (`TauCeti.Probability.isLittleO_eLpNorm_one_add_mul_phaseLaw_sub`).
Comparing these expansions at `ρ t` and `t` for small `t` gives the threshold
`TauCeti.Probability.sq_mul_le_of_eLpNorm_add_mul_smul_phaseLaw_le`.

The moment expansion comes from `|1 + t z| ^ 2 = 1 + u` with `u = 2 t Re z + t ^ 2`, the
binomial expansion of `(1 + u) ^ (p / 2)` to second order, and the moments
`𝔼 Re z = 0` and `𝔼 (Re z) ^ 2 = 1 / 2`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Corollary 6.6.4 and Theorem 6.6.5, pp. 50–51.
-/

public section

open Asymptotics Filter MeasureTheory Topology

namespace TauCeti.Probability

/-- On the unit circle, `|1 + t z| ^ 2 = 1 + (2 t Re z + t ^ 2)`. -/
private lemma norm_one_add_mul_sq {z : ℂ} (hz : ‖z‖ = 1) (t : ℝ) :
    ‖1 + (t : ℂ) * z‖ ^ 2 = 1 + (2 * t * z.re + t ^ 2) := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
    zero_add]
  linear_combination t ^ 2 * h1

/-- A quadratic polynomial in the real part of a uniform phase is integrable. -/
private lemma integrable_add_mul_re_add_mul_re_sq_phaseLaw (α β γ : ℝ) :
    Integrable (fun z : ℂ ↦ α + β * z.re + γ * z.re ^ 2) phaseLaw := by
  have hre := Integrable.of_bound (f := fun z ↦ z.re) (by fun_prop) 1
    (ae_norm_eq_one_phaseLaw.mono fun z hz ↦ hz ▸ Complex.abs_re_le_norm z)
  have hre2 := Integrable.of_bound (f := fun z ↦ z.re ^ 2) (by fun_prop) 1
    (ae_norm_eq_one_phaseLaw.mono fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_pow, ← one_pow 2]
      exact pow_le_pow_left₀ (abs_nonneg _) (hz ▸ Complex.abs_re_le_norm z) 2)
  exact ((integrable_const α).add (hre.const_mul β)).add (hre2.const_mul γ)

/-- The mean of a quadratic polynomial in the real part of a uniform phase. -/
private lemma integral_add_mul_re_add_mul_re_sq_phaseLaw (α β γ : ℝ) :
    ∫ z, (α + β * z.re + γ * z.re ^ 2) ∂phaseLaw = α + γ / 2 := by
  have hre := integrable_add_mul_re_add_mul_re_sq_phaseLaw 0 1 0
  have hre2 := integrable_add_mul_re_add_mul_re_sq_phaseLaw 0 0 1
  simp only [zero_add, one_mul, zero_mul, add_zero] at hre hre2
  have hlin : Integrable (fun z : ℂ ↦ α + β * z.re) phaseLaw :=
    (integrable_const α).add (hre.const_mul β)
  rw [integral_add hlin (hre2.const_mul γ),
    integral_add (integrable_const α) (hre.const_mul β), integral_const_mul,
    integral_const_mul, integral_re_phaseLaw, integral_re_sq_phaseLaw]
  simp
  ring

/-- Pointwise second-order Taylor bound on the unit circle. With `u = 2 t Re z + t ^ 2`, the
quadratic Taylor polynomial `1 + (p / 2) u + p (p - 2) / 8 u ^ 2` of
`|1 + t z| ^ p = (1 + u) ^ (p / 2)` is written as a polynomial in `Re z`. -/
private lemma exists_abs_norm_one_add_mul_rpow_sub_le (p : ℝ) :
    ∃ C δ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ z : ℂ, ‖z‖ = 1 →
      |‖1 + (t : ℂ) * z‖ ^ p - ((1 + p / 2 * t ^ 2 + p * (p - 2) / 8 * t ^ 4) +
        (p * t + p * (p - 2) / 2 * t ^ 3) * z.re + (p * (p - 2) / 2 * t ^ 2) * z.re ^ 2)| ≤
        C * |t| ^ 3 := by
  obtain ⟨A, ε, hε, hA⟩ := exists_abs_one_add_rpow_sub_sum_le (p / 2) 3
  refine ⟨27 * |A|, min 1 (ε / 3), lt_min one_pos (div_pos hε three_pos), fun t ht z hz ↦ ?_⟩
  rw [lt_min_iff] at ht
  have hre : |z.re| ≤ 1 := hz ▸ Complex.abs_re_le_norm z
  set u := 2 * t * z.re + t ^ 2 with hu
  have hu3 : |u| ≤ 3 * |t| := by
    have h₁ : |2 * t * z.re| ≤ 2 * |t| := by
      rw [abs_mul, abs_mul, abs_two]
      nlinarith [abs_nonneg t, abs_nonneg z.re]
    have h₂ : |t ^ 2| ≤ |t| := by
      rw [abs_pow]
      nlinarith [abs_nonneg t, ht.1]
    linarith [abs_add_le (2 * t * z.re) (t ^ 2)]
  have hpow : ‖1 + (t : ℂ) * z‖ ^ p = (1 + u) ^ (p / 2) := by
    rw [← norm_one_add_mul_sq hz, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num [mul_div_cancel₀]
  have hsum : (1 + p / 2 * t ^ 2 + p * (p - 2) / 8 * t ^ 4) +
      (p * t + p * (p - 2) / 2 * t ^ 3) * z.re + (p * (p - 2) / 2 * t ^ 2) * z.re ^ 2 =
      ∑ k ∈ Finset.range 3, Ring.choose (p / 2) k * u ^ k := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Ring.choose_zero_right, Ring.choose_one_right, TauCeti.Ring.choose_two_right, hu]
    ring
  rw [hpow, hsum]
  calc _ ≤ A * |u| ^ 3 := hA u (by linarith)
    _ ≤ |A| * (3 * |t|) ^ 3 := by gcongr; exact le_abs_self A
    _ = 27 * |A| * |t| ^ 3 := by ring

/-- **Second-order expansion of the moments of an affine function of a uniform phase.** For
every real exponent `p`, `𝔼 |1 + t z| ^ p = 1 + p ^ 2 / 4 * t ^ 2 + O(t ^ 3)` as `t → 0`. -/
theorem isBigO_integral_norm_one_add_mul_rpow_phaseLaw_sub (p : ℝ) :
    (fun t : ℝ ↦ ∫ z, ‖1 + (t : ℂ) * z‖ ^ p ∂phaseLaw - (1 + p ^ 2 / 4 * t ^ 2)) =O[𝓝 0]
      fun t ↦ t ^ 3 := by
  obtain ⟨C, δ, hδ, hC⟩ := exists_abs_norm_one_add_mul_rpow_sub_le p
  refine IsBigO.of_bound (C + |p * (p - 2) / 8|) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos hδ)] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_min_iff] at ht
  -- Split the moment into the mean of the Taylor polynomial `g` and the remainder `R`.
  set g : ℂ → ℝ := fun z ↦ (1 + p / 2 * t ^ 2 + p * (p - 2) / 8 * t ^ 4) +
    (p * t + p * (p - 2) / 2 * t ^ 3) * z.re + (p * (p - 2) / 2 * t ^ 2) * z.re ^ 2 with hg
  set R := ∫ z, (‖1 + (t : ℂ) * z‖ ^ p - g z) ∂phaseLaw with hR
  have hrem (z : ℂ) (hz : ‖z‖ = 1) : ‖‖1 + (t : ℂ) * z‖ ^ p - g z‖ ≤ C * |t| ^ 3 :=
    (Real.norm_eq_abs _).trans_le (hC t ht.2 z hz)
  have hRle : |R| ≤ C * |t| ^ 3 := by
    simpa [probReal_univ] using
      norm_integral_le_of_norm_le_const (ae_norm_eq_one_phaseLaw.mono hrem)
  have hint : ∫ z, ‖1 + (t : ℂ) * z‖ ^ p ∂phaseLaw = ∫ z, g z ∂phaseLaw + R := by
    rw [hR, ← integral_add (integrable_add_mul_re_add_mul_re_sq_phaseLaw _ _ _)
      (.of_bound (by fun_prop) _ (ae_norm_eq_one_phaseLaw.mono hrem))]
    exact integral_congr_ae (.of_forall fun z ↦ (add_sub_cancel _ _).symm)
  have h43 : |t| ^ 4 ≤ |t| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg t) 3, ht.1]
  rw [hint, hg, integral_add_mul_re_add_mul_re_sq_phaseLaw, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_pow]
  calc _ = |p * (p - 2) / 8 * t ^ 4 + R| := by ring_nf
    _ ≤ |p * (p - 2) / 8| * |t| ^ 4 + C * |t| ^ 3 := by
      rw [← abs_pow, ← abs_mul]
      exact (abs_add_le _ _).trans (add_le_add le_rfl hRle)
    _ ≤ |p * (p - 2) / 8| * |t| ^ 3 + C * |t| ^ 3 := by gcongr
    _ = (C + |p * (p - 2) / 8|) * |t| ^ 3 := by ring

/-- The affine function `1 + t z` of a uniform phase is in every `Lᵖ`. -/
private lemma memLp_one_add_mul_phaseLaw (t : ℝ) (p : ENNReal) :
    MemLp (fun z : ℂ ↦ 1 + (t : ℂ) * z) p phaseLaw :=
  .of_bound (by fun_prop) (1 + |t|) (ae_norm_eq_one_phaseLaw.mono fun z hz ↦ by
    calc ‖1 + (t : ℂ) * z‖ ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * z‖ := norm_add_le _ _
      _ = 1 + |t| := by rw [norm_mul, hz, Complex.norm_real, Real.norm_eq_abs]; simp)

/-- **Second-order expansion of the `Lᵖ` norm of an affine function of a uniform phase.** For
`0 < p`, the `Lᵖ` norm of `1 + t z` is `1 + p / 4 * t ^ 2 + o(t ^ 2)` as `t → 0`. For `p < 1`
this is the `Lᵖ` quasinorm. -/
theorem isLittleO_eLpNorm_one_add_mul_phaseLaw_sub {p : ℝ} (hp : 0 < p) :
    (fun t : ℝ ↦ (eLpNorm (fun z : ℂ ↦ 1 + (t : ℂ) * z) (ENNReal.ofReal p) phaseLaw).toReal -
      (1 + p / 4 * t ^ 2)) =o[𝓝 0] fun t ↦ t ^ 2 := by
  set F : ℝ → ℝ := fun t ↦ ∫ z, ‖1 + (t : ℂ) * z‖ ^ p ∂phaseLaw with hF_def
  have hF := isBigO_integral_norm_one_add_mul_rpow_phaseLaw_sub p
  have h32 : (fun t : ℝ ↦ t ^ 3) =o[𝓝 0] fun t ↦ t ^ 2 := isLittleO_pow_pow (by norm_num)
  -- `w = F - 1` is `O(t ^ 2)` and tends to zero.
  have hw : (fun t ↦ F t - 1) =O[𝓝 0] fun t ↦ t ^ 2 :=
    ((hF.trans h32.isBigO).add ((isBigO_refl (fun t : ℝ ↦ t ^ 2) _).const_mul_left
      (p ^ 2 / 4))).congr_left fun t ↦ by ring
  have hw₀ : Tendsto (fun t ↦ F t - 1) (𝓝 0) (𝓝 0) :=
    hw.trans_tendsto (by simpa using (continuous_pow 2).tendsto (0 : ℝ))
  -- The `p`-th root `(1 + w) ^ p⁻¹` has derivative `p⁻¹` at `w = 0`.
  have hderiv : HasDerivAt (fun w : ℝ ↦ (1 + w) ^ p⁻¹) p⁻¹ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := p⁻¹) (by simp)
  have hroot : (fun t ↦ (1 + (F t - 1)) ^ p⁻¹ - 1 - (F t - 1) * p⁻¹) =o[𝓝 0]
      fun t ↦ t ^ 2 :=
    ((hderiv.isLittleO.comp_tendsto hw₀).trans_isBigO
      (hw.congr_left fun t ↦ by simp)).congr_left fun t ↦ by simp [smul_eq_mul]
  refine (hroot.add ((hF.trans_isLittleO h32).const_mul_left p⁻¹)).congr_left fun t ↦ ?_
  rw [(memLp_one_add_mul_phaseLaw t _).eLpNorm_eq_integral_rpow_norm (by simpa using hp)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hp.le]
  simp only [add_sub_cancel, hF_def]
  field_simp
  ring

/-- **Necessity of the affine phase threshold.** If, on a complex seminormed space with a vector
of nonzero seminorm (for instance a nonzero normed space), the
dilation `x + z • y ↦ x + ρ z • y` of affine functions of a uniform phase `z` does not increase
norms from `Lᵖ` to `L^q`, `0 < p`, then `ρ ^ 2 * q ≤ p`. -/
theorem sq_mul_le_of_eLpNorm_add_mul_smul_phaseLaw_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] [NontrivialTopology E] {p q ρ : ℝ} (hp : 0 < p)
    (h : ∀ x y : E, eLpNorm (fun z : ℂ ↦ x + ((ρ : ℂ) * z) • y) (ENNReal.ofReal q) phaseLaw ≤
      eLpNorm (fun z : ℂ ↦ x + z • y) (ENNReal.ofReal p) phaseLaw) :
    ρ ^ 2 * q ≤ p := by
  rcases le_or_gt q 0 with hq | hq
  · nlinarith [sq_nonneg ρ]
  -- Test `x = v` and `y = t • v` for a unit vector `v`: both sides are norms of `1 + s z`.
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have hline (s r : ℝ) (z : ℂ) :
      ‖v + ((s : ℂ) * z) • ((r : ℂ) • v)‖ = ‖1 + ((s * r : ℝ) : ℂ) * z‖ := by
    have hvec : v + ((s : ℂ) * z) • ((r : ℂ) • v) = (1 + ((s * r : ℝ) : ℂ) * z) • v := by
      rw [smul_smul, add_smul, one_smul]
      congr 2
      push_cast
      ring
    rw [hvec, norm_smul, hv, mul_one]
  have hle (t : ℝ) :
      (eLpNorm (fun z : ℂ ↦ 1 + ((ρ * t : ℝ) : ℂ) * z) (ENNReal.ofReal q) phaseLaw).toReal ≤
        (eLpNorm (fun z : ℂ ↦ 1 + (t : ℂ) * z) (ENNReal.ofReal p) phaseLaw).toReal := by
    have hL : eLpNorm (fun z : ℂ ↦ v + ((ρ : ℂ) * z) • ((t : ℂ) • v)) (ENNReal.ofReal q)
        phaseLaw = eLpNorm (fun z : ℂ ↦ 1 + ((ρ * t : ℝ) : ℂ) * z) (ENNReal.ofReal q) phaseLaw :=
      eLpNorm_congr_eNorm_ae (by fun_prop) (by fun_prop)
        (.of_forall fun z ↦ eNorm_eq_iff_norm_eq.2 (hline ρ t z))
    have hR : eLpNorm (fun z : ℂ ↦ v + z • ((t : ℂ) • v)) (ENNReal.ofReal p) phaseLaw =
        eLpNorm (fun z : ℂ ↦ 1 + (t : ℂ) * z) (ENNReal.ofReal p) phaseLaw :=
      eLpNorm_congr_eNorm_ae (by fun_prop) (by fun_prop)
        (.of_forall fun z ↦ eNorm_eq_iff_norm_eq.2 (by simpa using hline 1 t z))
    have hvt := h v ((t : ℂ) • v)
    rw [hL, hR] at hvt
    exact ENNReal.toReal_mono (memLp_one_add_mul_phaseLaw _ _).eLpNorm_ne_top hvt
  -- Otherwise the second-order expansions at `ρ t` and `t` contradict `hle` for small `t ≠ 0`.
  by_contra! hlt
  set c := (ρ ^ 2 * q - p) / 8 with hc
  have hc₀ : 0 < c := by linarith
  have hρt : Tendsto (fun t : ℝ ↦ ρ * t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul ρ).tendsto (0 : ℝ)
  have he := (((isLittleO_eLpNorm_one_add_mul_phaseLaw_sub hq).comp_tendsto hρt).trans_isBigO
    (((isBigO_refl (fun t : ℝ ↦ t ^ 2) _).const_mul_left (ρ ^ 2)).congr_left
      fun t ↦ by simp [mul_pow])).sub (isLittleO_eLpNorm_one_add_mul_phaseLaw_sub hp)
  obtain ⟨t, ht, ht₀⟩ := ((he.def hc₀).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : {t : ℝ | t ≠ 0} ∈ 𝓝[≠] 0)).exists
  have hct : 0 < c * t ^ 2 := mul_pos hc₀ (pow_pos (abs_pos.2 ht₀) 2 |>.trans_eq (sq_abs t))
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow, sq_abs] at ht
  have := (abs_le.1 ht).1
  nlinarith [hle t]

end TauCeti.Probability
