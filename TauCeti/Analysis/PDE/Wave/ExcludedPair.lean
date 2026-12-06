/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Propagator
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.InnerProductSpace.Projection.NormalDilation
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# The wave Strichartz estimate fails at the excluded pair `(2, ∞)`

The wave-admissible pairs `(q, r)`, `2 / q + (n - 1) / r ≤ (n - 1) / 2`, include in dimension
`n = 3` the boundary pair `(2, ∞)`, which is excluded from the Strichartz estimates. This file
proves that the estimate it would give fails, even on a bounded time interval and for the
scaling-critical data: in dimension `n ≥ 3` there is no constant `C` with

`‖D⁻¹ sin(tD) g‖_{L²([0, 1]; L^∞)} ≤ C ‖g‖_{L²}`

for all `g ∈ L²`, where `D = √(-Δ)` and `D⁻¹ sin(tD) g` (`TauCeti.waveSinPropagator`) solves the
wave equation with data `u(0) = 0`, `∂ₜu(0) = g`
(`TauCeti.not_exists_lintegral_eLpNorm_waveSinPropagator_sq_le`). For `n = 3` the data space
`L²` is `\dot H^{s - 1}` with the scaling-critical regularity `s = n / 2 - n / r - 1 / q = 1`, so
this is the failure of the `L²_t L^∞_x` estimate with data in `\dot H¹ × L²`. The dual form fails
as well: no constant `C` bounds `‖∫₀¹ D⁻¹ sin(sD) F(s) ds‖_{L²}` by `C ‖F‖_{L²([0, 1]; L¹)}` for all
continuous `F : ℝ → L²` (`TauCeti.not_exists_enorm_setIntegral_waveSinPropagator_le`).

Both statements concern the Sobolev form of the estimate, with data in `L²`. The Besov form with
data in `\dot B⁰_{2,1}`, which is how the estimates at `r = ∞` are stated in
`TauCeti.Analysis.PDE.Wave.TimeExponentTwo` for `n ≥ 4`, is not addressed here.

## The argument

Test the dual estimate on a profile moving at unit speed along a unit vector `v`,
`F(s) = g(· - s v)`, whose `L¹` norm does not depend on `s`. On the Fourier side the dual integral
is multiplication of `𝓕g` by

`A(ξ) = ∫₀¹ sin(2π s ‖ξ‖) / (2π ‖ξ‖) · e^{-2πis⟪v, ξ⟫} ds`,

so its `L²` norm is at least `‖A · 𝓕g‖_{L²}`: pair it with the function whose Fourier transform is
`A · 𝓕g` and use Plancherel and Fubini. Near the ray through `v`, in the paraboloid
`‖ξ - ⟪v, ξ⟫ v‖² ≤ ⟪v, ξ⟫ / 8`, the frequency `‖ξ‖` exceeds `⟪v, ξ⟫` by at most `1 / 16`, so one
exponential in the sine stays in phase with the transport and `|A(ξ)| ≥ 1 / (8π ‖ξ‖)`. The slab
`l ≤ ⟪v, ξ⟫ ≤ 2l` of the paraboloid is the image of the slab at `l = 1` under the dilation
`ξ ↦ l ⟪v, ξ⟫ v + √l (ξ - ⟪v, ξ⟫ v)`, so it has volume of order `l ^ ((n + 1) / 2) ≥ l²`, and each
of the disjoint slabs at `l = 4, 4², 4³, …` contributes a fixed amount to `∫ |A|²`, which is
therefore infinite. For the Gaussians `g_c(x) = exp(-c ‖x‖²)` the ratio
`|𝓕g_c(ξ)|² / ‖g_c‖²_{L¹} = exp(-2π² ‖ξ‖² / c)` increases to `1` as `c → ∞`, so a dual estimate
with constant `C` would bound `∫ |A|²` by `C²` (monotone convergence). The homogeneous estimate
implies the dual one for such profiles, by pairing the dual integral with itself.

## References

* S. Klainerman and M. Machedon, *Space-time estimates for null forms and the local existence
  theorem*, Comm. Pure Appl. Math. 46 (1993), 1221–1268 (the failure of the `L²_t L^∞_x` estimate
  in dimension three).
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3.
-/

public section

noncomputable section

open scoped FourierTransform ENNReal NNReal ComplexInnerProductSpace RealInnerProductSpace
open MeasureTheory Filter Real Set Module

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Fourier symbol of the dual operator `G ↦ ∫₀¹ D⁻¹ sin(sD) G(s) ds` tested on a profile moving
along `v` at unit speed. -/
private def dualSymbol (v ξ : E) : ℂ :=
  ∫ s in (0 : ℝ)..1, waveSinSymbol s ξ * (𝐞 (-(s * ⟪v, ξ⟫)) : ℂ)

private theorem continuous_dualSymbol (v : E) : Continuous (dualSymbol v) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  have h := (continuous_waveSinSymbol_uncurry (E := E)).comp continuous_swap
  have he : Continuous fun p : E × ℝ ↦ (𝐞 (-(p.2 * ⟪v, p.1⟫)) : ℂ) :=
    continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop))
  exact h.mul he

private theorem norm_dualSymbol_le (v ξ : E) : ‖dualSymbol v ξ‖ ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
    (f := fun s : ℝ ↦ waveSinSymbol s ξ * (𝐞 (-(s * ⟪v, ξ⟫)) : ℂ)) fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      rw [norm_mul, Circle.norm_coe, mul_one]
      exact (norm_waveSinSymbol_le s ξ).trans (by rw [abs_of_pos hs.1]; exact hs.2)
  simpa [dualSymbol] using h

/-- `sin(sω) e^{-2πisτ} = (i / 2)(e^{-is(ω + 2πτ)} - e^{is(ω - 2πτ)})`. -/
private theorem sin_mul_exp_eq (ω τ s : ℝ) :
    (Real.sin (s * ω) : ℂ) * Complex.exp (↑(2 * π * -(s * τ)) * Complex.I) =
      Complex.I / 2 * (Complex.exp ((-(((ω + 2 * π * τ : ℝ) : ℂ) * Complex.I)) * s) -
        Complex.exp ((((ω - 2 * π * τ : ℝ) : ℂ) * Complex.I) * s)) := by
  have h₁ : Complex.exp ((-(((ω + 2 * π * τ : ℝ) : ℂ) * Complex.I)) * s) =
      Complex.exp (-(↑(s * ω)) * Complex.I) * Complex.exp (↑(2 * π * -(s * τ)) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h₂ : Complex.exp ((((ω - 2 * π * τ : ℝ) : ℂ) * Complex.I) * s) =
      Complex.exp (↑(s * ω) * Complex.I) * Complex.exp (↑(2 * π * -(s * τ)) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h₁, h₂, Complex.ofReal_sin, Complex.sin]
  ring

/-- **The scalar estimate at resonance.** If the frequency `ω` and the transport frequency `2πτ`
differ by at most `π / 8` while `ω + 2πτ ≥ 16π`, then
`‖∫₀¹ sin(sω) e^{-2πisτ} ds‖ ≥ 1 / 4`: the exponential `e^{is(ω - 2πτ)}` hardly rotates on
`[0, 1]`, while `e^{-is(ω + 2πτ)}` oscillates and averages out. -/
private theorem quarter_le_norm_integral_sin_mul_exp {ω τ : ℝ} (ha : |ω - 2 * π * τ| ≤ π / 8)
    (hb : 16 * π ≤ ω + 2 * π * τ) :
    1 / 4 ≤ ‖∫ s in (0 : ℝ)..1,
      (Real.sin (s * ω) : ℂ) * Complex.exp (↑(2 * π * -(s * τ)) * Complex.I)‖ := by
  set a := ω - 2 * π * τ
  set b := ω + 2 * π * τ
  have hb0 : 0 < b := by nlinarith [pi_pos]
  simp_rw [sin_mul_exp_eq ω τ]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), norm_mul, norm_div, Complex.norm_I,
    Complex.norm_two, norm_sub_rev]
  -- `‖∫₀¹ e^{-ibs} ds‖ ≤ 2 / b`, from the explicit integral.
  have hJ : ‖∫ s in (0 : ℝ)..1, Complex.exp ((-(b * Complex.I)) * s)‖ ≤ 2 / b := by
    have hc : -((b : ℂ) * Complex.I) ≠ 0 :=
      neg_ne_zero.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 hb0.ne') Complex.I_ne_zero)
    rw [integral_exp_mul_complex hc, norm_div, Complex.ofReal_one, mul_one, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hb0.le]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, norm_one]
    norm_num
  have hJ' : 2 / b ≤ 1 / 24 := by
    rw [div_le_div_iff₀ hb0 (by norm_num)]; nlinarith [pi_gt_three]
  -- `‖∫₀¹ e^{ias} ds - 1‖ ≤ |a|`, since `|e^{ias} - 1| ≤ |as|`.
  have h1 : ‖(∫ s in (0 : ℝ)..1, Complex.exp ((a * Complex.I) * s)) - 1‖ ≤ |a| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := |a|)
      (f := fun s : ℝ ↦ Complex.exp ((a * Complex.I) * s) - 1) fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs
        have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a * s)
        rw [show Complex.I * ((a * s : ℝ) : ℂ) = (a * Complex.I) * s by push_cast; ring,
          Real.norm_eq_abs, abs_mul, abs_of_pos hs.1] at h
        exact h.trans (mul_le_of_le_one_right (abs_nonneg a) hs.2)
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const] at h
    simpa using h
  have h2 := norm_sub_norm_le (1 : ℂ) (∫ s in (0 : ℝ)..1, Complex.exp ((a * Complex.I) * s))
  rw [norm_one, norm_sub_rev] at h2
  have h3 := norm_sub_norm_le (∫ s in (0 : ℝ)..1, Complex.exp ((a * Complex.I) * s))
    (∫ s in (0 : ℝ)..1, Complex.exp ((-(b * Complex.I)) * s))
  nlinarith [pi_lt_d2]

/-- **The dual symbol at resonance.** Near the ray through a unit vector `v`, in the paraboloid
`‖ξ - ⟪v, ξ⟫ v‖² ≤ ⟪v, ξ⟫ / 8` with `⟪v, ξ⟫ ≥ 4`, the frequency `‖ξ‖` exceeds the transport
frequency `⟪v, ξ⟫` by at most `1 / 16`, so one of the two exponentials in `sin(2π s ‖ξ‖)` stays in
phase with the transport and the symbol is at least `1 / (8π ‖ξ‖)`. -/
private theorem inv_le_norm_dualSymbol {v ξ : E} (hv : ‖v‖ = 1) (hτ : 4 ≤ ⟪v, ξ⟫)
    (hη : ‖ξ - ⟪v, ξ⟫ • v‖ ^ 2 ≤ ⟪v, ξ⟫ / 8) : (8 * π * ‖ξ‖)⁻¹ ≤ ‖dualSymbol v ξ‖ := by
  have hnorm : ‖ξ‖ ^ 2 = ⟪v, ξ⟫ ^ 2 + ‖ξ - ⟪v, ξ⟫ • v‖ ^ 2 := by
    rw [Submodule.norm_sq_eq_add_norm_sq_starProjection ξ (ℝ ∙ v),
      Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ hv,
      norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
  set τ := ⟪v, ξ⟫ with hτdef
  have hξτ : τ ≤ ‖ξ‖ := by simpa [hv] using real_inner_le_norm v ξ
  have hgap : ‖ξ‖ - τ ≤ 1 / 16 := by nlinarith
  set ω := 2 * π * ‖ξ‖ with hω
  have hξ : 0 < ‖ξ‖ := by linarith
  have hω0 : 0 < ω := by positivity
  -- The symbol is `sin(sω) / ω`.
  have hW (s : ℝ) : waveSinSymbol s ξ = (ω : ℂ)⁻¹ * Real.sin (s * ω) := by
    have h := sqrtNegLaplacianSymbol_mul_waveSinSymbol s ξ
    rw [sqrtNegLaplacianSymbol_apply, ← hω] at h
    rw [← h, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hω0.ne'), one_mul]
  have hI := quarter_le_norm_integral_sin_mul_exp (ω := ω) (τ := τ)
    (by rw [abs_of_nonneg (by nlinarith [pi_pos])]; nlinarith [pi_pos, hgap])
    (by nlinarith [pi_pos])
  rw [dualSymbol, ← hτdef]
  simp_rw [hW, Real.fourierChar_apply, mul_assoc ((ω : ℂ)⁻¹)]
  rw [intervalIntegral.integral_const_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hω0.le]
  calc (8 * π * ‖ξ‖)⁻¹ = ω⁻¹ * (1 / 4) := by rw [hω]; field_simp; ring
    _ ≤ _ := by gcongr

/-! ### The dual symbol is not square integrable -/

/-- The slab `l ≤ ⟪v, ξ⟫ ≤ 2l` of the paraboloid `‖ξ - ⟪v, ξ⟫ v‖² ≤ ⟪v, ξ⟫ / 8`. -/
private def paraboloidSlab (v : E) (l : ℝ) : Set E :=
  {ξ | l ≤ ⟪v, ξ⟫ ∧ ⟪v, ξ⟫ ≤ 2 * l ∧ ‖ξ - ⟪v, ξ⟫ • v‖ ^ 2 ≤ ⟪v, ξ⟫ / 8}

private theorem measurableSet_paraboloidSlab [MeasurableSpace E] [OpensMeasurableSpace E]
    (v : E) (l : ℝ) : MeasurableSet (paraboloidSlab v l) := by
  have hτ : Continuous fun ξ : E ↦ ⟪v, ξ⟫ := continuous_const.inner continuous_id
  have hη : Continuous fun ξ : E ↦ ‖ξ - ⟪v, ξ⟫ • v‖ ^ 2 :=
    ((continuous_id.sub (hτ.smul continuous_const)).norm).pow 2
  exact (IsClosed.inter (isClosed_le continuous_const hτ)
    (IsClosed.inter (isClosed_le hτ continuous_const)
      (isClosed_le hη (hτ.div_const 8)))).measurableSet

/-- The anisotropic dilation `ξ ↦ t ⟪v, ξ⟫ v + √t (ξ - ⟪v, ξ⟫ v)`, which maps the paraboloid
`‖ξ - ⟪v, ξ⟫ v‖² ≤ ⟪v, ξ⟫ / 8` to itself. -/
private def paraboloidDilation (v : E) (t : ℝ) : E →L[ℝ] E :=
  √t • (ℝ ∙ v).normalDilation √t

private theorem paraboloidDilation_apply {v : E} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) (ξ : E) :
    paraboloidDilation v t ξ = √t • (ξ - ⟪v, ξ⟫ • v) + (t * ⟪v, ξ⟫) • v := by
  rw [paraboloidDilation, smul_apply, Submodule.normalDilation_apply,
    Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ hv,
    smul_add, smul_smul, smul_smul, Real.mul_self_sqrt ht]

private theorem inner_paraboloidDilation {v : E} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) (ξ : E) :
    ⟪v, paraboloidDilation v t ξ⟫ = t * ⟪v, ξ⟫ := by
  rw [paraboloidDilation_apply hv ht, inner_add_right, inner_smul_right, inner_smul_right,
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv]
  ring

private theorem paraboloidDilation_sub {v : E} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) (ξ : E) :
    paraboloidDilation v t ξ - ⟪v, paraboloidDilation v t ξ⟫ • v = √t • (ξ - ⟪v, ξ⟫ • v) := by
  rw [inner_paraboloidDilation hv ht, paraboloidDilation_apply hv ht, add_sub_cancel_right]

private theorem det_paraboloidDilation {v : E} (hv : ‖v‖ = 1) [FiniteDimensional ℝ E] (t : ℝ) :
    LinearMap.det (paraboloidDilation v t : E →ₗ[ℝ] E) = √t ^ (finrank ℝ E + 1) := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  rw [paraboloidDilation, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    Submodule.det_normalDilation, finrank_span_singleton hv0, pow_one, ← pow_succ]

private theorem preimage_paraboloidDilation {v : E} (hv : ‖v‖ = 1) {l : ℝ} (hl : 0 < l) :
    paraboloidDilation v l⁻¹ ⁻¹' paraboloidSlab v 1 = paraboloidSlab v l := by
  ext ξ
  have hl' : 0 ≤ l⁻¹ := inv_nonneg.2 hl.le
  simp only [mem_preimage, paraboloidSlab, mem_ofPred_eq]
  rw [paraboloidDilation_sub hv hl', inner_paraboloidDilation hv hl', norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hl', ← div_eq_inv_mul, ← div_eq_inv_mul]
  refine and_congr (one_le_div hl) (and_congr ?_ ?_)
  · rw [div_le_iff₀ hl, mul_one]
  · rw [div_div, mul_comm l 8, ← div_div, div_le_div_iff_of_pos_right hl]

section Volume

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The slab `l ≤ ⟪v, ξ⟫ ≤ 2l` of the paraboloid has volume `l ^ ((n + 1) / 2)` times that of the
slab `1 ≤ ⟪v, ξ⟫ ≤ 2`. -/
private theorem volume_paraboloidSlab {v : E} (hv : ‖v‖ = 1) {l : ℝ} (hl : 0 < l) :
    volume (paraboloidSlab v l) =
      ENNReal.ofReal (√l ^ (finrank ℝ E + 1)) * volume (paraboloidSlab v 1) := by
  have hdet := det_paraboloidDilation hv l⁻¹
  rw [← preimage_paraboloidDilation hv hl, ← ContinuousLinearMap.coe_coe,
    Measure.addHaar_preimage_linearMap _ (by rw [hdet]; positivity), hdet, Real.sqrt_inv, inv_pow,
    inv_inv, abs_of_nonneg (by positivity)]

private theorem volume_paraboloidSlab_one_pos {v : E} (hv : ‖v‖ = 1) :
    0 < volume (paraboloidSlab v 1) := by
  refine lt_of_lt_of_le (Metric.measure_ball_pos volume ((3 / 2 : ℝ) • v)
    (by norm_num : (0 : ℝ) < 1 / 10)) (measure_mono fun ξ hξ ↦ ?_)
  rw [Metric.mem_ball, dist_eq_norm] at hξ
  have hτ : |⟪v, ξ⟫ - 3 / 2| < 1 / 10 := by
    have h := abs_real_inner_le_norm v (ξ - (3 / 2 : ℝ) • v)
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one,
      one_mul] at h
    exact h.trans_lt hξ
  have hη : ‖ξ - ⟪v, ξ⟫ • v‖ < 1 / 5 := by
    calc ‖ξ - ⟪v, ξ⟫ • v‖ = ‖(ξ - (3 / 2 : ℝ) • v) + (3 / 2 - ⟪v, ξ⟫) • v‖ := by
          rw [sub_smul]; congr 1; abel
      _ ≤ ‖ξ - (3 / 2 : ℝ) • v‖ + ‖(3 / 2 - ⟪v, ξ⟫) • v‖ := norm_add_le _ _
      _ < 1 / 10 + 1 / 10 := by
          rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_sub_comm]
          exact add_lt_add hξ hτ
      _ = 1 / 5 := by norm_num
  rw [abs_lt] at hτ
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith [norm_nonneg (ξ - ⟪v, ξ⟫ • v)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem le_enorm_dualSymbol_sq {v ξ : E} (hv : ‖v‖ = 1) {l : ℝ} (hl : 4 ≤ l)
    (hξ : ξ ∈ paraboloidSlab v l) :
    ENNReal.ofReal ((24 * π * l)⁻¹ ^ 2) ≤ ‖dualSymbol v ξ‖ₑ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := hξ
  have hA := inv_le_norm_dualSymbol hv (hl.trans h1) h3
  have hnorm : ‖ξ‖ ^ 2 = ⟪v, ξ⟫ ^ 2 + ‖ξ - ⟪v, ξ⟫ • v‖ ^ 2 := by
    rw [Submodule.norm_sq_eq_add_norm_sq_starProjection ξ (ℝ ∙ v),
      Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ hv,
      norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
  have hξl : ‖ξ‖ ≤ 3 * l := by nlinarith [norm_nonneg ξ]
  have hξ0 : 0 < ‖ξ‖ := by
    have := real_inner_le_norm v ξ
    rw [hv, one_mul] at this
    linarith
  have h : (24 * π * l)⁻¹ ≤ ‖dualSymbol v ξ‖ :=
    le_trans (inv_anti₀ (by positivity) (by nlinarith [pi_pos])) hA
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) h 2)

/-- **The dual symbol is not square integrable** when `n ≥ 3`: on the slab `l ≤ ⟪v, ξ⟫ ≤ 2l` of the
paraboloid it is at least `1 / (24π l)`, and the slab has volume of order `l ^ ((n + 1) / 2)`, so
each of the disjoint slabs at `l = 4, 4², 4³, …` contributes at least a fixed amount. -/
private theorem lintegral_enorm_dualSymbol_sq {v : E} (hv : ‖v‖ = 1) (hn : 3 ≤ finrank ℝ E) :
    ∫⁻ ξ, ‖dualSymbol v ξ‖ₑ ^ 2 = ∞ := by
  set S : ℕ → Set E := fun k ↦ paraboloidSlab v (4 ^ (k + 1))
  set c := ENNReal.ofReal ((24 * π)⁻¹ ^ 2) * volume (paraboloidSlab v 1) with hcdef
  have hc : c ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
    (volume_paraboloidSlab_one_pos hv).ne'
  have hS' (l : ℝ) (hl : 4 ≤ l) : c ≤ ∫⁻ ξ in paraboloidSlab v l, ‖dualSymbol v ξ‖ₑ ^ 2 := by
    have hpow : l ^ 2 ≤ √l ^ (finrank ℝ E + 1) := by
      calc l ^ 2 = √l ^ 4 := by
            rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by linarith)]
        _ ≤ √l ^ (finrank ℝ E + 1) :=
            pow_le_pow_right₀ (Real.one_le_sqrt.2 (by linarith)) (by omega)
    calc c ≤ ENNReal.ofReal ((24 * π * l)⁻¹ ^ 2) * volume (paraboloidSlab v l) := by
          rw [volume_paraboloidSlab hv (by linarith), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), hcdef]
          gcongr
          calc (24 * π)⁻¹ ^ 2 = (24 * π * l)⁻¹ ^ 2 * l ^ 2 := by
                field_simp
            _ ≤ _ := by gcongr
      _ = ∫⁻ _ in paraboloidSlab v l, ENNReal.ofReal ((24 * π * l)⁻¹ ^ 2) :=
          (setLIntegral_const _ _).symm
      _ ≤ _ := setLIntegral_mono' (measurableSet_paraboloidSlab v l)
          fun ξ hξ ↦ le_enorm_dualSymbol_sq hv hl hξ
  have hS (k : ℕ) : c ≤ ∫⁻ ξ in S k, ‖dualSymbol v ξ‖ₑ ^ 2 :=
    hS' _ (le_self_pow₀ (by norm_num) (by omega))
  have key (k m : ℕ) (hkm : k < m) : Disjoint (S k) (S m) := by
    rw [Set.disjoint_left]
    rintro ξ ⟨-, h2, -⟩ ⟨h3, -, -⟩
    have : (4 : ℝ) ^ (k + 1) * 4 ≤ 4 ^ (m + 1) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos : (0 : ℝ) < 4 ^ (k + 1) := by positivity
    linarith
  have hdisj : Pairwise (Function.onFun Disjoint S) := fun k m hkm ↦ by
    rcases lt_or_gt_of_ne hkm with h | h
    · exact key k m h
    · exact (key m k h).symm
  refine top_le_iff.1 ?_
  calc ∞ = ∑' _ : ℕ, c := (ENNReal.tsum_const_eq_top_of_ne_zero hc).symm
    _ ≤ ∑' k, ∫⁻ ξ in S k, ‖dualSymbol v ξ‖ₑ ^ 2 := tsum_le_tsum hS
    _ = ∫⁻ ξ in ⋃ k, S k, ‖dualSymbol v ξ‖ₑ ^ 2 :=
        (lintegral_iUnion (fun k ↦ measurableSet_paraboloidSlab v _) hdisj _).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

end Volume

/-! ### Testing the dual operator on a moving profile -/

section Pairing

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem memLp_dualSymbol_smul (v : E) (g : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun ξ ↦ dualSymbol v ξ • (𝓕 g : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume :=
  (Lp.memLp (𝓕 g)).of_le_mul (c := 1)
    ((continuous_dualSymbol v).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
    (.of_forall fun ξ ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (norm_dualSymbol_le v ξ) (norm_nonneg _))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem dualSymbol_eq_setIntegral (v ξ : E) :
    dualSymbol v ξ = ∫ s in Icc (0 : ℝ) 1, waveSinSymbol s ξ * (𝐞 (-(s * ⟪v, ξ⟫)) : ℂ) := by
  rw [dualSymbol, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- **Testing the dual operator on a profile moving at unit speed.** For `g ∈ L²`, the forcing
`G(s) = g(· - s v)` and the `L²` function `k` with Fourier transform `dualSymbol v ξ · 𝓕g(ξ)`, the
pairing of `𝓕⁻¹ k` with `∫₀¹ D⁻¹ sin(sD) G(s) ds` is `⟪k, k⟫`: by Plancherel the pairing at time
`s` is `∫ (D⁻¹ sin(sD)) symbol · e^{-2πis⟪v, ξ⟫} ⟪k ξ, 𝓕g ξ⟫ dξ`, and integrating in `s` first
(Fubini) produces `dualSymbol v ξ`. -/
private theorem inner_fourierInv_setIntegral_waveSinPropagator (v : E)
    (g : Lp ℂ 2 (volume : Measure E)) :
    inner ℂ (𝓕⁻ ((memLp_dualSymbol_smul v g).toLp _) : Lp ℂ 2 (volume : Measure E))
      (∫ s in Icc (0 : ℝ) 1, waveSinPropagator ℂ s (volume.translateLp 2 (-(s • v)) g)) =
      inner ℂ ((memLp_dualSymbol_smul v g).toLp _) ((memLp_dualSymbol_smul v g).toLp _) := by
  set k := (memLp_dualSymbol_smul v g).toLp _
  set F : ℝ → Lp ℂ 2 (volume : Measure E) := fun s ↦ volume.translateLp 2 (-(s • v)) g
  have hFh : (𝓕 (𝓕⁻ k : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) = k :=
    FourierTransform.fourier_fourierInv_eq k
  have hcont : Continuous fun s : ℝ ↦ waveSinPropagator ℂ s (F s) :=
    continuous_waveSinPropagator_uncurry.comp (continuous_id.prodMk
      ((Measure.continuous_translateLp (by norm_num) g).comp
        (continuous_id.smul continuous_const).neg))
  set H : E → ℂ := fun ξ ↦ inner ℂ (k ξ) ((𝓕 g : Lp ℂ 2 (volume : Measure E)) ξ)
  set G : ℝ → E → ℂ := fun s ξ ↦ (waveSinSymbol s ξ * (𝐞 (-(s * ⟪v, ξ⟫)) : ℂ)) * H ξ
  have hpair (s : ℝ) :
      inner ℂ (𝓕⁻ k : Lp ℂ 2 (volume : Measure E)) (waveSinPropagator ℂ s (F s)) =
        ∫ ξ, G s ξ := by
    rw [← Lp.inner_fourier_eq, hFh, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourier_waveSinPropagator s (F s),
      Lp.coeFn_fourier_translateLp (-(s • v)) g] with ξ h₁ h₂
    rw [h₁, h₂, inner_neg_left, real_inner_smul_left, smul_smul, inner_smul_right]
  have hH : Integrable H := L2.integrable_inner k (𝓕 g)
  have hGint : Integrable (Function.uncurry G) ((volume.restrict (Icc (0 : ℝ) 1)).prod volume) := by
    have hb : Integrable (fun p : ℝ × E ↦ |p.1| * ‖H p.2‖)
        ((volume.restrict (Icc (0 : ℝ) 1)).prod volume) :=
      (continuous_abs.integrableOn_Icc (a := 0) (b := 1)).integrable.mul_prod hH.norm
    refine hb.mono' ?_ (.of_forall fun ⟨s, ξ⟩ ↦ ?_)
    · have hm : Continuous fun p : ℝ × E ↦ waveSinSymbol p.1 p.2 * (𝐞 (-(p.1 * ⟪v, p.2⟫)) : ℂ) :=
        continuous_waveSinSymbol_uncurry.mul
          (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop)))
      exact hm.aestronglyMeasurable.mul hH.aestronglyMeasurable.comp_snd
    · simp only [Function.uncurry_apply_pair, G, norm_mul, Circle.norm_coe, mul_one]
      exact mul_le_mul_of_nonneg_right (norm_waveSinSymbol_le s ξ) (norm_nonneg _)
  rw [← integral_inner (hcont.integrableOn_Icc) _]
  simp_rw [hpair]
  rw [integral_integral_swap hGint, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_dualSymbol_smul v g).coeFn_toLp] with ξ hξ
  simp only [G, H]
  rw [integral_mul_const, ← dualSymbol_eq_setIntegral, ← inner_smul_right, ← hξ]

/-- The pairing identity `inner_fourierInv_setIntegral_waveSinPropagator` bounds the integral
`∫₀¹ D⁻¹ sin(sD) g(· - s v) ds` below in `L²` by the function with Fourier transform
`dualSymbol v ξ · 𝓕g(ξ)`. -/
private theorem norm_toLp_le_norm_setIntegral (v : E) (g : Lp ℂ 2 (volume : Measure E)) :
    ‖(memLp_dualSymbol_smul v g).toLp _‖ ≤
      ‖∫ s in Icc (0 : ℝ) 1, waveSinPropagator ℂ s (volume.translateLp 2 (-(s • v)) g)‖ := by
  set k := (memLp_dualSymbol_smul v g).toLp _
  have hle := norm_inner_le_norm (𝕜 := ℂ) (𝓕⁻ k : Lp ℂ 2 (volume : Measure E))
    (∫ s in Icc (0 : ℝ) 1, waveSinPropagator ℂ s (volume.translateLp 2 (-(s • v)) g))
  have hk : ‖(𝓕⁻ k : Lp ℂ 2 (volume : Measure E))‖ = ‖k‖ := by
    rw [← Lp.norm_fourier_eq, FourierTransform.fourier_fourierInv_eq]
  rw [inner_fourierInv_setIntegral_waveSinPropagator, inner_self_eq_norm_sq_to_K, hk] at hle
  have hsq : ‖k‖ ^ 2 ≤ ‖k‖ * ‖∫ s in Icc (0 : ℝ) 1,
      waveSinPropagator ℂ s (volume.translateLp 2 (-(s • v)) g)‖ := by
    rwa [norm_pow, RCLike.norm_ofReal, abs_norm] at hle
  rcases (norm_nonneg k).eq_or_lt with hk | hk
  · rw [← hk]; exact norm_nonneg _
  · nlinarith

end Pairing

/-! ### The dual estimate fails -/

section Main

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian test: if the profiles `g_c(· - s v)`, `g_c(x) = exp(-c ‖x‖²)`, satisfy the dual
estimate with constant `C`, then the weighted integrals
`∫ ‖dualSymbol v ξ‖² exp(-2π² ‖ξ‖² / c) dξ` are at most `C²`. -/
private theorem lintegral_enorm_dualSymbol_sq_mul_le {v : E} {C : ℝ≥0} {c : ℝ} (hc : 0 < c)
    (hX : ‖∫ s in Icc (0 : ℝ) 1, waveSinPropagator ℂ s (volume.translateLp 2 (-(s • v))
      ((SchwartzMap.gaussian (V := E) (b := c) (by simpa using hc)).toLp 2 volume))‖ₑ ≤
        C * eLpNorm (SchwartzMap.gaussian (V := E) (b := c) (by simpa using hc)) 1 volume) :
    ∫⁻ ξ, ‖dualSymbol v ξ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(2 * π ^ 2 / c) * ‖ξ‖ ^ 2)) ≤
      (C : ℝ≥0∞) ^ 2 := by
  have hc' : 0 < (c : ℂ).re := by simpa using hc
  set γ := SchwartzMap.gaussian (V := E) hc'
  set g := γ.toLp 2 (volume : Measure E)
  have hγ1 : eLpNorm γ 1 volume = ENNReal.ofReal ((π / c) ^ ((finrank ℝ E : ℝ) / 2)) := by
    rw [SchwartzMap.eLpNorm_gaussian hc' one_ne_zero ENNReal.one_ne_top]
    simp
  -- The squared `L²` norm of the test function is the weighted integral.
  set k := (memLp_dualSymbol_smul v g).toLp _
  have hk : ‖k‖ₑ ^ 2 = ENNReal.ofReal ((π / c) ^ finrank ℝ E) *
      ∫⁻ ξ, ‖dualSymbol v ξ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(2 * π ^ 2 / c) * ‖ξ‖ ^ 2)) := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (memLp_dualSymbol_smul v g).coeFn_toLp,
      eLpNorm_two_sq_eq_lintegral (memLp_dualSymbol_smul v g).aestronglyMeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    have hFg : (𝓕 g : Lp ℂ 2 (volume : Measure E)) = (𝓕 γ).toLp 2 volume :=
      SchwartzMap.toLp_fourier_eq γ
    filter_upwards [hFg ▸ (𝓕 γ).coeFn_toLp 2 volume] with ξ hξ
    have h2 : ‖(𝓕 γ) ξ‖ₑ ^ 2 = ENNReal.ofReal
        ((π / c) ^ finrank ℝ E * Real.exp (-(2 * π ^ 2 / c) * ‖ξ‖ ^ 2)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        show γ = SchwartzMap.gaussian hc' from rfl, SchwartzMap.norm_fourier_gaussian_apply_sq,
        Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.ofReal_re]
      congr 3
      field_simp
    rw [eNorm_smul, hξ, mul_pow, h2, ENNReal.ofReal_mul (by positivity)]
    ring
  have hle : ‖k‖ₑ ≤ C * eLpNorm γ 1 volume := by
    refine le_trans ?_ hX
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_toLp_le_norm_setIntegral v g)
  have hγ2 : eLpNorm γ 1 volume ^ 2 = ENNReal.ofReal ((π / c) ^ finrank ℝ E) := by
    rw [hγ1, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by positivity),
      Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hsq := pow_le_pow_left₀ (by positivity) hle 2
  rw [hk, mul_pow, hγ2, mul_comm ((C : ℝ≥0∞) ^ 2)] at hsq
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top).1 hsq

/-- **No dual estimate holds for the moving Gaussians.** In dimension `n ≥ 3`, no constant `C`
bounds `‖∫₀¹ D⁻¹ sin(sD) g_c(· - s v) ds‖_{L²}` by `C ‖g_c‖_{L¹}` for all the Gaussians
`g_c(x) = exp(-c ‖x‖²)`, `c > 0`. As `c → ∞` the weighted integrals of
`lintegral_enorm_dualSymbol_sq_mul_le` increase to `∫ ‖dualSymbol v ξ‖² dξ`, which is infinite. -/
private theorem not_forall_enorm_setIntegral_gaussian_le {v : E} (hv : ‖v‖ = 1)
    (hn : 3 ≤ finrank ℝ E) (C : ℝ≥0) :
    ¬ ∀ (c : ℝ) (hc : 0 < c),
      ‖∫ s in Icc (0 : ℝ) 1, waveSinPropagator ℂ s (volume.translateLp 2 (-(s • v))
        ((SchwartzMap.gaussian (V := E) (b := c) (by simpa using hc)).toLp 2 volume))‖ₑ ≤
          C * eLpNorm (SchwartzMap.gaussian (V := E) (b := c) (by simpa using hc)) 1 volume := by
  intro hC
  set f : ℕ → E → ℝ≥0∞ := fun k ξ ↦ ‖dualSymbol v ξ‖ₑ ^ 2 *
    ENNReal.ofReal (Real.exp (-(2 * π ^ 2 / ((k : ℝ) + 1)) * ‖ξ‖ ^ 2))
  have hmeas (k : ℕ) : Measurable (f k) := by
    have := (continuous_dualSymbol v).measurable
    fun_prop
  have hmono : Monotone f := fun k m hkm ξ ↦ by
    simp only [f]
    gcongr
  have hsup (ξ : E) : ⨆ k, f k ξ = ‖dualSymbol v ξ‖ₑ ^ 2 := by
    simp only [f]
    rw [← ENNReal.mul_iSup]
    convert mul_one _
    refine le_antisymm (iSup_le fun k ↦ ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)) ?_
    · have : 0 ≤ 2 * π ^ 2 / ((k : ℝ) + 1) * ‖ξ‖ ^ 2 := by positivity
      linarith
    · have ht : Tendsto (fun k : ℕ ↦ 2 * π ^ 2 / ((k : ℝ) + 1)) atTop (nhds 0) := by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * π ^ 2)
        rw [mul_zero] at h
        exact h.congr fun k ↦ mul_one_div _ _
      have hc : Continuous fun a : ℝ ↦ ENNReal.ofReal (Real.exp (-a * ‖ξ‖ ^ 2)) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have h1 := (hc.tendsto 0).comp ht
      simp only [neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one] at h1
      exact le_of_tendsto' h1 fun k ↦ le_iSup (fun k : ℕ ↦ ENNReal.ofReal
        (Real.exp (-(2 * π ^ 2 / ((k : ℝ) + 1)) * ‖ξ‖ ^ 2))) k
  have hlim := lintegral_iSup (μ := volume) hmeas hmono
  simp_rw [hsup] at hlim
  rw [lintegral_enorm_dualSymbol_sq hv hn] at hlim
  have hle : ⨆ k, ∫⁻ ξ, f k ξ ≤ (C : ℝ≥0∞) ^ 2 :=
    iSup_le fun k ↦ lintegral_enorm_dualSymbol_sq_mul_le (by positivity) (hC _ (by positivity))
  rw [← hlim, top_le_iff] at hle
  exact ENNReal.pow_ne_top ENNReal.coe_ne_top hle

/-- **The dual Strichartz estimate for `D⁻¹ sin(tD)` fails at the pair `(2, ∞)`** in dimension
`n ≥ 3`, already on the time interval `[0, 1]` and for continuous forcing: there is no constant
`C` with

`‖∫₀¹ D⁻¹ sin(sD) F(s) ds‖_{L²} ≤ C ‖F‖_{L²([0, 1]; L¹)}`

for every continuous `F : ℝ → L²(E)`. -/
theorem not_exists_enorm_setIntegral_waveSinPropagator_le (hn : 3 ≤ finrank ℝ E) :
    ¬ ∃ C : ℝ≥0, ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), Continuous F →
      ‖∫ s in Icc (0 : ℝ) 1, waveSinPropagator ℂ s (F s)‖ₑ ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) 1 volume) 2 (volume.restrict (Icc 0 1)) := by
  rintro ⟨C, hC⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  refine not_forall_enorm_setIntegral_gaussian_le hv hn C fun c hc ↦ ?_
  set γ := SchwartzMap.gaussian (V := E) (b := c) (by simpa using hc)
  set g := γ.toLp 2 (volume : Measure E)
  set F : ℝ → Lp ℂ 2 (volume : Measure E) := fun s ↦ volume.translateLp 2 (-(s • v)) g
  have hF : Continuous F := (Measure.continuous_translateLp (by norm_num) g).comp
    (continuous_id.smul continuous_const).neg
  have hL1 (s : ℝ) : eLpNorm (F s) 1 volume = eLpNorm γ 1 volume := by
    rw [eLpNorm_congr_ae (Measure.coeFn_translateLp _ g), Function.comp_def,
      eLpNorm_comp_add_right, eLpNorm_congr_ae (γ.coeFn_toLp 2 volume)]
  refine (hC F hF).trans_eq ?_
  simp_rw [hL1]
  rw [eLpNorm_const _ two_ne_zero (by simp), Measure.restrict_apply_univ, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one, eNorm_eq_self]

/-- The homogeneous estimate `∫₀¹ ‖D⁻¹ sin(tD) g‖²_{L^∞} dt ≤ C² ‖g‖²_{L²}` gives the dual
estimate `‖∫₀¹ D⁻¹ sin(sD) F(s) ds‖_{L²} ≤ C K` for continuous forcing whose values all have
`L¹` norm `K`: pair the integral with itself, then apply Hölder's inequality in space and the
Cauchy–Schwarz inequality in time. -/
private theorem enorm_setIntegral_le_of_forall_lintegral_le {C : ℝ≥0}
    (hS : ∀ g : Lp ℂ 2 (volume : Measure E),
      ∫⁻ t in Icc (0 : ℝ) 1, eLpNorm (waveSinPropagator ℂ t g) ∞ volume ^ 2 ≤
        (C : ℝ≥0∞) ^ 2 * ‖g‖ₑ ^ 2)
    {F : ℝ → Lp ℂ 2 (volume : Measure E)} (hF : Continuous F) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hFK : ∀ s, eLpNorm (F s) 1 volume = K) :
    ‖∫ s in Icc (0 : ℝ) 1, waveSinPropagator ℂ s (F s)‖ₑ ≤ C * K := by
  set X := ∫ s in Icc (0 : ℝ) 1, waveSinPropagator ℂ s (F s)
  set a : ℝ → ℝ≥0∞ := fun t ↦ eLpNorm (waveSinPropagator ℂ t X) ∞ volume
  have hcont : Continuous fun s ↦ waveSinPropagator ℂ s (F s) :=
    continuous_waveSinPropagator_uncurry.comp (continuous_id.prodMk hF)
  -- Pairing `X` with itself and Hölder's inequality in space.
  have h1 : ‖X‖ₑ ^ 2 ≤ (∫⁻ s in Icc (0 : ℝ) 1, a s) * K := by
    have hXX : inner ℂ X X = ∫ s in Icc (0 : ℝ) 1, inner ℂ (waveSinPropagator ℂ s X) (F s) := by
      rw [← integral_inner hcont.integrableOn_Icc X]
      simp_rw [inner_waveSinPropagator_apply]
    rw [← lintegral_mul_const' _ _ hK]
    calc ‖X‖ₑ ^ 2 = ‖inner ℂ X X‖ₑ := by
          rw [inner_self_eq_norm_sq_to_K, eNorm_pow, ← ofReal_norm, ← ofReal_norm,
            RCLike.norm_ofReal, abs_norm]
      _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ‖inner ℂ (waveSinPropagator ℂ s X) (F s)‖ₑ :=
          hXX ▸ eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, a s * K := lintegral_mono fun s ↦ by
          rw [L2.inner_def, ← hFK s]
          exact enorm_integral_inner_le (p := ∞) (q := 1)
  -- The Cauchy–Schwarz inequality in time.
  have h2 : ∫⁻ s in Icc (0 : ℝ) 1, a s ≤ C * ‖X‖ₑ := by
    have hvol : (volume.restrict (Icc (0 : ℝ) 1)) univ = 1 := by
      rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
    have h := rpow_lintegral_le_measure_univ_rpow_mul (μ := volume.restrict (Icc (0 : ℝ) 1))
      (u := a) (r := 2) one_le_two
    rw [hvol, ENNReal.one_rpow, one_mul] at h
    simp_rw [ENNReal.rpow_two] at h
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [mul_pow]
    exact h.trans (hS X)
  have h3 : ‖X‖ₑ * ‖X‖ₑ ≤ C * K * ‖X‖ₑ := by
    rw [← sq]
    calc ‖X‖ₑ ^ 2 ≤ C * ‖X‖ₑ * K := h1.trans (by gcongr)
      _ = C * K * ‖X‖ₑ := by ring
  rcases eq_or_ne ‖X‖ₑ 0 with h0 | h0
  · rw [h0]; exact zero_le
  · exact (ENNReal.mul_le_mul_iff_left h0 eNorm_ne_top).1 h3

/-- **The Strichartz estimate for `D⁻¹ sin(tD)` fails at the pair `(2, ∞)`** in dimension
`n ≥ 3`, already on the time interval `[0, 1]`: there is no constant `C` with

`∫₀¹ ‖D⁻¹ sin(tD) g‖²_{L^∞} dt ≤ C² ‖g‖²_{L²}`

for every `g ∈ L²(E)`. The left side is the squared `L²([0, 1]; L^∞)` norm, written as a lower
integral so that no measurability in `t` is presupposed. In dimension three `(2, ∞)` is the
wave-admissible pair excluded from the Strichartz estimates, and this is the estimate it would
give for the solution `u(t) = D⁻¹ sin(tD) g` of the wave equation with data `u(0) = 0`,
`∂ₜu(0) = g`; the data space `L²` is the scaling-critical space `\dot H^{s - 1}`,
`s = n / 2 - n / r - 1 / q = 1`. -/
theorem not_exists_lintegral_eLpNorm_waveSinPropagator_sq_le (hn : 3 ≤ finrank ℝ E) :
    ¬ ∃ C : ℝ≥0, ∀ g : Lp ℂ 2 (volume : Measure E),
      ∫⁻ t in Icc (0 : ℝ) 1, eLpNorm (waveSinPropagator ℂ t g) ∞ volume ^ 2 ≤
        (C : ℝ≥0∞) ^ 2 * ‖g‖ₑ ^ 2 := by
  rintro ⟨C, hS⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  refine not_forall_enorm_setIntegral_gaussian_le hv hn C fun c hc ↦ ?_
  have hc' : 0 < (c : ℂ).re := by simpa using hc
  exact enorm_setIntegral_le_of_forall_lintegral_le hS
    (F := fun s ↦ volume.translateLp 2 (-(s • v)) ((SchwartzMap.gaussian hc').toLp 2 volume))
    ((Measure.continuous_translateLp (by norm_num) _).comp
      (continuous_id.smul continuous_const).neg)
    (by rw [SchwartzMap.eLpNorm_gaussian hc' one_ne_zero ENNReal.one_ne_top]
        exact ENNReal.ofReal_ne_top)
    fun s ↦ by
      rw [eLpNorm_congr_ae (Measure.coeFn_translateLp _ _), Function.comp_def,
        eLpNorm_comp_add_right, eLpNorm_congr_ae ((SchwartzMap.gaussian hc').coeFn_toLp 2 volume)]

end Main

end TauCeti
