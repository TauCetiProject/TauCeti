/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
public import TauCeti.MeasureTheory.Measure.Prod.WithDensity
public import TauCeti.MeasureTheory.Measure.WithDensity
public import TauCeti.Probability.Moments.IsotropicPosition
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.SupportingChord
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Moments.IntegrableExpMul
import TauCeti.Topology.Order.OpenInterval

/-!
# Measures with log-concave densities: stability, decay, moments and isotropic position

`MeasureTheory.Measure.HasLogConcaveDensity` records the existence of a measurable,
pointwise log-concave density relative to a reference measure. For Haar reference measures
this property survives products, convolutions and surjective affine images, including
lower-dimensional marginals. Probability normalization is independent of these density
statements. In particular they apply to unnormalized densities as well.

A nonzero measure on `ℝ` with a log-concave density `f`, carried by a bounded interval, is carried
by the open interval which is the interior of the support of `f`
(`TauCeti.LogConcave.exists_Ioo_eq_interior_support`). If the measure is finite, then `f` is finite
there (`TauCeti.LogConcave.exists_Ioo_forall_ne_zero_and_ne_top`). Otherwise the measure is a
multiple of Lebesgue measure on that interval by `∞`, and all its Bochner integrals are `0`
(`TauCeti.LogConcave.integral_withDensity_eq_zero_of_not_isFiniteMeasure`).

The marginal theorem of Prékopa is the key input for both convolution and projection.

A log-concave function `f` on a finite-dimensional real normed space whose Haar integral is finite
and nonzero decays exponentially: `f x ≤ A * exp (-(b * ‖x‖))` for some `A, b > 0`
(`TauCeti.LogConcave.exists_le_mul_exp_neg_mul_norm`). Since the integral is nonzero, some strict
superlevel set `{t < f}`, `t > 0`, has positive measure; being convex, it contains a ball. The
midpoints of a point `y` and that ball fill a ball of half the radius on which `f ≥ √(f y * t)`,
so `f` is bounded. The set `{t < f}` has finite measure, hence is bounded, and along each ray
from the centre `x₀` of the ball, log-concavity turns the drop from `f x₀ > t` to at most `t`
over a fixed distance into geometric decay. Consequently a finite measure with a log-concave Haar
density integrates `exp (c * ‖x‖)` for some `c > 0`
(`MeasureTheory.Measure.HasLogConcaveDensity.exists_integrable_exp_mul_norm`) and has moments of
every order (`MeasureTheory.Measure.HasLogConcaveDensity.memLp_id`). These moments are what
make the barycenter and the covariance of a log-concave probability measure defined.

Since such a measure is absolutely continuous and hyperplanes are Haar-null, its covariance is
positive definite (`MeasureTheory.Measure.HasLogConcaveDensity.covarianceBilin_self_pos`). A
probability measure with a log-concave Haar density therefore has an affine image in isotropic
position, centred with the identity as covariance operator, which again has a log-concave density
(`MeasureTheory.Measure.HasLogConcaveDensity.exists_affineEquiv_isCenteredWithCovariance_id`).

## Main results

* `MeasureTheory.Measure.HasLogConcaveDensity.conv`,
  `MeasureTheory.Measure.HasLogConcaveDensity.prod`,
  `MeasureTheory.Measure.HasLogConcaveDensity.pi`,
  `MeasureTheory.Measure.HasLogConcaveDensity.map_linearMap`,
  `MeasureTheory.Measure.HasLogConcaveDensity.map_affineMap`: stability under convolution,
  products, marginals and surjective affine maps.
* `MeasureTheory.Measure.HasLogConcaveDensity.map_toLp_pi`: a finite product of log-concave measures
  on `ℝ` is a log-concave measure on Euclidean space.
* `TauCeti.LogConcave.exists_le_mul_exp_neg_mul_norm`: an integrable log-concave function with
  nonzero integral is bounded by `A * exp (-(b * ‖x‖))` everywhere.
* `TauCeti.LogConcave.iSup_ne_top`: such a function is bounded.
* `TauCeti.LogConcave.aemeasurable`: a log-concave function is almost everywhere measurable for
  every additive Haar measure.
* `MeasureTheory.Measure.HasLogConcaveDensity.of_withDensity_addHaar`: every log-concave weight,
  measurable or not, gives a measure with a log-concave Haar density.
* `MeasureTheory.Measure.HasLogConcaveDensity.exists_integrable_exp_mul_norm`: a finite measure
  with a log-concave Haar density has an exponential moment.
* `MeasureTheory.Measure.HasLogConcaveDensity.memLp_id`: such a measure has moments of every
  finite order; `MeasureTheory.Measure.HasLogConcaveDensity.memLp_norm_sq` is the square
  integrability of `‖x‖ ^ 2`.
* `MeasureTheory.Measure.HasLogConcaveDensity.covarianceBilin_self_pos`: the covariance of a
  nonzero finite measure with a log-concave Haar density is positive definite.
* `MeasureTheory.Measure.HasLogConcaveDensity.exists_affineEquiv_isCenteredWithCovariance_id`: a
  probability measure with a log-concave Haar density has an isotropic affine image with a
  log-concave density.

## References

* S. Brazitikos, A. Giannopoulos, P. Valettas and B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, Mathematical Surveys and Monographs 196, American Mathematical Society, 2014,
  Chapter 2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- Convolution against a measure satisfying Prékopa–Leindler preserves log-concavity
of nonnegative functions, even when the integral takes infinite values. -/
theorem LogConcave.lconvolution {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E] {ρ : Measure E}
    {f g : E → ℝ≥0∞} (hf : LogConcave f) (hg : LogConcave g)
    (hmf : Measurable f) (hmg : Measurable g)
    (hρ : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ρ.HasPrekopaLeindler θ) :
    LogConcave (f ⋆ₗ[ρ] g) := by
  have h : LogConcave (fun z : E × E ↦ g (-z.2 + z.1)) := by
    simpa only [Function.comp_def, LinearMap.coe_toAffineMap, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.snd_apply, LinearMap.fst_apply] using
      hg.comp_affineMap (-LinearMap.snd ℝ E E + LinearMap.fst ℝ E E).toAffineMap
  have hm : Measurable (fun z : E × E ↦ g (-z.2 + z.1)) := by fun_prop
  have h' := h.lintegral_prod_right (ν := ρ.withDensity f)
    (fun _ ha hb ↦ Measure.HasPrekopaLeindler.withDensity (hρ ha hb) ha hb hmf hf) hm
  have heq : f ⋆ₗ[ρ] g = fun x ↦ ∫⁻ y, g (-y + x) ∂ρ.withDensity f := by
    ext x
    rw [lconvolution_def]
    exact (lintegral_withDensity_eq_lintegral_mul ρ hmf (by fun_prop :
      Measurable fun y ↦ g (-y + x))).symm
  rw [heq]
  exact h'

/-! ### Densities on a bounded interval -/

/-- A nonzero measure with a log-concave density `f`, carried by `[a, b]`, is carried by the
interior of the support of `f`, which is an open interval inside `[a, b]`. -/
theorem LogConcave.exists_Ioo_eq_interior_support {f : ℝ → ℝ≥0∞} (hf : LogConcave f)
    (h0 : volume.withDensity f ≠ 0) {a b : ℝ} (hsupp : ∀ᵐ t ∂volume.withDensity f, t ∈ Icc a b) :
    ∃ α β, a ≤ α ∧ α < β ∧ β ≤ b ∧ interior (Function.support f) = Ioo α β ∧
      (volume.withDensity f).restrict (Ioo α β) = volume.withDensity f := by
  set I := interior (Function.support f)
  have hconv : Convex ℝ I := hf.convex_support.interior
  have hnull : ∀ᵐ t ∂volume.withDensity f, t ∈ I := by
    rw [ae_withDensity_iff hf.measurable]
    exact hf.convex_support.ae_mem_interior
  have hne : I.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    exact h0 (ae_eq_bot.1 (by simpa [hemp] using hnull))
  have hsub : I ⊆ Icc a b :=
    (isOpen_interior.subset_closure_of_ae_le (μ := volume)
      (((ae_withDensity_iff hf.measurable).1 hsupp).mono fun _ ht h ↦
        ht (interior_subset h))).trans_eq isClosed_Icc.closure_eq
  have hIoo : I = Ioo (sInf I) (sSup I) :=
    hconv.isPreconnected.eq_Ioo_csInf_csSup_of_isOpen isOpen_interior hne
      (bddBelow_Icc.mono hsub) (bddAbove_Icc.mono hsub)
  have hlt : sInf I < sSup I := by
    rw [hIoo] at hne
    exact nonempty_Ioo.1 hne
  refine ⟨sInf I, sSup I, le_csInf hne fun t ht ↦ (hsub ht).1, hlt,
    csSup_le hne fun t ht ↦ (hsub ht).2, hIoo, ?_⟩
  rw [← hIoo]
  exact Measure.restrict_eq_self_of_ae_mem hnull

/-- An infinite measure with a log-concave density, carried by `[a, b]`, is `∞` times Lebesgue
measure on an interval, so that the integral of every function has the default value `0`. -/
theorem LogConcave.integral_withDensity_eq_zero_of_not_isFiniteMeasure {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → ℝ≥0∞} (hf : LogConcave f)
    {a b : ℝ} (hsupp : ∀ᵐ t ∂volume.withDensity f, t ∈ Icc a b)
    (hinf : ¬IsFiniteMeasure (volume.withDensity f)) (w : ℝ → F) :
    ∫ t, w t ∂volume.withDensity f = 0 := by
  have h0 : volume.withDensity f ≠ 0 := fun h ↦ hinf (h ▸ inferInstance)
  obtain ⟨α, β, -, -, -, hI, hres⟩ := hf.exists_Ioo_eq_interior_support h0 hsupp
  rw [restrict_withDensity measurableSet_Ioo] at hres
  by_cases htop : ∃ x, f x = ∞
  · obtain ⟨x, hx⟩ := htop
    have hconst : (volume.restrict (Ioo α β)).withDensity f =
        (volume.restrict (Ioo α β)).withDensity fun _ ↦ ∞ :=
      withDensity_congr_ae <| (ae_restrict_iff' measurableSet_Ioo).2 <| .of_forall fun t ht ↦
        hf.eq_top_of_mem_interior_support hx (hI ▸ ht)
    rw [← hres, hconst, withDensity_const, integral_smul_measure, ENNReal.toReal_top, zero_smul]
  · push Not at htop
    have hpos (t : ℝ) (ht : t ∈ Ioo α β) : f t ≠ 0 := interior_subset (hI ▸ ht)
    obtain ⟨C, hC⟩ := (hf.concaveOn_log_toReal (convex_Ioo α β) hpos
      fun t _ ↦ htop t).bddAbove_image bddBelow_Ioo bddAbove_Ioo
    refine absurd (hres ▸ isFiniteMeasure_withDensity (ne_top_of_le_ne_top ?_
      (setLIntegral_mono measurable_const fun t ht ↦
        show f t ≤ ENNReal.ofReal (Real.exp C) from ?_))) hinf
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Ioo_lt_top.ne
    · rw [← ENNReal.ofReal_toReal (htop t)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.log_le_iff_le_exp (ENNReal.toReal_pos (hpos t ht) (htop t))]
      exact hC (mem_image_of_mem _ ht)

/-- A nonzero finite measure with a log-concave density `f`, carried by `[a, b]`, is carried by
an open interval inside `[a, b]` on which `f` is positive and finite. -/
theorem LogConcave.exists_Ioo_forall_ne_zero_and_ne_top {f : ℝ → ℝ≥0∞} (hf : LogConcave f)
    [IsFiniteMeasure (volume.withDensity f)] (h0 : volume.withDensity f ≠ 0) {a b : ℝ}
    (hsupp : ∀ᵐ t ∂volume.withDensity f, t ∈ Icc a b) :
    ∃ α β, a ≤ α ∧ α < β ∧ β ≤ b ∧ (∀ t ∈ Ioo α β, f t ≠ 0 ∧ f t ≠ ∞) ∧
      (volume.withDensity f).restrict (Ioo α β) = volume.withDensity f := by
  obtain ⟨α, β, haα, hαβ, hβb, hI, hres⟩ := hf.exists_Ioo_eq_interior_support h0 hsupp
  refine ⟨α, β, haα, hαβ, hβb, fun t ht ↦ ⟨interior_subset (hI ▸ ht), fun htop ↦ ?_⟩, hres⟩
  have : volume.withDensity f (Ioo α β) = ∞ := by
    rw [withDensity_apply _ measurableSet_Ioo, setLIntegral_congr_fun measurableSet_Ioo
        fun y hy ↦ hf.eq_top_of_mem_interior_support htop (hI ▸ hy), setLIntegral_const,
      ENNReal.top_mul (isOpen_Ioo.measure_pos volume (nonempty_Ioo.2 hαβ)).ne']
  exact measure_ne_top _ _ this

section Decay

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ≥0∞}

namespace LogConcave

/-- Along each ray from `x₀`, a log-concave function decays exponentially beyond a radius `R₁` at
which it has dropped from `f x₀` to at most `t`: if `f ≤ t` at distance `R₁` from `x₀`, then
`f y ≤ f x₀ * (t / f x₀) ^ (dist y x₀ / R₁)` for `dist y x₀ ≥ R₁`. -/
private theorem le_ofReal_mul_exp_of_le_dist (hf : LogConcave f) {x₀ : E} {t : ℝ≥0∞}
    (ht : t ≠ 0) (htx : t < f x₀) (hfx : f x₀ ≠ ∞) {R₁ : ℝ} (hR₁ : 0 < R₁)
    (hout : ∀ z, dist z x₀ = R₁ → f z ≤ t) {y : E} (hy : R₁ ≤ dist y x₀) (hfy : f y ≠ ∞) :
    f y ≤ ENNReal.ofReal ((f x₀).toReal * Real.exp
      (-(Real.log ((f x₀).toReal / t.toReal) / R₁ * dist y x₀))) := by
  have ht' : t ≠ ∞ := ne_top_of_lt (htx.trans_le le_top)
  rcases eq_or_ne (f y) 0 with hy0 | hy0
  · simp [hy0]
  set ρ := dist y x₀
  have hρ : 0 < ρ := hR₁.trans_le hy
  set a := R₁ / ρ
  have ha : 0 < a := div_pos hR₁ hρ
  have ha1 : a ≤ 1 := (div_le_one hρ).2 hy
  -- The point `z` at distance `R₁` from `x₀` on the segment towards `y`.
  have hz : dist ((1 - a) • x₀ + a • y) x₀ = R₁ := by
    rw [dist_eq_norm, show (1 - a) • x₀ + a • y - x₀ = a • (y - x₀) by module, norm_smul,
      ← dist_eq_norm, Real.norm_of_nonneg ha.le, div_mul_cancel₀ _ hρ.ne']
  have hle := (hf.rpow_mul_rpow_le (sub_nonneg.2 ha1) ha.le (by ring)).trans (hout _ hz)
  -- Pass to real numbers and take logarithms.
  have hF : 0 < (f x₀).toReal := ENNReal.toReal_pos (pos_iff_ne_zero.1 (pos_of_gt htx)) hfx
  have ht0 : 0 < t.toReal := ENNReal.toReal_pos ht ht'
  have hu : 0 < (f y).toReal := ENNReal.toReal_pos hy0 hfy
  have hreal := ENNReal.toReal_mono ht' hle
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hreal
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hF, Real.log_rpow hu] at hlog
  -- Multiplying by `ρ / R₁ = a⁻¹` isolates `log (f y)`.
  have hkey : Real.log (f y).toReal ≤ Real.log (f x₀).toReal -
      Real.log ((f x₀).toReal / t.toReal) / R₁ * ρ := by
    rw [Real.log_div hF.ne' ht0.ne']
    set LF := Real.log (f x₀).toReal
    set Lu := Real.log (f y).toReal
    have hwa : ρ / R₁ * a = 1 := by
      simp only [a]
      field_simp
    have h := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ ρ / R₁)
    rw [show ρ / R₁ * ((1 - a) * LF + a * Lu) = ρ / R₁ * LF - ρ / R₁ * a * LF + ρ / R₁ * a * Lu
      by ring, hwa] at h
    rw [show (LF - Real.log t.toReal) / R₁ * ρ = ρ / R₁ * (LF - Real.log t.toReal) by ring]
    linarith
  rw [← ENNReal.ofReal_toReal hfy]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (f y).toReal = Real.exp (Real.log (f y).toReal) := (Real.exp_log hu).symm
    _ ≤ Real.exp (Real.log (f x₀).toReal - Real.log ((f x₀).toReal / t.toReal) / R₁ * ρ) :=
        Real.exp_le_exp.2 hkey
    _ = _ := by rw [Real.exp_sub, Real.exp_log hF, Real.exp_neg, div_eq_mul_inv]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]


/-- A log-concave function with nonzero integral exceeds a positive value on a ball: some strict
superlevel set `{t < f}` with `t ≠ 0` has positive measure, hence nonempty interior. -/
private theorem exists_ball_subset_setOf_lt (hf : LogConcave f) (h0 : ∫⁻ x, f x ∂μ ≠ 0) :
    ∃ x₀ : E, ∃ r : ℝ, 0 < r ∧ ∃ t : ℝ≥0∞, t ≠ 0 ∧ ball x₀ r ⊆ {x | t < f x} := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, μ {x | (n : ℝ≥0∞)⁻¹ < f x} ≠ 0 := by
    by_contra! h
    have hae : f =ᵐ[μ] 0 := ae_iff.2 (measure_mono_null (fun x hx ↦
      Set.mem_iUnion.2 (ENNReal.exists_inv_nat_lt (by simpa using hx))) (measure_iUnion_null h))
    exact h0 (by simp [lintegral_congr_ae hae])
  obtain ⟨x₀, hx₀⟩ := ((hf.convex_gt _).addHaar_pos_iff_interior_nonempty (μ := μ)).1
    (pos_iff_ne_zero.2 hn)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx₀)
  exact ⟨x₀, r, hr, _, ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n), hball⟩

omit [FiniteDimensional ℝ E] in
/-- A log-concave function with finite integral which exceeds `t ≠ 0` on a ball is bounded: the
midpoints of `y` and the ball fill a ball of half the radius, on which `f ≥ √(f y * t)`. -/
private theorem exists_forall_le_of_ball_subset (hf : LogConcave f)
    (htop : ∫⁻ x, f x ∂μ ≠ ∞) {x₀ : E} {r : ℝ} (hr : 0 < r) {t : ℝ≥0∞} (ht : t ≠ 0)
    (hball : ball x₀ r ⊆ {x | t < f x}) : ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ y, f y ≤ M := by
  have ht' : t ≠ ∞ := ne_top_of_lt (hball (mem_ball_self hr))
  set B := μ (ball (0 : E) (r / 2))
  have hB : B ≠ 0 := (measure_ball_pos μ 0 (half_pos hr)).ne'
  have hc : t ^ (2⁻¹ : ℝ) * B ≠ 0 :=
    mul_ne_zero (ENNReal.rpow_pos (pos_iff_ne_zero.2 ht) ht').ne' hB
  refine ⟨((∫⁻ x, f x ∂μ) / (t ^ (2⁻¹ : ℝ) * B)) ^ 2,
    ENNReal.pow_ne_top (ENNReal.div_lt_top htop hc).ne, fun y ↦ ?_⟩
  have hmid : f y ^ (2⁻¹ : ℝ) * t ^ (2⁻¹ : ℝ) * B ≤ ∫⁻ x, f x ∂μ := by
    rw [show B = μ (ball ((2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • x₀) (r / 2)) from
      (Measure.addHaar_ball_center μ _ _).symm]
    refine (mul_measure_le_setLIntegral₀ measurableSet_ball.nullMeasurableSet fun z hz ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    -- `z` is the midpoint of `y` and `x = 2 z - y`, which lies in the ball around `x₀`.
    have hx : (2 : ℝ) • z - y ∈ ball x₀ r := by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      rw [show (2 : ℝ) • z - y - x₀ = (2 : ℝ) • (z - ((2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • x₀)) by
        module, norm_smul, Real.norm_two]
      linarith
    calc f y ^ (2⁻¹ : ℝ) * t ^ (2⁻¹ : ℝ)
        ≤ f y ^ (2⁻¹ : ℝ) * f ((2 : ℝ) • z - y) ^ (2⁻¹ : ℝ) := by
          gcongr
          exact (hball hx).le
      _ ≤ f ((2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • ((2 : ℝ) • z - y)) :=
          hf.rpow_mul_rpow_le (by norm_num) (by norm_num) (by norm_num)
      _ = f z := by congr 1; module
  have hroot : f y ^ (2⁻¹ : ℝ) ≤ (∫⁻ x, f x ∂μ) / (t ^ (2⁻¹ : ℝ) * B) := by
    rw [ENNReal.le_div_iff_mul_le (.inl hc) (.inr htop), ← mul_assoc]
    exact hmid
  calc f y = (f y ^ (2⁻¹ : ℝ)) ^ 2 := by
        exact_mod_cast (ENNReal.rpow_inv_natCast_pow two_ne_zero (f y)).symm
    _ ≤ _ := by gcongr

/-- A strict superlevel set `{t < f}`, `t ≠ 0`, of a log-concave function with finite integral is
bounded once it contains a ball: it is convex, with nonempty interior and finite measure. -/
private theorem exists_setOf_lt_subset_closedBall (hf : LogConcave f)
    (htop : ∫⁻ x, f x ∂μ ≠ ∞) {x₀ : E} {r : ℝ} (hr : 0 < r) {t : ℝ≥0∞} (ht : t ≠ 0)
    (hball : ball x₀ r ⊆ {x | t < f x}) : ∃ R, {x | t < f x} ⊆ closedBall x₀ R := by
  have hS := hf.convex_gt t
  have hfin : μ {x | t < f x} ≠ ∞ := by
    have h := (mul_measure_le_setLIntegral₀ (hS.nullMeasurableSet μ)
      fun x (hx : t < f x) ↦ hx.le).trans (setLIntegral_le_lintegral _ f)
    exact (ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top htop h) ht).ne
  have hint : (interior {x | t < f x}).Nonempty :=
    ⟨x₀, interior_mono hball (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr)⟩
  exact (isBounded_iff_subset_closedBall x₀).1
    ((Measure.isBounded_iff_measure_ne_top_of_convex μ hS hint).2 hfin)

/-- **Exponential decay of integrable log-concave functions.** A log-concave function `f` on a
finite-dimensional real normed space whose integral against an additive Haar measure is finite and
nonzero satisfies `f x ≤ A * exp (-(b * ‖x‖))` for all `x`, for some constants `A, b > 0`.

The bound holds at every point, not only almost everywhere. Both integral hypotheses are needed:
a positive constant function has infinite integral, and the indicator of a line in the plane has
integral zero; neither decays. -/
theorem exists_le_mul_exp_neg_mul_norm (hf : LogConcave f) (h0 : ∫⁻ x, f x ∂μ ≠ 0)
    (htop : ∫⁻ x, f x ∂μ ≠ ∞) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ x, f x ≤ ENNReal.ofReal (A * Real.exp (-(b * ‖x‖))) := by
  obtain ⟨x₀, r, hr, t, ht, hball⟩ := hf.exists_ball_subset_setOf_lt h0
  obtain ⟨M, hM, hfM⟩ := hf.exists_forall_le_of_ball_subset htop hr ht hball
  obtain ⟨R, hR⟩ := hf.exists_setOf_lt_subset_closedBall htop hr ht hball
  have htx : t < f x₀ := hball (mem_ball_self hr)
  have hfx : f x₀ ≠ ∞ := ne_top_of_le_ne_top hM (hfM x₀)
  have hR0 : 0 ≤ R := by simpa using hR htx
  set R₁ := R + 1
  have hR₁ : 0 < R₁ := by positivity
  set F := (f x₀).toReal
  set b := Real.log (F / t.toReal) / R₁
  have hb : 0 < b := by
    refine div_pos (Real.log_pos ?_) hR₁
    rw [one_lt_div (ENNReal.toReal_pos ht (ne_top_of_lt htx))]
    exact ENNReal.toReal_strict_mono hfx htx
  have hFM : F ≤ M.toReal := ENNReal.toReal_mono hM (hfM x₀)
  refine ⟨(M.toReal + 1) * Real.exp (b * (‖x₀‖ + R₁)), b, by positivity, hb, fun y ↦ ?_⟩
  -- The bound to prove dominates `(M.toReal + 1) * exp (b * (‖x₀‖ + R₁ - ‖y‖))`.
  rw [mul_assoc, ← Real.exp_add]
  have hy : ‖y‖ ≤ ‖x₀‖ + dist y x₀ := by
    rw [dist_eq_norm]
    linarith [norm_sub_norm_le y x₀]
  rcases lt_or_ge (dist y x₀) R₁ with hyR | hyR
  · -- Near `x₀`, use the bound `f ≤ M`.
    refine (hfM y).trans ((ENNReal.ofReal_toReal hM).symm.le.trans (ENNReal.ofReal_le_ofReal ?_))
    have : 1 ≤ Real.exp (b * (‖x₀‖ + R₁) + -(b * ‖y‖)) :=
      Real.one_le_exp (by nlinarith)
    nlinarith [ENNReal.toReal_nonneg (a := M)]
  · -- Far from `x₀`, use exponential decay along the ray from `x₀` through `y`.
    have hout : ∀ z, dist z x₀ = R₁ → f z ≤ t := fun z hz ↦
      not_lt.1 fun h ↦ by linarith [mem_closedBall.1 (hR h)]
    refine (le_ofReal_mul_exp_of_le_dist hf ht htx hfx hR₁ hout hyR
      (ne_top_of_le_ne_top hM (hfM y))).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    · linarith
    · nlinarith

/-- A log-concave function on a finite-dimensional real normed space is almost everywhere
measurable for every additive Haar measure. -/
theorem aemeasurable (hf : LogConcave f) : AEMeasurable f μ :=
  -- The strict superlevel sets are convex, hence null-measurable.
  (nullMeasurable_of_Ioi fun r ↦ (hf.convex_gt r).nullMeasurableSet μ).aemeasurable

/-- **Integrable log-concave functions are bounded.** A log-concave function on a
finite-dimensional real normed space whose integral against an additive Haar measure is finite and
nonzero has a finite supremum. Both integral hypotheses are needed: `t ↦ e ^ t` on `ℝ` has
infinite integral and is unbounded, and the function equal to `∞` at one point of `ℝ` and `0`
elsewhere has integral `0` and supremum `∞`. -/
theorem iSup_ne_top (hf : LogConcave f) (h0 : ∫⁻ x, f x ∂μ ≠ 0) (htop : ∫⁻ x, f x ∂μ ≠ ∞) :
    ⨆ x, f x ≠ ∞ := by
  obtain ⟨A, b, hA, hb, hfb⟩ := hf.exists_le_mul_exp_neg_mul_norm h0 htop
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := A))
    (iSup_le fun x ↦ (hfb x).trans (ENNReal.ofReal_le_ofReal ?_))
  exact mul_le_of_le_one_right hA.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))

end LogConcave

end Decay

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

section Module

variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {μ ρ : Measure E} {ν σ : Measure F}

/-- The measure `μ` admits a measurable log-concave density relative to `ρ`.
The choice of representative matters since log-concavity is pointwise. -/
def HasLogConcaveDensity (μ ρ : Measure E) : Prop :=
  ∃ f : E → ℝ≥0∞, Measurable f ∧ LogConcave f ∧ μ = ρ.withDensity f

theorem hasLogConcaveDensity_iff :
    μ.HasLogConcaveDensity ρ ↔
      ∃ f : E → ℝ≥0∞, Measurable f ∧ LogConcave f ∧ μ = ρ.withDensity f :=
  Iff.rfl

/-- A measurable log-concave weight gives a measure with a log-concave density. -/
theorem HasLogConcaveDensity.of_withDensity {f : E → ℝ≥0∞} (hf : Measurable f)
    (hfc : LogConcave f) : (ρ.withDensity f).HasLogConcaveDensity ρ :=
  ⟨f, hf, hfc, rfl⟩

/-- Scaling a measure preserves the existence of a log-concave density. -/
theorem HasLogConcaveDensity.smul (hμ : μ.HasLogConcaveDensity ρ) (c : ℝ≥0∞) :
    (c • μ).HasLogConcaveDensity ρ := by
  obtain ⟨f, hf, hfc, rfl⟩ := hμ
  rw [← withDensity_smul c hf, Pi.smul_def]
  simp only [smul_eq_mul]
  exact .of_withDensity (measurable_const.mul hf) ((logConcave_const c).mul hfc)

/-- A product of measures with log-concave densities has a log-concave joint density. -/
theorem HasLogConcaveDensity.prod [SFinite σ]
    (hμ : μ.HasLogConcaveDensity ρ) (hν : ν.HasLogConcaveDensity σ) :
    (μ.prod ν).HasLogConcaveDensity (ρ.prod σ) := by
  obtain ⟨f, hf, hfc, rfl⟩ := hμ
  obtain ⟨g, hg, hgc, rfl⟩ := hν
  exact ⟨_, (hf.comp measurable_fst).mul (hg.comp measurable_snd),
    (hfc.comp_affineMap (LinearMap.fst ℝ E F).toAffineMap).mul
      (hgc.comp_affineMap (LinearMap.snd ℝ E F).toAffineMap), prod_withDensity hf hg⟩

/-- A finite product of measures with log-concave densities has a log-concave joint density. -/
theorem HasLogConcaveDensity.pi {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {μ ρ : ∀ i, Measure (E i)} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ρ i)]
    (hμ : ∀ i, (μ i).HasLogConcaveDensity (ρ i)) :
    (Measure.pi μ).HasLogConcaveDensity (Measure.pi ρ) := by
  choose f hf hfc hμf using hμ
  have (i : ι) : SigmaFinite ((ρ i).withDensity (f i)) := hμf i ▸ inferInstance
  have hpi : Measure.pi μ = (Measure.pi ρ).withDensity (∏ i, fun x ↦ f i (x i)) := by
    rw [funext hμf, pi_withDensity ρ hf]
    congr 1 with x
    simp
  rw [hpi]
  have hm : Measurable (∏ i, fun x : ∀ i, E i ↦ f i (x i)) := by
    rw [Finset.prod_fn]
    exact Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
  exact .of_withDensity hm
    (.finsetProd fun i _ ↦ (hfc i).comp_affineMap (LinearMap.proj i).toAffineMap)

/-- The first marginal has a log-concave density if the reference measure in the
second factor satisfies Prékopa–Leindler. -/
theorem HasLogConcaveDensity.fst [SFinite σ] {η : Measure (E × F)}
    (hη : η.HasLogConcaveDensity (ρ.prod σ))
    (hσ : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → σ.HasPrekopaLeindler θ) :
    η.fst.HasLogConcaveDensity ρ := by
  obtain ⟨f, hf, hfc, rfl⟩ := hη
  exact ⟨_, hf.lintegral_prod_right', hfc.lintegral_prod_right hσ hf,
    fst_withDensity_prod hf.aemeasurable⟩

/-- A measure with a log-concave density relative to `ρ` has the Prékopa–Leindler property at
each weight in `[0, 1]` at which `ρ` has it. For a Haar measure `ρ` this is every such weight, by
`hasPrekopaLeindler_of_isAddHaarMeasure`, so the consequences of Prékopa–Leindler, such as Borell's
lemma, are available for log-concave measures. -/
theorem HasLogConcaveDensity.hasPrekopaLeindler (hμ : μ.HasLogConcaveDensity ρ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hρ : ρ.HasPrekopaLeindler θ) : μ.HasPrekopaLeindler θ := by
  obtain ⟨f, hf, hfc, rfl⟩ := hμ
  exact hρ.withDensity hθ₀ hθ₁ hf hfc

/-- Translation preserves the existence of a log-concave density over a
translation-invariant reference measure. -/
theorem HasLogConcaveDensity.map_add_right [MeasurableAdd E]
    [ρ.IsAddRightInvariant] (hμ : μ.HasLogConcaveDensity ρ) (a : E) :
    (μ.map (· + a)).HasLogConcaveDensity ρ := by
  obtain ⟨f, hf, hfc, rfl⟩ := hμ
  rw [map_add_right_withDensity]
  exact .of_withDensity (hf.comp (measurable_sub_const' a))
    (hfc.comp_affineMap (AffineMap.id ℝ E - AffineMap.const ℝ E a))

end Module

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [BorelSpace F]
  {μ ν ρ : Measure E} [ρ.IsAddHaarMeasure]

/-- A log-concave weight, measurable or not, gives a measure with a log-concave density relative to
an additive Haar measure. Unlike `HasLogConcaveDensity.of_withDensity`, this needs no measurability
hypothesis; the density obtained need not be `f` itself. -/
theorem HasLogConcaveDensity.of_withDensity_addHaar {f : E → ℝ≥0∞} (hfc : LogConcave f) :
    (ρ.withDensity f).HasLogConcaveDensity ρ := by
  classical
  -- The density is the restriction of `f` to the interior `D` of its support. It is measurable
  -- because `f` is continuous on the open set `D`: either `f = ∞` on all of `D`, or `f` is finite
  -- there.
  set D := interior (Function.support f)
  have hD : Convex ℝ D := hfc.convex_support.interior
  have hcont : ContinuousOn f D := by
    by_cases hinf : ∃ x ∈ D, f x = ∞
    · obtain ⟨x₀, -, hx₀⟩ := hinf
      exact (continuousOn_const (c := ∞)).congr fun z hz ↦ hfc.eq_top_of_mem_interior_support hx₀ hz
    · push Not at hinf
      -- `log f` is concave, hence continuous, on `D`, so `f = ofReal (exp (log f))` is too.
      have hlog := (hfc.concaveOn_log_toReal hD (fun _ hx ↦ interior_subset hx)
        hinf).continuousOn isOpen_interior
      refine (ENNReal.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn hlog)).congr fun x hx ↦ ?_
      simp [Real.exp_log (ENNReal.toReal_pos (interior_subset hx) (hinf x hx)),
        ENNReal.ofReal_toReal (hinf x hx)]
  refine ⟨D.indicator f, ?_, ?_, withDensity_congr_ae ?_⟩
  · rw [← piecewise_eq_indicator]
    exact hcont.measurable_piecewise continuousOn_const isOpen_interior.measurableSet
  · convert (hD.logConcave_indicator 1).mul hfc using 1
    ext x
    by_cases hx : x ∈ D <;> simp [hx]
  · filter_upwards [hfc.convex_support.ae_mem_interior (μ := ρ)] with x hx
    by_cases h : f x = 0
    · rw [h, eq_comm, indicator_apply_eq_zero]
      exact fun _ ↦ h
    · exact (indicator_of_mem (hx h) f).symm

/-- Convolution preserves the existence of a log-concave Haar density. -/
theorem HasLogConcaveDensity.conv (hμ : μ.HasLogConcaveDensity ρ)
    (hν : ν.HasLogConcaveDensity ρ) : (μ ∗ ν).HasLogConcaveDensity ρ := by
  obtain ⟨f, hf, hfc, rfl⟩ := hμ
  obtain ⟨g, hg, hgc, rfl⟩ := hν
  exact ⟨_, measurable_lconvolution ρ hf hg,
    hfc.lconvolution hgc hf hg (fun _ ha hb ↦ hasPrekopaLeindler_of_isAddHaarMeasure ρ ha hb),
    conv_withDensity_eq_lconvolution hf hg⟩

/-- A linear equivalence sends a measure with a log-concave Haar density to a measure
with a log-concave density relative to any Haar measure on the target. -/
theorem HasLogConcaveDensity.map_linearEquiv (hμ : μ.HasLogConcaveDensity ρ)
    (e : E ≃ₗ[ℝ] F) (σ : Measure F) [σ.IsAddHaarMeasure] :
    (μ.map e).HasLogConcaveDensity σ := by
  have : FiniteDimensional ℝ F := Module.Finite.of_surjective e.toLinearMap e.surjective
  obtain ⟨f, hf, hfc, rfl⟩ := hμ
  let m := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : ⇑m = ⇑e := by simp [m]
  have he' : ⇑m.symm = ⇑e.symm := by simp [m]
  have hm : (ρ.map e).IsAddHaarMeasure := e.toContinuousLinearEquiv.isAddHaarMeasure_map ρ
  rw [← he, m.map_withDensity, he, he']
  rw [isAddLeftInvariant_eq_smul (ρ.map e) σ,
    ENNReal.smul_def, withDensity_smul_measure]
  apply HasLogConcaveDensity.smul
  apply HasLogConcaveDensity.of_withDensity
  · rw [← he']
    exact hf.comp m.symm.measurable
  · exact hfc.comp_affineMap e.symm.toAffineMap

/-- A finite product of log-concave measures on `ℝ` is a log-concave measure on Euclidean
space. -/
theorem HasLogConcaveDensity.map_toLp_pi {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ}
    [∀ i, SigmaFinite (ν i)] (hν : ∀ i, (ν i).HasLogConcaveDensity volume) :
    ((Measure.pi ν).map (WithLp.toLp 2)).HasLogConcaveDensity
      (volume : Measure (EuclideanSpace ℝ ι)) :=
  (HasLogConcaveDensity.pi hν).map_linearEquiv (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm _

/-- A surjective linear map sends a measure with a log-concave Haar density to a measure
with a log-concave density relative to any Haar measure on the target. This includes
projections onto arbitrary subspaces. -/
theorem HasLogConcaveDensity.map_linearMap (hμ : μ.HasLogConcaveDensity ρ)
    (L : E →ₗ[ℝ] F) (hL : Function.Surjective L) (σ : Measure F) [σ.IsAddHaarMeasure] :
    (μ.map L).HasLogConcaveDensity σ := by
  have : FiniteDimensional ℝ F := Module.Finite.of_surjective L hL
  let A := L.toContinuousLinearMap
  let e := A.linearCoord hL
  have he := hμ.map_linearEquiv e.toLinearEquiv (σ.prod addHaar)
  have heq : (μ.map e).fst = μ.map L := by
    rw [Measure.fst_map_prodMk e.continuous.measurable.fst e.continuous.measurable.snd]
    exact congrArg μ.map (funext (A.linearCoord_apply_fst hL))
  rw [← heq]
  exact he.fst fun _ ha hb ↦ hasPrekopaLeindler_of_isAddHaarMeasure _ ha hb

/-- Surjective affine images, in particular affine bijections, preserve log-concave
Haar densities. -/
theorem HasLogConcaveDensity.map_affineMap (hμ : μ.HasLogConcaveDensity ρ)
    (A : E →ᵃ[ℝ] F) (hA : Function.Surjective A) (σ : Measure F) [σ.IsAddHaarMeasure] :
    (μ.map A).HasLogConcaveDensity σ := by
  have hL := A.linear_surjective_iff.mpr hA
  have : FiniteDimensional ℝ F := Module.Finite.of_surjective A.linear hL
  have h := (hμ.map_linearMap A.linear hL σ).map_add_right (A 0)
  rw [map_map (by fun_prop) A.linear.continuous_of_finiteDimensional.measurable] at h
  rw [A.decomp]
  simpa only [Pi.add_def, Function.comp_def] using h

/-- **A finite measure with a log-concave Haar density has an exponential moment**: there is
`c > 0` such that `x ↦ exp (c * ‖x‖)` is integrable. -/
theorem HasLogConcaveDensity.exists_integrable_exp_mul_norm [IsFiniteMeasure μ]
    (hμ : μ.HasLogConcaveDensity ρ) : ∃ c, 0 < c ∧ Integrable (fun x ↦ Real.exp (c * ‖x‖)) μ := by
  obtain ⟨f, hf, hfc, rfl⟩ := hμ
  have htop : ∫⁻ x, f x ∂ρ ≠ ∞ := isFiniteMeasure_withDensity_iff.1 inferInstance
  rcases eq_or_ne (∫⁻ x, f x ∂ρ) 0 with h0 | h0
  · rw [lintegral_eq_zero_iff hf] at h0
    rw [withDensity_congr_ae h0, withDensity_zero]
    exact ⟨1, one_pos, integrable_zero_measure⟩
  obtain ⟨A, b, hA, hb, hfb⟩ := hfc.exists_le_mul_exp_neg_mul_norm h0 htop
  refine ⟨b / 2, half_pos hb, (by fun_prop : Continuous fun x : E ↦ Real.exp (b / 2 * ‖x‖))
    |>.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le),
    lintegral_withDensity_eq_lintegral_mul _ hf (by fun_prop)]
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (A * Real.exp (-(b / 2 * ‖x‖))) ∂ρ := by
        refine lintegral_mono fun x ↦ ?_
        rw [Pi.mul_apply]
        grw [hfb x, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring_nf))
    _ < ∞ := ((integrable_exp_neg_mul_norm ρ (half_pos hb)).const_mul A).lintegral_lt_top

/-- **A finite measure with a log-concave Haar density has moments of every order**: the identity
is in `Lᵖ` for every finite `p`.

The proof adapts Mathlib's `ProbabilityTheory.IsGaussian.memLp_id`
(`Mathlib/Probability/Distributions/Gaussian/Fernique.lean`), with the exponential moment of `‖x‖`
in place of that of `‖x‖ ^ 2`. -/
theorem HasLogConcaveDensity.memLp_id [IsFiniteMeasure μ] (hμ : μ.HasLogConcaveDensity ρ)
    (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp id p μ := by
  obtain ⟨c, hc, hint⟩ := hμ.exists_integrable_exp_mul_norm
  have hneg := integrable_exp_mul_of_ge (μ := μ) (X := fun x : E ↦ ‖x‖) (-c) 0 (by linarith)
    (by fun_prop) (.of_forall fun x ↦ norm_nonneg x)
  have h0 := hneg.Ioo_subset_interior_integrableExpSet hint ⟨neg_lt_zero.2 hc, hc⟩
  lift p to NNReal using hp
  exact (memLp_norm_iff aestronglyMeasurable_id).1
    (ProbabilityTheory.memLp_of_mem_interior_integrableExpSet h0 p)

/-- The squared norm is square integrable under a finite measure with a log-concave Haar density. -/
theorem HasLogConcaveDensity.memLp_norm_sq [IsFiniteMeasure μ] (hμ : μ.HasLogConcaveDensity ρ) :
    MemLp (fun x ↦ ‖x‖ ^ 2) 2 μ :=
  (memLp_two_iff_integrable_sq (by fun_prop)).2 <|
    ((hμ.memLp_id 4 (by norm_num)).integrable_norm_pow four_ne_zero).congr <|
      .of_forall fun x ↦ by simp [← pow_mul]

end MeasureTheory.Measure

/-! ### Isotropic position -/

namespace MeasureTheory.Measure

open ProbabilityTheory TauCeti
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ ρ : Measure V} [ρ.IsAddHaarMeasure]

/-- **The covariance of a log-concave measure is positive definite.** A nonzero finite measure
with a log-concave Haar density has `0 < covarianceBilin μ u u` for every `u ≠ 0`. -/
theorem HasLogConcaveDensity.covarianceBilin_self_pos [IsFiniteMeasure μ]
    (hμ : μ.HasLogConcaveDensity ρ) (hμ0 : μ ≠ 0) {u : V} (hu : u ≠ 0) :
    0 < covarianceBilin μ u u := by
  have h2 := hμ.memLp_id 2 (by norm_num)
  obtain ⟨f, -, -, rfl⟩ := hμ
  rw [covarianceBilin_self h2]
  exact variance_inner_pos_of_absolutelyContinuous (ρ := ρ) hμ0 aemeasurable_id
    (by rw [Measure.map_id]; exact withDensity_absolutelyContinuous ρ f) hu (h2.const_inner u)

/-- **Isotropic position of a log-concave probability measure.** A probability measure with a
log-concave Haar density has an affine image that is isotropic, that is, centred with the identity
as covariance operator, and that still has a log-concave Haar density. Such an image is unique up
to a linear isometry
(`TauCeti.IsCenteredWithCovariance.exists_linearIsometryEquiv_comp_eq_of_map`). -/
theorem HasLogConcaveDensity.exists_affineEquiv_isCenteredWithCovariance_id
    [IsProbabilityMeasure μ] (hμ : μ.HasLogConcaveDensity ρ) :
    ∃ T : V ≃ᵃ[ℝ] V, IsCenteredWithCovariance id LinearMap.id (μ.map T) ∧
      (μ.map T).HasLogConcaveDensity ρ := by
  have h2 := hμ.memLp_id 2 (by norm_num)
  obtain ⟨T, hT⟩ := (exists_affineEquiv_isCenteredWithCovariance_id_iff h2).2 fun u hu ↦ by
    have h := hμ.covarianceBilin_self_pos (IsProbabilityMeasure.ne_zero μ) hu
    rw [covarianceBilin_self h2] at h
    exact h
  have hTc : Continuous T := T.toAffineMap.continuous_of_finiteDimensional
  exact ⟨T, (isCenteredWithCovariance_id_map_iff hTc.aemeasurable).2 hT,
    hμ.map_affineMap T.toAffineMap T.surjective ρ⟩

end MeasureTheory.Measure
