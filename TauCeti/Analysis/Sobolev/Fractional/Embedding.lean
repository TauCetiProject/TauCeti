/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.Sobolev.Fractional.Basic
public import TauCeti.Topology.MetricSpace.Plump

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Covering.Besicovitch
import TauCeti.MeasureTheory.Covering.MovingBall
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Integral.Average.Telescoping
import TauCeti.MeasureTheory.Integral.Average.Tendsto
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Haar.Plump
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The supercritical fractional Sobolev embedding on plump sets

Let `E` be a real normed space of finite dimension `n` with an additive Haar measure `μ`, and let
`s` be a plump subset of `E` up to the scale `R > 0` with ratio `δ > 0`: for `x ∈ s` and
`0 < r ≤ R` the set `B(x, r) ∩ s` contains a ball of radius `δ r`. For `1 ≤ p < ∞` and a smoothness
`t > n / p` this file bounds the essential supremum of `f` on `s`,

`‖f‖_∞ ≤ C₀ (δ R) ^ (-n / p) ‖f‖ₚ + C₁ δ ^ (-2 n / p) R ^ (t - n / p) [f]_{t,p}`,

by the `Lᵖ` norm and the fractional seminorm of `f` over `s`. The constants depend only on `p`, `t`,
`n` and the measure of the unit ball, and are explicit. Nothing else is asked of `s`; in particular
it need not be open, bounded or connected, and the functions take values in any normed group.

The bound comes from a representation of Lebesgue values. For `x ∈ s` choose balls
`Bₖ ⊆ B(x, 2⁻ᵏ R) ∩ s` of radius `2⁻ᵏ δ R`. Let first `f` take values in a real Banach space, let
`f` be integrable on `B(x, R) ∩ s`, and let `H (y, z) • (f y - f z)` be integrable on `s × s`, for
the kernel `H` below. If `f` has the Lebesgue value `v` at `x`, the averages of `f` over `Bₖ`
converge to `v`, and telescoping gives

`v = ∫ G y • f y dy + ∫∫ H (y, z) • (f y - f z) dy dz`,

where `G` is the normalised indicator of `B₀` and `H = ∑ₖ (|Bₖ₊₁| |Bₖ|)⁻¹ 1_{Bₖ₊₁ × Bₖ}` off the
diagonal. The kernels depend only on `x` and the set, not on `f`, its values or the exponents. On
`Bₖ₊₁ × Bₖ` the distance `‖y - z‖` is less than `2 · 2⁻ᵏ R`, so the weighted `L^q` seminorm of `H`,
for `q` conjugate to `p`, is bounded by a geometric series with ratio `2 ^ (-(t - n / p))`. This is
where `t > n / p` is used. Hölder's inequality then bounds `v`.

For a function `f` with values in a normed group the representation is applied to the real function
`‖f‖`. It has the Lebesgue value `‖v‖` at `x`, and its energy is at most that of `f`. Both
integrability conditions hold if `f` is in `Lᵖ` and has finite energy; otherwise the right-hand side
of the bound is infinite.

A Lebesgue point of `f` in `s` with value `v` is a point `x ∈ s` such that the average of
`‖f y - v‖` over `B(x, r)`, for the restriction of `μ` to `s`, tends to zero as `r → 0⁺`. At an
interior point of `s`, and so at every point of an open set `s`, this is the usual notion, in which
the average is taken for `μ` itself
(`TauCeti.tendsto_setAverage_ball_restrict_iff_of_mem_nhds`).

## Main statements

* `Set.IsPlump.exists_kernel`: the kernels `G` and `H`, their weighted bounds for all conjugate
  exponents, and the representation of Lebesgue values.
* `Set.IsPlump.enorm_le_add_slobodeckijEnergy`: the bound for the value at a Lebesgue point.
* `Set.IsPlump.eLpNorm_top_le_add_slobodeckijEnergy`: the bound for the essential supremum.
* `Set.IsPlump.memLp_top_of_slobodeckijEnergy_ne_top`: on a plump set, functions in `Lᵖ` of
  finite energy of order `t > n / p` are essentially bounded.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume II*,
  Springer, 2017, 8.5.18–8.5.20 (kernels and pointwise bounds on plump domains).
* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. **136** (2012), 521–573, §8 (the supercritical case).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {R δ : ℝ} {x : E}
  {c : ℕ → E}

section Geometry

omit [NormedSpace ℝ E] in
private theorem norm_sub_lt_of_mem (hR : 0 < R)
    (hc : ∀ k, ball (c k) (δ * (R * (1 / 2) ^ k)) ⊆ ball x (R * (1 / 2) ^ k) ∩ s) {k : ℕ}
    {z : E × E} (hz : z ∈ ball (c (k + 1)) (δ * (R * (1 / 2) ^ (k + 1))) ×ˢ
      ball (c k) (δ * (R * (1 / 2) ^ k))) :
    ‖z.1 - z.2‖ < 2 * (R * (1 / 2) ^ k) := by
  have h₁ := mem_ball_iff_norm.1 (hc (k + 1) hz.1).1
  have h₂ := mem_ball_iff_norm.1 (hc k hz.2).1
  have h₃ : R * (1 / 2 : ℝ) ^ (k + 1) ≤ R * (1 / 2) ^ k := by
    gcongr R * ?_
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) k.le_succ
  calc ‖z.1 - z.2‖ = ‖(z.1 - x) - (z.2 - x)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖z.1 - x‖ + ‖z.2 - x‖ := norm_sub_le _ _
    _ < 2 * (R * (1 / 2) ^ k) := by linarith

/-- The powers of the scales in the `k`-th summand combine to a geometric sequence. -/
private theorem rpow_mul_rpow_mul_rpow_eq (hR : 0 < R) (hδ : 0 < δ) (t a : ℝ) (k : ℕ) :
    (2 * (R * (1 / 2) ^ k)) ^ (t + a) *
        ((δ * (R * (1 / 2) ^ (k + 1))) ^ (-a) * (δ * (R * (1 / 2) ^ k)) ^ (-a)) =
      2 ^ (t + 2 * a) * (δ ^ (-(2 * a)) * R ^ (t - a)) * ((1 / 2) ^ (t - a)) ^ k := by
  have h2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hlog (k : ℕ) : Real.log (R * (1 / 2) ^ k) = Real.log R - k * Real.log 2 := by
    rw [Real.log_mul hR.ne' (by positivity), Real.log_pow, h2]
    ring
  rw [Real.rpow_def_of_pos (by positivity : 0 < 2 * (R * (1 / 2) ^ k)),
    Real.rpow_def_of_pos (by positivity : 0 < δ * (R * (1 / 2) ^ (k + 1))),
    Real.rpow_def_of_pos (by positivity : 0 < δ * (R * (1 / 2) ^ k)),
    Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hδ, Real.rpow_def_of_pos hR,
    Real.rpow_def_of_pos one_half_pos, ← Real.exp_natCast_mul]
  simp only [← Real.exp_add]
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_mul hδ.ne' (by positivity),
    Real.log_mul hδ.ne' (by positivity), hlog, hlog, h2]
  congr 1
  push_cast
  ring

end Geometry

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Kernel

/-- For the restriction of a Haar measure to `s`, the power `-1 / p` of the measure of a ball of
radius `r` inside `s` is `r ^ (-n / p)` times that of the unit ball, in dimension `n`. -/
private theorem restrict_ball_rpow_neg_one_div (μ : Measure E) [μ.IsAddHaarMeasure] {y : E} {r : ℝ}
    (hr : 0 < r) (hs : ball y r ⊆ s) (p : ℝ) :
    μ.restrict s (ball y r) ^ (-(1 / p)) =
      ENNReal.ofReal (μ.real (ball 0 1) ^ (-(1 / p)) * r ^ (-(finrank ℝ E / p))) := by
  rw [Measure.restrict_eq_self μ hs, ← ofReal_measureReal measure_ball_lt_top.ne,
    ENNReal.ofReal_rpow_of_pos (measureReal_ball_pos μ y hr),
    μ.addHaar_real_ball_rpow_of_finrank_mul_eq y hr (s := -(finrank ℝ E / p)) (by ring), mul_comm]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem telescopingKernel_ball_ne_top (μ : Measure E) [μ.IsAddHaarMeasure] (hR : 0 < R)
    (hδ : 0 < δ)
    (hc : ∀ k, ball (c k) (δ * (R * (1 / 2) ^ k)) ⊆ ball x (R * (1 / 2) ^ k) ∩ s) {z : E × E}
    (hz : z.1 ≠ z.2) :
    (μ.restrict s).telescopingKernel (fun k ↦ ball (c k) (δ * (R * (1 / 2) ^ k))) z ≠ ∞ := by
  refine Measure.telescopingKernel_ne_top (fun k ↦ ?_) ?_
  · rw [Measure.restrict_eq_self μ ((hc k).trans inter_subset_right)]
    exact (measure_ball_pos μ _ (by positivity)).ne'
  · have h : ∀ᶠ k : ℕ in atTop, 2 * (R * (1 / 2 : ℝ) ^ k) < ‖z.1 - z.2‖ :=
      ((tendsto_nhds_of_tendsto_nhdsWithin
        (tendsto_mul_pow_nhdsGT_zero hR one_half_pos one_half_lt_one)).const_mul 2
        ).eventually_lt_const (by simpa [sub_eq_zero] using hz)
    rw [← Nat.cofinite_eq_atTop] at h
    exact (eventually_cofinite.1 h).subset fun k hk ↦ not_lt.2 (norm_sub_lt_of_mem hR hc hk).le

/-- The weighted bound for the telescoping kernel of the chosen balls. -/
private theorem eLpNorm_rpow_mul_telescopingKernel_ball_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (hR : 0 < R) (hδ : 0 < δ)
    (hc : ∀ k, ball (c k) (δ * (R * (1 / 2) ^ k)) ⊆ ball x (R * (1 / 2) ^ k) ∩ s)
    {p q : ℝ≥0∞} [p.HolderConjugate q] {t : ℝ} (ht : finrank ℝ E / p.toReal < t) :
    eLpNorm (fun z : E × E ↦ ‖z.1 - z.2‖ ^ (t + finrank ℝ E / p.toReal) *
        ((μ.restrict s).telescopingKernel (fun k ↦ ball (c k) (δ * (R * (1 / 2) ^ k))) z).toReal)
        q ((μ.restrict s).prod (μ.restrict s)) ≤
      ENNReal.ofReal (μ.real (ball 0 1) ^ (-(2 / p.toReal)) *
        (2 ^ (t + 2 * (finrank ℝ E / p.toReal)) / (1 - (1 / 2) ^ (t - finrank ℝ E / p.toReal))) *
        (δ ^ (-(2 * (finrank ℝ E / p.toReal))) * R ^ (t - finrank ℝ E / p.toReal))) := by
  set a : ℝ := finrank ℝ E / p.toReal with ha
  have ha0 : 0 ≤ a := by positivity
  have hr (k : ℕ) : 0 < δ * (R * (1 / 2 : ℝ) ^ k) := by positivity
  have hcs (k : ℕ) : ball (c k) (δ * (R * (1 / 2) ^ k)) ⊆ s := (hc k).trans inter_subset_right
  have hx0 : (0 : ℝ) ≤ (1 / 2) ^ (t - a) := by positivity
  have hx1 : (1 / 2 : ℝ) ^ (t - a) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.2 ht)
  refine (Measure.eLpNorm_mul_telescopingKernel_le (p := p)
    (W := fun k ↦ ENNReal.ofReal ((2 * (R * (1 / 2) ^ k)) ^ (t + a)))
    (fun k ↦ measurableSet_ball.nullMeasurableSet)
    (fun k ↦ (Measure.restrict_eq_self μ (hcs k)).trans_ne (measure_ball_pos μ _ (hr k)).ne')
    (fun k ↦ measure_ball_lt_top.ne) (AEMeasurable.aestronglyMeasurable (by fun_prop))
    fun k ↦ .of_forall fun z hz ↦ ?_).trans_eq ?_
  · rw [Real.eNorm_eq_ofReal (by positivity)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
      (norm_sub_lt_of_mem hR hc hz).le (by linarith))
  -- The `k`-th summand is a term of a geometric series.
  have hκ : 0 < μ.real (ball (0 : E) 1) := measureReal_ball_pos μ 0 one_pos
  have hterm (k : ℕ) : ENNReal.ofReal ((2 * (R * (1 / 2) ^ k)) ^ (t + a)) *
      (μ.restrict s (ball (c (k + 1)) (δ * (R * (1 / 2) ^ (k + 1)))) *
        μ.restrict s (ball (c k) (δ * (R * (1 / 2) ^ k)))) ^ (-(1 / p.toReal)) =
      ENNReal.ofReal (μ.real (ball 0 1) ^ (-(2 / p.toReal)) *
        (2 ^ (t + 2 * a) * (δ ^ (-(2 * a)) * R ^ (t - a))) * ((1 / 2) ^ (t - a)) ^ k) := by
    have hκ2 : μ.real (ball (0 : E) 1) ^ (-(2 / p.toReal)) =
        μ.real (ball (0 : E) 1) ^ (-(1 / p.toReal)) *
          μ.real (ball (0 : E) 1) ^ (-(1 / p.toReal)) := by
      rw [← Real.rpow_add hκ]
      congr 1
      ring
    rw [ENNReal.mul_rpow_of_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne,
      restrict_ball_rpow_neg_one_div μ (hr (k + 1)) (hcs (k + 1)),
      restrict_ball_rpow_neg_one_div μ (hr k) (hcs k), ← ha, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), hκ2]
    congr 1
    linear_combination (μ.real (ball (0 : E) 1) ^ (-(1 / p.toReal))) ^ 2 *
      rpow_mul_rpow_mul_rpow_eq hR hδ t a k
  rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
    ((summable_geometric_of_lt_one hx0 hx1).mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one hx0 hx1]
  congr 1
  ring

/-- The representation of a Lebesgue value for the chosen balls. -/
private theorem eq_integral_add_integral_telescopingKernel_ball (μ : Measure E)
    [μ.IsAddHaarMeasure] (hR : 0 < R) (hδ : 0 < δ)
    (hc : ∀ k, ball (c k) (δ * (R * (1 / 2) ^ k)) ⊆ ball x (R * (1 / 2) ^ k) ∩ s)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {v : F}
    (hf : IntegrableOn f (ball x R) (μ.restrict s))
    (hH : Integrable (fun z : E × E ↦ ((μ.restrict s).telescopingKernel
      (fun k ↦ ball (c k) (δ * (R * (1 / 2) ^ k))) z).toReal • (f z.1 - f z.2))
      ((μ.restrict s).prod (μ.restrict s)))
    (hv : Tendsto (fun r ↦ ⨍ y in ball x r, ‖f y - v‖ ∂μ.restrict s) (𝓝[>] 0) (𝓝 0)) :
    v = ⨍ y in ball (c 0) (δ * R), f y ∂μ.restrict s +
      ∫ z, ((μ.restrict s).telescopingKernel
        (fun k ↦ ball (c k) (δ * (R * (1 / 2) ^ k))) z).toReal • (f z.1 - f z.2)
          ∂(μ.restrict s).prod (μ.restrict s) := by
  have hle (k : ℕ) : R * (1 / 2 : ℝ) ^ k ≤ R :=
    mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hfin : ∫⁻ z, (μ.restrict s).telescopingKernel
      (fun k ↦ ball (c k) (δ * (R * (1 / 2) ^ k))) z * ‖f z.1 - f z.2‖ₑ
        ∂(μ.restrict s).prod (μ.restrict s) ≠ ∞ := by
    refine ne_of_eq_of_ne (lintegral_congr fun z ↦ ?_) (hasFiniteIntegral_iff_eNorm.1 hH.2).ne
    rcases eq_or_ne z.1 z.2 with hz | hz
    · simp [hz]
    · rw [eNorm_smul, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (telescopingKernel_ball_ne_top μ hR hδ hc hz)]
  have h := eq_setAverage_add_integral_telescopingKernel
    (B := fun k ↦ ball (c k) (δ * (R * (1 / 2) ^ k))) (v := v)
    (fun k ↦ measurableSet_ball.nullMeasurableSet)
    (fun k ↦ (Measure.restrict_eq_self μ ((hc k).trans inter_subset_right)).trans_ne
      (measure_ball_pos μ _ (by positivity)).ne')
    (fun k ↦ measure_ball_lt_top.ne)
    (fun k ↦ hf.mono_set (((hc k).trans inter_subset_left).trans (ball_subset_ball (hle k)))) hfin
    (tendsto_average_restrict_ball_of_tendsto_average_norm_sub hδ
      (tendsto_mul_pow_nhdsGT_zero hR one_half_pos one_half_lt_one) (.of_forall hc)
      ⟨ball x R, ball_mem_nhds x hR, hf⟩ hv)
  simpa only [pow_zero, mul_one] using h

/-- **Kernels for fractional differences on plump sets.** Let `μ` be an additive Haar measure on a
real normed space `E` of finite dimension `n`, let `s` be plump up to the scale `R > 0` with ratio
`δ > 0`, and let `x ∈ s`. There are measurable kernels `G` on `E` and `H` on `E × E` with the
following properties, in which all integrals are over `s`.

* For conjugate exponents `p` and `q`, the `L^q` seminorm of `G` is at most
  `μ(B(0, 1)) ^ (-1 / p) (δ R) ^ (-n / p)`.
* For conjugate exponents `p` and `q` and `t > n / p`, the `L^q` seminorm of
  `‖y - z‖ ^ (t + n / p) H (y, z)` is at most
  `μ(B(0, 1)) ^ (-2 / p) 2 ^ (t + 2 n / p) / (1 - 2 ^ (-(t - n / p)))` times
  `δ ^ (-2 n / p) R ^ (t - n / p)`.
* If `f`, with values in a real Banach space, is integrable on `B(x, R) ∩ s`, if
  `H (y, z) • (f y - f z)` is integrable, and if the averages of `‖f y - v‖` over `B(x, r) ∩ s` tend
  to zero as `r → 0⁺`, then `v = ∫ G y • f y + ∫∫ H (y, z) • (f y - f z)`.

The kernels do not depend on the exponents, the function or the Banach space. -/
theorem _root_.Set.IsPlump.exists_kernel (hs : s.IsPlump R δ) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hR : 0 < R) (hδ : 0 < δ) (hx : x ∈ s) :
    ∃ (G : E → ℝ) (H : E × E → ℝ), Measurable G ∧ Measurable H ∧
      (∀ (p q : ℝ≥0∞) [p.HolderConjugate q], eLpNorm G q (μ.restrict s) ≤
        ENNReal.ofReal (μ.real (ball 0 1) ^ (-(1 / p.toReal)) *
          (δ * R) ^ (-(finrank ℝ E / p.toReal)))) ∧
      (∀ (p q : ℝ≥0∞) [p.HolderConjugate q] (t : ℝ), finrank ℝ E / p.toReal < t →
        eLpNorm (fun z ↦ ‖z.1 - z.2‖ ^ (t + finrank ℝ E / p.toReal) * H z) q
            ((μ.restrict s).prod (μ.restrict s)) ≤
          ENNReal.ofReal (μ.real (ball 0 1) ^ (-(2 / p.toReal)) *
            (2 ^ (t + 2 * (finrank ℝ E / p.toReal)) /
              (1 - (1 / 2) ^ (t - finrank ℝ E / p.toReal))) *
            (δ ^ (-(2 * (finrank ℝ E / p.toReal))) * R ^ (t - finrank ℝ E / p.toReal)))) ∧
      ∀ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : E → F) (v : F),
        IntegrableOn f (ball x R) (μ.restrict s) →
        Integrable (fun z ↦ H z • (f z.1 - f z.2)) ((μ.restrict s).prod (μ.restrict s)) →
        Tendsto (fun r ↦ ⨍ y in ball x r, ‖f y - v‖ ∂μ.restrict s) (𝓝[>] 0) (𝓝 0) →
        v = ∫ y, G y • f y ∂μ.restrict s +
          ∫ z, H z • (f z.1 - f z.2) ∂(μ.restrict s).prod (μ.restrict s) := by
  choose c hc using fun k : ℕ ↦ hs.exists_ball_subset hx (r := R * (1 / 2) ^ k) (by positivity)
    (mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num)))
  have hB₀ : ball (c 0) (δ * R) ⊆ s := by simpa using (hc 0).trans inter_subset_right
  have hpos : 0 < δ * R := by positivity
  refine ⟨((μ.restrict s).real (ball (c 0) (δ * R)))⁻¹ • (ball (c 0) (δ * R)).indicator 1,
    fun z ↦ ((μ.restrict s).telescopingKernel
      (fun k ↦ ball (c k) (δ * (R * (1 / 2) ^ k))) z).toReal,
    (measurable_one.indicator measurableSet_ball).const_smul _,
    (Measure.measurable_telescopingKernel fun k ↦ measurableSet_ball).ennreal_toReal,
    fun p q _ ↦ ?_, fun p q _ t ht ↦ eLpNorm_rpow_mul_telescopingKernel_ball_le μ hR hδ hc ht,
    fun F _ _ _ f v hf hH hv ↦ ?_⟩
  · exact ((eLpNorm_measureReal_inv_smul_indicator_one_eq_rpow (p := p)
      measurableSet_ball.nullMeasurableSet
      ((Measure.restrict_eq_self μ hB₀).trans_ne (measure_ball_pos μ _ hpos).ne')
      measure_ball_lt_top.ne).trans (restrict_ball_rpow_neg_one_div μ hpos hB₀ _)).le
  · have hG : (fun y ↦ (((μ.restrict s).real (ball (c 0) (δ * R)))⁻¹ •
        (ball (c 0) (δ * R)).indicator (1 : E → ℝ)) y • f y) = (ball (c 0) (δ * R)).indicator
          fun y ↦ ((μ.restrict s).real (ball (c 0) (δ * R)))⁻¹ • f y := by
      ext y
      by_cases hy : y ∈ ball (c 0) (δ * R) <;> simp [hy]
    rw [hG, integral_indicator measurableSet_ball, integral_smul, ← setAverage_eq]
    exact eq_integral_add_integral_telescopingKernel_ball μ hR hδ hc hf hH hv

end Kernel

section Embedding

variable {F : Type*} [NormedAddCommGroup F] {f : E → F} {v : F} {p : ℝ≥0∞} {t : ℝ}

/-- **Pointwise bound by the fractional energy.** Let `μ` be an additive Haar measure on a real
normed space of finite dimension `n`, let `s` be plump up to the scale `R > 0` with ratio `δ > 0`,
and let `1 ≤ p < ∞` and `t > n / p`. If `x ∈ s` is a Lebesgue point of `f` for the restriction of
`μ` to `s`, with value `v`, then `‖v‖` is at most
`μ(B(0, 1)) ^ (-1 / p) (δ R) ^ (-n / p) ‖f‖ₚ` plus
`μ(B(0, 1)) ^ (-2 / p) 2 ^ (t + 2 n / p) / (1 - 2 ^ (-(t - n / p)))` times
`δ ^ (-2 n / p) R ^ (t - n / p) [f]_{t,p}`, with the norm and the energy taken over `s`. -/
theorem _root_.Set.IsPlump.enorm_le_add_slobodeckijEnergy (hs : s.IsPlump R δ) (μ : Measure E)
    [μ.IsAddHaarMeasure] (hR : 0 < R) (hδ : 0 < δ) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (ht : finrank ℝ E / p.toReal < t) (hx : x ∈ s)
    (hv : Tendsto (fun r ↦ ⨍ y in ball x r, ‖f y - v‖ ∂μ.restrict s) (𝓝[>] 0) (𝓝 0)) :
    ‖v‖ₑ ≤ ENNReal.ofReal (μ.real (ball 0 1) ^ (-(1 / p.toReal)) *
          (δ * R) ^ (-(finrank ℝ E / p.toReal))) * eLpNorm f p (μ.restrict s) +
      ENNReal.ofReal (μ.real (ball 0 1) ^ (-(2 / p.toReal)) *
          (2 ^ (t + 2 * (finrank ℝ E / p.toReal)) / (1 - (1 / 2) ^ (t - finrank ℝ E / p.toReal))) *
          (δ ^ (-(2 * (finrank ℝ E / p.toReal))) * R ^ (t - finrank ℝ E / p.toReal))) *
        slobodeckijEnergy (μ.restrict s) t p f ^ (1 / p.toReal) := by
  have hκ : 0 < μ.real (ball (0 : E) 1) := measureReal_ball_pos μ 0 one_pos
  have hpR : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp).ne' hp'
  have hx1 : 0 < 1 - (1 / 2 : ℝ) ^ (t - finrank ℝ E / p.toReal) :=
    sub_pos.2 (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.2 ht))
  -- Both coefficients are positive, so an infinite norm or energy leaves nothing to prove.
  by_cases hfp : eLpNorm f p (μ.restrict s) = ∞
  · rw [hfp, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', top_add]
    exact le_top
  by_cases hE : slobodeckijEnergy (μ.restrict s) t p f = ∞
  · rw [hE, ENNReal.top_rpow_of_pos (one_div_pos.2 hpR),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', add_top]
    exact le_top
  have := ENNReal.HolderConjugate.conjExponent hp
  obtain ⟨G, H, hG, hH, hGq, hHq, hrep⟩ := hs.exists_kernel μ hR hδ hx
  have hfm : AEStronglyMeasurable f (μ.restrict s) := aestronglyMeasurable_of_eLpNorm_ne_top hfp
  have hfl : LocallyIntegrable f (μ.restrict s) := MemLp.locallyIntegrable
    ((memLp_iff_eLpNorm_of_ne_zero (one_pos.trans_le hp).ne').2 (lt_top_iff_ne_top.2 hfp)) hp
  -- The representation is applied to the scalar function `‖f‖`, whose energy is no larger.
  have hEn : slobodeckijEnergy (μ.restrict s) t p (fun y ↦ ‖f y‖) ≤
      slobodeckijEnergy (μ.restrict s) t p f :=
    slobodeckijEnergy_mono_of_ae_enorm_sub_le (.of_forall fun z ↦
      eNorm_le_iff_norm_le.2 (abs_norm_sub_norm_le _ _))
  have hv' := hrep ℝ (fun y ↦ ‖f y‖) ‖v‖ ((hfl.integrableOn_isCompact
      (isCompact_closedBall x R)).mono_set ball_subset_closedBall).norm
    (integrable_smul_sub_of_slobodeckijEnergy_ne_top hp' hH.aestronglyMeasurable hfm.norm
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hHq p p.conjExponent t ht))
      (ne_top_of_le_ne_top hE hEn))
    (lipschitzWith_one_norm.tendsto_setAverage_ball_norm_sub (hfl x) hv)
  rw [← eNorm_norm v, hv']
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    simp only [eNorm_smul, eNorm_norm]
    exact (lintegral_enorm_mul_enorm_le (p := p.conjExponent) (q := p) hG.aestronglyMeasurable
      hfm).trans (mul_le_mul_left (hGq p p.conjExponent) _)
  · refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    simp only [eNorm_smul]
    exact (lintegral_enorm_mul_enorm_sub_le (s := t) (q := p.conjExponent) hp'
      hH.aestronglyMeasurable hfm.norm).trans (mul_le_mul' (hHq p p.conjExponent t ht)
        (ENNReal.rpow_le_rpow hEn (one_div_nonneg.2 hpR.le)))

/-- **Supercritical fractional Sobolev embedding on plump sets.** Let `μ` be an additive Haar
measure on a real normed space of finite dimension `n`, let `s` be plump up to the scale `R > 0`
with ratio `δ > 0`, and let `1 ≤ p < ∞` and `t > n / p`. Then the essential supremum of `‖f‖` over
`s` is at most `μ(B(0, 1)) ^ (-1 / p) (δ R) ^ (-n / p) ‖f‖ₚ` plus
`μ(B(0, 1)) ^ (-2 / p) 2 ^ (t + 2 n / p) / (1 - 2 ^ (-(t - n / p)))` times
`δ ^ (-2 n / p) R ^ (t - n / p) [f]_{t,p}`, with the norm and the energy taken over `s`. -/
theorem _root_.Set.IsPlump.eLpNorm_top_le_add_slobodeckijEnergy (hs : s.IsPlump R δ)
    (μ : Measure E) [μ.IsAddHaarMeasure] (hR : 0 < R) (hδ : 0 < δ) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (ht : finrank ℝ E / p.toReal < t) (f : E → F) :
    eLpNorm f ∞ (μ.restrict s) ≤ ENNReal.ofReal (μ.real (ball 0 1) ^ (-(1 / p.toReal)) *
          (δ * R) ^ (-(finrank ℝ E / p.toReal))) * eLpNorm f p (μ.restrict s) +
      ENNReal.ofReal (μ.real (ball 0 1) ^ (-(2 / p.toReal)) *
          (2 ^ (t + 2 * (finrank ℝ E / p.toReal)) / (1 - (1 / 2) ^ (t - finrank ℝ E / p.toReal))) *
          (δ ^ (-(2 * (finrank ℝ E / p.toReal))) * R ^ (t - finrank ℝ E / p.toReal))) *
        slobodeckijEnergy (μ.restrict s) t p f ^ (1 / p.toReal) := by
  by_cases hfp : eLpNorm f p (μ.restrict s) = ∞
  · have hκ : 0 < μ.real (ball (0 : E) 1) := measureReal_ball_pos μ 0 one_pos
    rw [hfp, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', top_add]
    exact le_top
  rw [eLpNorm_exponent_top (aestronglyMeasurable_of_eLpNorm_ne_top hfp)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  have hfl : LocallyIntegrable f (μ.restrict s) := MemLp.locallyIntegrable
    ((memLp_iff_eLpNorm_of_ne_zero (one_pos.trans_le hp).ne').2 (lt_top_iff_ne_top.2 hfp)) hp
  filter_upwards [Besicovitch.ae_tendsto_average_ball_norm_sub (μ.restrict s) hfl,
    ae_restrict_mem₀ (hs.nullMeasurableSet μ hR hδ)] with x hx hxs
  exact hs.enorm_le_add_slobodeckijEnergy μ hR hδ hp hp' ht hxs hx

/-- On a set that is plump up to a scale `R > 0` with ratio `δ > 0`, in dimension `n`, a function in
`Lᵖ` with finite fractional energy of order `t > n / p`, where `1 ≤ p < ∞`, is essentially
bounded. -/
theorem _root_.Set.IsPlump.memLp_top_of_slobodeckijEnergy_ne_top (hs : s.IsPlump R δ)
    (μ : Measure E) [μ.IsAddHaarMeasure] (hR : 0 < R) (hδ : 0 < δ) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (ht : finrank ℝ E / p.toReal < t) (hf : MemLp f p (μ.restrict s))
    (hE : slobodeckijEnergy (μ.restrict s) t p f ≠ ∞) :
    MemLp f ∞ (μ.restrict s) :=
  (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 <|
    (hs.eLpNorm_top_le_add_slobodeckijEnergy μ hR hδ hp hp' ht f).trans_lt <|
      ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 ENNReal.toReal_nonneg) hE)⟩

end Embedding

end TauCeti
