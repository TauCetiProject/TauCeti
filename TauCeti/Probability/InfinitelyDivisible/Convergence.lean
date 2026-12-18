/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Representation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Convergence of infinitely divisible laws through their triplets

Laws `μ n` with Lévy–Khintchine triplets `T n = (b n, σ² n, ν n)` converge weakly to a law with
triplet `T₀ = (b₀, σ₀², ν₀)`, whose Lévy measure does not charge `{|x| = 1}`, exactly when

* the Lévy measures converge away from the origin (`TauCeti.TendstoAwayFromZero`): the integrals
  of bounded continuous functions vanishing on a neighbourhood of `0` converge;
* the truncated second moments `σ² + ∫_{|x| ≤ 1} x² dν` (`TauCeti.LevyTriplet.truncVar`)
  converge;
* the drifts converge.

The proof runs through the finite measures `T.sincMeasure = (σ² / 6) δ₀ + (1 - sinc x) ν(dx)` of
`TauCeti.LevyTriplet.sincMeasure`. The first two conditions are equivalent to weak convergence of
these measures (`TauCeti.LevyTriplet.tendsto_sincFiniteMeasure_iff`): near the origin
`1 - sinc x` is `x² / 6` up to `o(x²)`, so there the sinc measures weigh a sixth of the
truncated second moment, while away from the origin they are the Lévy measures with a bounded
continuous density. Weak convergence of the laws gives locally uniform convergence of the
exponents, hence weak convergence of the sinc measures through their characteristic functions.
Conversely, every exponent is a drift term plus the integral of a bounded continuous kernel
against the sinc measure (`TauCeti.LevyTriplet.exponent_eq_integral_sincLevyKernel`), so weak
convergence of the sinc measures and of the drifts gives pointwise convergence of the
characteristic functions. The hypothesis on `{|x| = 1}` enters only through the truncation
`x 1{|x| ≤ 1}`: by the portmanteau theorem away from the origin
(`TauCeti.TendstoAwayFromZero.tendsto_measureReal_of_null_frontier`), the Lévy masses of
`{x > 1}`, `{x < -1}` and `{|x| > 1}` converge.

## Main definitions

* `TauCeti.TendstoAwayFromZero ν ν₀`: the measures `ν n` converge to `ν₀` away from the origin.
* `TauCeti.LevyTriplet.truncVar T`: the truncated second moment `σ² + ∫_{[-1, 1]} x² dν`.
* `TauCeti.LevyTriplet.sincFiniteMeasure T`: the sinc measure of `T` as a finite measure.

## Main results

* `TauCeti.TendstoAwayFromZero.tendsto_measureReal_of_null_frontier`: convergence away from the
  origin gives convergence of the masses of the continuity sets of the limit that stay away from
  the origin.
* `TauCeti.LevyTriplet.tendsto_sincFiniteMeasure_iff`: weak convergence of the sinc measures is
  convergence of the Lévy measures away from the origin together with convergence of the
  truncated second moments.
* `TauCeti.tendsto_iff_levyTriplet`: weak convergence of infinitely divisible laws through their
  triplets.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Theorem 7.7(ii),
  p. 152, with the truncation level `h = 1`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

/-- Measures `ν n` on `ℝ` **converge to `ν₀` away from the origin** when `∫ f dν n → ∫ f dν₀` for
every bounded continuous `f` vanishing on a neighbourhood of `0`. The measures may have infinite
mass near `0`, as Lévy measures do. This replaces the vague convergence on `[-∞, ∞] ∖ {0}` of
Kallenberg, *Foundations of Modern Probability*, Theorem 7.7, and avoids the extended line. -/
def TendstoAwayFromZero (ν : ℕ → Measure ℝ) (ν₀ : Measure ℝ) : Prop :=
  ∀ f : ℝ →ᵇ ℝ, (∃ ε > 0, ∀ x, |x| < ε → f x = 0) →
    Tendsto (fun n ↦ ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂ν₀))

/-- Unfolding `TauCeti.TendstoAwayFromZero`. -/
theorem tendstoAwayFromZero_iff {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ} :
    TendstoAwayFromZero ν ν₀ ↔ ∀ f : ℝ →ᵇ ℝ, (∃ ε > 0, ∀ x, |x| < ε → f x = 0) →
      Tendsto (fun n ↦ ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂ν₀)) :=
  Iff.rfl

namespace TendstoAwayFromZero

variable {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ}

/-- Convergence away from the origin, for a bounded continuous function given as a function. -/
theorem tendsto_integral (h : TendstoAwayFromZero ν ν₀) {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) {ε : ℝ} (hε : 0 < ε) (hf0 : ∀ x, |x| < ε → f x = 0) :
    Tendsto (fun n ↦ ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂ν₀)) :=
  h (.ofNormedAddCommGroup f hf C hC) ⟨ε, hε, hf0⟩

/-- **The portmanteau theorem away from the origin.** Let the measures `ν n` and `ν₀` be finite on
`{x | r ≤ |x|}` for some `r > 0`. If `ν n → ν₀` away from the origin, then `ν n s → ν₀ s` for
every measurable set `s` which lies in `{x | ρ ≤ |x|}` for some `ρ > r` and whose frontier is
`ν₀`-null. -/
theorem tendsto_measureReal_of_null_frontier (h : TendstoAwayFromZero ν ν₀) {r ρ : ℝ} (hr : 0 < r)
    (hrρ : r < ρ) (hν : ∀ n, ν n {x | r ≤ |x|} ≠ ∞) (hν₀ : ν₀ {x | r ≤ |x|} ≠ ∞) {s : Set ℝ}
    (hs : MeasurableSet s) (hsρ : s ⊆ {x | ρ ≤ |x|}) (hfr : ν₀ (frontier s) = 0) :
    Tendsto (fun n ↦ (ν n).real s) atTop (𝓝 (ν₀.real s)) := by
  -- Weight by `w = 1 - b`, with `b` a bump equal to `1` on `[-r, r]` and to `0` off `(-ρ, ρ)`.
  let b : ContDiffBump (0 : ℝ) := ⟨r, ρ, hr, hrρ⟩
  set w : ℝ → ℝ := fun x ↦ 1 - b x with hw
  have hw0 (x : ℝ) : 0 ≤ w x := sub_nonneg.2 b.le_one
  have hw1 (x : ℝ) : w x ≤ 1 := sub_le_self _ b.nonneg
  have hwr {x : ℝ} (hx : |x| ≤ r) : w x = 0 := by
    simp [hw, b.one_of_mem_closedBall (by simpa using hx)]
  have hwρ {x : ℝ} (hx : ρ ≤ |x|) : w x = 1 := by
    simp [hw, b.zero_of_le_dist (by simpa using hx)]
  have hwm : Measurable fun x ↦ ENNReal.ofReal (w x) := by fun_prop
  have hsub : s ⊆ {x | r ≤ |x|} := fun x hx ↦ hrρ.le.trans (hsρ hx)
  -- The weighted measures are finite, and agree with the original ones on `s`.
  have hfin (μ : Measure ℝ) (hμ : μ {x | r ≤ |x|} ≠ ∞) :
      IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top hμ ?_)
    rw [← lintegral_indicator_one (measurableSet_le measurable_const (by fun_prop))]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : r ≤ |x|
    · simpa [hx] using hw1 x
    · simp [hx, hwr (not_le.1 hx).le]
  have heq (μ : Measure ℝ) : (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) s = μ s := by
    rw [withDensity_apply _ hs, ← setLIntegral_one]
    exact setLIntegral_congr_fun hs fun x hx ↦ by simp [hwρ (hsρ hx)]
  let m (n : ℕ) : FiniteMeasure ℝ :=
    ⟨(ν n).withDensity fun x ↦ ENNReal.ofReal (w x), hfin _ (hν n)⟩
  let m₀ : FiniteMeasure ℝ := ⟨ν₀.withDensity fun x ↦ ENNReal.ofReal (w x), hfin _ hν₀⟩
  have hm : Tendsto m atTop (𝓝 m₀) := by
    refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
    have hint (μ : Measure ℝ) :
        ∫ x, f x ∂μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) = ∫ x, w x * f x ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul hwm
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul]
    simp only [m, m₀, FiniteMeasure.toMeasure_mk, hint]
    refine h.tendsto_integral (C := ‖f‖) (by fun_prop) (fun x ↦ ?_) hr fun x hx ↦ ?_
    · rw [abs_mul, abs_of_nonneg (hw0 x)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw1 x)).trans
        ((Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm x))
    · simp [hwr hx.le]
  have hfr' : (m₀ : Measure ℝ) (frontier s) = 0 := by
    refine nonpos_iff_eq_zero.1 (le_trans ?_ hfr.le)
    rw [FiniteMeasure.toMeasure_mk, withDensity_apply _ isClosed_frontier.measurableSet,
      ← setLIntegral_one]
    exact setLIntegral_mono measurable_const fun x _ ↦ ENNReal.ofReal_le_one.2 (hw1 x)
  have hlim := FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto hm hfr'
  simp only [m, m₀, FiniteMeasure.toMeasure_mk, heq] at hlim
  exact (ENNReal.tendsto_toReal (ne_top_of_le_ne_top hν₀ (measure_mono hsub))).comp hlim

end TendstoAwayFromZero

namespace LevyTriplet

section Triplet

variable (T : LevyTriplet)

/-- The **truncated second moment** `σ² + ∫_{[-1, 1]} x² dν` of a triplet `T = (b, σ², ν)`: the
second moment of the part of the law built from the Gaussian component and the jumps of size at
most `1`. -/
def truncVar : ℝ :=
  T.gaussVar + ∫ x in Icc (-1) 1, x ^ 2 ∂T.levyMeasure

/-- Unfolding `TauCeti.LevyTriplet.truncVar`. -/
theorem truncVar_def : T.truncVar = T.gaussVar + ∫ x in Icc (-1) 1, x ^ 2 ∂T.levyMeasure :=
  (rfl)

/-- The truncated second moment is nonnegative. -/
theorem truncVar_nonneg : 0 ≤ T.truncVar :=
  add_nonneg T.gaussVar.coe_nonneg (setIntegral_nonneg measurableSet_Icc fun x _ ↦ sq_nonneg x)

private theorem integrable_indicator_one_of_subset {s : Set ℝ} (hs : MeasurableSet s)
    (hs1 : s ⊆ {x | 1 < |x|}) : Integrable (s.indicator (1 : ℝ → ℝ)) T.levyMeasure :=
  (integrable_indicator_iff hs).2 (integrableOn_const ((measure_mono (hs1.trans
    fun x hx ↦ (show 1 < |x| from hx).le)).trans_lt (T.measure_abs_ge_lt_top one_pos)).ne)

private theorem integrable_indicator_sq :
    Integrable ((Icc (-1) 1).indicator fun x : ℝ ↦ x ^ 2) T.levyMeasure :=
  T.integrable_min_one_sq.mono' ((by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).indicator
    measurableSet_Icc).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ Icc (-1) 1
      · have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
        simp [hx, this]
      · simp [hx, sq_nonneg])

/-- The truncated second moment through the integrable weight `min 1 x²`:
`σ² + ∫ min 1 x² dν - ν {x | 1 < |x|}`. -/
theorem truncVar_eq_integral_min_one_sq :
    T.truncVar = T.gaussVar + ∫ x, min 1 (x ^ 2) ∂T.levyMeasure -
      T.levyMeasure.real {x | 1 < |x|} := by
  have hm : MeasurableSet {x : ℝ | 1 < |x|} := measurableSet_lt measurable_const (by fun_prop)
  have hpt : (fun x : ℝ ↦ min 1 (x ^ 2)) =
      fun x ↦ (Icc (-1) 1).indicator (fun x ↦ x ^ 2) x + {x : ℝ | 1 < |x|}.indicator 1 x := by
    funext x
    by_cases hx : |x| ≤ 1
    · have : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, sq_abs x]
      simp [abs_le.1 hx, not_lt.2 hx, this]
    · have h1 : 1 < |x| := not_le.1 hx
      have : 1 ≤ x ^ 2 := by nlinarith [sq_abs x]
      have hI : x ∉ Icc (-1) 1 := fun h ↦ hx (abs_le.2 h)
      simp [h1, this, hI]
  rw [truncVar_def, hpt, integral_add T.integrable_indicator_sq
      (T.integrable_indicator_one_of_subset hm subset_rfl),
    integral_indicator measurableSet_Icc, integral_indicator_one hm]
  ring

/-- The drift correction between the continuous truncation `max (-1) (min x 1)` and
`truncate 1` is `ν {x > 1} - ν {x < -1}`. -/
theorem integral_max_neg_min_sub_truncate_one :
    ∫ x, (max (-1) (min x 1) - Real.truncate 1 x) ∂T.levyMeasure =
      T.levyMeasure.real (Ioi 1) - T.levyMeasure.real (Iio (-1)) := by
  have hpt : (fun x : ℝ ↦ max (-1) (min x 1) - Real.truncate 1 x) =
      fun x ↦ (Ioi 1).indicator 1 x - (Iio (-1)).indicator 1 x := by
    funext x
    rcases lt_or_ge 1 x with h | h
    · have : 1 < |x| := h.trans_le (le_abs_self x)
      simp [h, Real.truncate_of_lt_abs this, h.le, not_lt.2 (by linarith : -1 ≤ x)]
    rcases lt_or_ge x (-1) with h' | h'
    · have : 1 < |x| := by rw [abs_of_neg (by linarith)]; linarith
      simp [h', Real.truncate_of_lt_abs this, not_lt.2 h, h'.le]
    · simp [Real.truncate_of_abs_le (abs_le.2 ⟨h', h⟩), not_lt.2 h, not_lt.2 h', h, h']
  have hIoi : Ioi (1 : ℝ) ⊆ {x | 1 < |x|} := fun x hx ↦ (mem_Ioi.1 hx).trans_le (le_abs_self x)
  have hIio : Iio (-1 : ℝ) ⊆ {x | 1 < |x|} := fun x hx ↦ by
    rw [mem_ofPred_eq, abs_of_neg (by linarith [mem_Iio.1 hx])]; linarith [mem_Iio.1 hx]
  rw [hpt, integral_sub (T.integrable_indicator_one_of_subset measurableSet_Ioi hIoi)
      (T.integrable_indicator_one_of_subset measurableSet_Iio hIio),
    integral_indicator_one measurableSet_Ioi, integral_indicator_one measurableSet_Iio]

/-- The sinc measure of a triplet as a finite measure, so that its weak convergence can be
stated. -/
def sincFiniteMeasure (T : LevyTriplet) : FiniteMeasure ℝ :=
  ⟨T.sincMeasure, inferInstance⟩

/-- The finite sinc measure is the sinc measure. -/
@[simp]
theorem toMeasure_sincFiniteMeasure (T : LevyTriplet) :
    (T.sincFiniteMeasure : Measure ℝ) = T.sincMeasure :=
  (rfl)

end Triplet

/-! ### Bounded continuous kernels against the sinc measure -/

private theorem continuous_div_one_sub_sinc {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε)
    (hf0 : ∀ x, |x| < ε → f x = 0) : Continuous fun x ↦ f x / (1 - Real.sinc x) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  by_cases hx₀ : |x₀| < ε
  · refine (continuousAt_const (y := (0 : ℝ))).congr (Filter.EventuallyEq.symm ?_)
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx₀] with x hx
    simp [hf0 x hx]
  · have hx : x₀ ≠ 0 := by
      rintro rfl
      exact hx₀ (by simpa using hε)
    exact hf.continuousAt.div (by fun_prop) (Real.one_sub_sinc_pos hx).ne'

private theorem abs_div_one_sub_sinc_le {f : ℝ → ℝ} {C ε : ℝ} (hC : ∀ x, |f x| ≤ C) (hε : 0 < ε)
    (hf0 : ∀ x, |x| < ε → f x = 0) (x : ℝ) :
    |f x / (1 - Real.sinc x)| ≤ 14 * C / min 1 (ε ^ 2) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hm : 0 < min 1 (ε ^ 2) := lt_min one_pos (by positivity)
  by_cases hx : |x| < ε
  · simp only [hf0 x hx, zero_div, abs_zero]
    positivity
  have hεx : ε ≤ |x| := not_lt.1 hx
  have hpos := Real.one_sub_sinc_pos (abs_pos.1 (hε.trans_le hεx))
  have hmin : min 1 (ε ^ 2) ≤ 14 * (1 - Real.sinc x) :=
    (min_le_min_left 1 (by nlinarith [sq_abs x])).trans (Real.min_one_sq_le_mul_one_sub_sinc x)
  rw [abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos hm]
  calc |f x| * min 1 (ε ^ 2) ≤ C * min 1 (ε ^ 2) := by gcongr; exact hC x
    _ ≤ C * (14 * (1 - Real.sinc x)) := by gcongr
    _ = 14 * C * (1 - Real.sinc x) := by ring

/-- Away from the origin a Lévy measure is the sinc measure with density `(1 - sinc x)⁻¹`. -/
private theorem integral_div_one_sub_sinc {f : ℝ → ℝ} (hf : Continuous f) {C ε : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hε : 0 < ε) (hf0 : ∀ x, |x| < ε → f x = 0) (S : LevyTriplet) :
    ∫ x, f x / (1 - Real.sinc x) ∂S.sincMeasure = ∫ x, f x ∂S.levyMeasure := by
  rw [S.integral_sincMeasure (Integrable.of_bound
    (continuous_div_one_sub_sinc hf hε hf0).aestronglyMeasurable _
    (ae_of_all _ (abs_div_one_sub_sinc_le hC hε hf0)))]
  simp only [Real.sinc_zero, sub_self, div_zero, smul_zero, zero_add]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr S.measure_zero] with x (hx : x ≠ 0)
  exact mul_div_cancel₀ (f x) (Real.one_sub_sinc_pos hx).ne'

/-- The weight `min 1 x² / (1 - sinc x)`, extended by its limit `6` at the origin. Its integral
against the sinc measure is `σ² + ∫ min 1 x² dν`. -/
private def truncVarKernel (x : ℝ) : ℝ :=
  if x = 0 then 6 else min 1 (x ^ 2) / (1 - Real.sinc x)

private theorem continuous_truncVarKernel : Continuous truncVarKernel := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    have hlim := Real.tendsto_one_sub_sinc_div_sq.inv₀ (by norm_num)
    rw [show ((1 : ℝ) / 6)⁻¹ = truncVarKernel 0 by simp [truncVarKernel]] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with x (hx : x ≠ 0) hx1
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx1
    have : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, sq_abs x]
    simp [truncVarKernel, hx, min_eq_right this]
  · refine ContinuousAt.congr (f := fun x ↦ min 1 (x ^ 2) / (1 - Real.sinc x))
      (ContinuousAt.div (by fun_prop) (by fun_prop) (Real.one_sub_sinc_pos hx₀).ne')
      ((eventually_ne_nhds hx₀).mono fun x hx ↦ ?_)
    simp [truncVarKernel, hx]

private theorem norm_truncVarKernel_le (x : ℝ) : ‖truncVarKernel x‖ ≤ 14 := by
  rcases eq_or_ne x 0 with rfl | hx
  · norm_num [truncVarKernel]
  have hpos := Real.one_sub_sinc_pos hx
  simp only [truncVarKernel, hx, ↓reduceIte]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos,
    abs_of_nonneg (le_min zero_le_one (sq_nonneg x)), div_le_iff₀ hpos]
  exact Real.min_one_sq_le_mul_one_sub_sinc x

private theorem integral_truncVarKernel (S : LevyTriplet) :
    ∫ x, truncVarKernel x ∂S.sincMeasure = S.gaussVar + ∫ x, min 1 (x ^ 2) ∂S.levyMeasure := by
  rw [S.integral_sincMeasure (Integrable.of_bound
    continuous_truncVarKernel.aestronglyMeasurable _ (ae_of_all _ norm_truncVarKernel_le))]
  congr 1
  · simp [truncVarKernel]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr S.measure_zero] with x (hx : x ≠ 0)
  simp only [truncVarKernel, hx, ↓reduceIte, smul_eq_mul]
  exact mul_div_cancel₀ _ (Real.one_sub_sinc_pos hx).ne'

/-! ### A cutoff near the origin -/

section Cutoff

variable {χ : ℝ → ℝ} (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hχs : ∀ x, 1 ≤ |x| → χ x = 0)
include hχ0 hχ1 hχs

private theorem abs_sq_mul_le (x : ℝ) : |x ^ 2 * χ x| ≤ min 1 (x ^ 2) := by
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg x) (hχ0 x))]
  by_cases hx : 1 ≤ |x|
  · simp [hχs x hx, sq_nonneg]
  have : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, sq_abs x, not_le.1 hx]
  rw [min_eq_right this]
  exact mul_le_of_le_one_right (sq_nonneg x) (hχ1 x)

private theorem integrable_sq_mul (hχ : Continuous χ) (S : LevyTriplet) :
    Integrable (fun x ↦ x ^ 2 * χ x) S.levyMeasure :=
  S.integrable_min_one_sq.mono' (by fun_prop) (ae_of_all _ fun x ↦
    (Real.norm_eq_abs _).trans_le (abs_sq_mul_le hχ0 hχ1 hχs x))

private theorem gaussVar_add_integral_sq_mul_le_truncVar (hχ : Continuous χ) (S : LevyTriplet) :
    S.gaussVar + ∫ x, x ^ 2 * χ x ∂S.levyMeasure ≤ S.truncVar := by
  rw [truncVar_def, ← integral_indicator measurableSet_Icc]
  refine add_le_add_right (integral_mono (integrable_sq_mul hχ0 hχ1 hχs hχ S)
    S.integrable_indicator_sq fun x ↦ ?_) _
  by_cases hx : x ∈ Icc (-1) 1
  · simpa [hx] using mul_le_of_le_one_right (sq_nonneg x) (hχ1 x)
  · have : 1 ≤ |x| := by
      by_contra h
      exact hx (abs_le.1 (not_le.1 h).le)
    simp [hx, hχs x this]

/-- The splitting of an integral against the sinc measure behind its convergence: a sixth of
`φ 0` times the cut-off second moment `σ² + ∫ x² χ dν`, a part away from the origin, and an error
which is small when `χ` is supported near the origin, where `1 - sinc x` is close to `x² / 6`. -/
private theorem integral_sincMeasure_eq (hχ : Continuous χ) (S : LevyTriplet) (φ : ℝ →ᵇ ℝ) :
    ∫ x, φ x ∂S.sincMeasure =
      φ 0 / 6 * (S.gaussVar + ∫ x, x ^ 2 * χ x ∂S.levyMeasure) +
        ∫ x, φ x * (1 - Real.sinc x) * (1 - χ x) ∂S.levyMeasure +
        ∫ x, (φ x * (1 - Real.sinc x) - φ 0 * x ^ 2 / 6) * χ x ∂S.levyMeasure := by
  have hφ (x : ℝ) : |φ x| ≤ ‖φ‖ := (Real.norm_eq_abs _).symm.trans_le (φ.norm_coe_le_norm x)
  have hA : Integrable (fun x ↦ φ x * (1 - Real.sinc x)) S.levyMeasure :=
    (S.integrable_one_sub_sinc.const_mul ‖φ‖).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 (Real.sinc_le_one x))]
      exact mul_le_mul_of_nonneg_right (hφ x) (sub_nonneg.2 (Real.sinc_le_one x)))
  have hG : Integrable (fun x ↦ φ x * (1 - Real.sinc x) * (1 - χ x)) S.levyMeasure :=
    hA.mono (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [norm_mul (φ x * _), Real.norm_of_nonneg (sub_nonneg.2 (hχ1 x))]
      exact mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ (hχ0 x)))
  have hB := integrable_sq_mul hχ0 hχ1 hχs hχ S
  have hE : Integrable (fun x ↦ (φ x * (1 - Real.sinc x) - φ 0 * x ^ 2 / 6) * χ x)
      S.levyMeasure :=
    ((hA.sub hG).sub (hB.const_mul (φ 0 / 6))).congr (ae_of_all _ fun x ↦ by
      simp only [Pi.sub_apply]
      ring)
  have hsplit : ∫ x, (1 - Real.sinc x) * φ x ∂S.levyMeasure =
      φ 0 / 6 * ∫ x, x ^ 2 * χ x ∂S.levyMeasure +
        ∫ x, φ x * (1 - Real.sinc x) * (1 - χ x) ∂S.levyMeasure +
        ∫ x, (φ x * (1 - Real.sinc x) - φ 0 * x ^ 2 / 6) * χ x ∂S.levyMeasure := by
    have hBG : Integrable (fun x ↦ φ 0 / 6 * (x ^ 2 * χ x) +
        φ x * (1 - Real.sinc x) * (1 - χ x)) S.levyMeasure := (hB.const_mul _).add hG
    rw [← integral_const_mul, ← integral_add (hB.const_mul _) hG, ← integral_add hBG hE]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [S.integral_sincMeasure (φ.integrable _)]
  simp only [smul_eq_mul]
  rw [hsplit]
  ring

/-- The error of `TauCeti.LevyTriplet.integral_sincMeasure_eq` is at most `η` times the cut-off
second moment when `|φ x (1 - sinc x) - φ 0 x² / 6| ≤ η x²` on the support of `χ`. -/
private theorem abs_integral_error_le (hχ : Continuous χ) (S : LevyTriplet) (φ : ℝ → ℝ)
    {η δ : ℝ} (hη : 0 ≤ η) (hχδ : ∀ x, δ ≤ |x| → χ x = 0)
    (hφ : ∀ x, |x| < δ → |φ x * (1 - Real.sinc x) - φ 0 * x ^ 2 / 6| ≤ η * x ^ 2) :
    |∫ x, (φ x * (1 - Real.sinc x) - φ 0 * x ^ 2 / 6) * χ x ∂S.levyMeasure| ≤
      η * (S.gaussVar + ∫ x, x ^ 2 * χ x ∂S.levyMeasure) := by
  have hB := integrable_sq_mul hχ0 hχ1 hχs hχ S
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hB.const_mul η) (ae_of_all _ fun x ↦ ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ0 x), ← mul_assoc]
    by_cases hx : |x| < δ
    · exact mul_le_mul_of_nonneg_right (hφ x hx) (hχ0 x)
    · simp [hχδ x (not_lt.1 hx)]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left S.gaussVar.coe_nonneg) hη

end Cutoff

/-- Near the origin `φ x (1 - sinc x)` is `φ 0 x² / 6` up to `o(x²)`. -/
private theorem exists_abs_mul_one_sub_sinc_sub_le {φ : ℝ → ℝ} (hφ : ContinuousAt φ 0) {η : ℝ}
    (hη : 0 < η) : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ x, |x| < δ → |φ x * (1 - Real.sinc x) - φ 0 * x ^ 2 / 6| ≤ η * x ^ 2 := by
  have hlim : Tendsto (fun x ↦ φ x * ((1 - Real.sinc x) / x ^ 2)) (𝓝[≠] 0)
      (𝓝 (φ 0 * (1 / 6))) :=
    (hφ.tendsto.mono_left nhdsWithin_le_nhds).mul Real.tendsto_one_sub_sinc_div_sq
  obtain ⟨δ, hδ, hδx⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim η hη
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hd := hδx (mem_compl_singleton_iff.2 hx0)
    (by rw [dist_zero_right, Real.norm_eq_abs]; exact hx.trans_le (min_le_left _ _))
  rw [Real.dist_eq] at hd
  have hx2 : 0 < x ^ 2 := by positivity
  calc |φ x * (1 - Real.sinc x) - φ 0 * x ^ 2 / 6| =
        |φ x * ((1 - Real.sinc x) / x ^ 2) - φ 0 * (1 / 6)| * x ^ 2 := by
        rw [← abs_of_pos hx2, ← abs_mul, abs_of_pos hx2]
        congr 1
        field_simp
    _ ≤ η * x ^ 2 := mul_le_mul_of_nonneg_right hd.le hx2.le

/-! ### Sequences of triplets -/

section Sequence

variable {T : ℕ → LevyTriplet} {T₀ : LevyTriplet}

private theorem tendsto_levyMeasure_real
    (hT : TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure)
    (h1 : T₀.levyMeasure {x | |x| = 1} = 0) {s : Set ℝ} (hs : MeasurableSet s)
    (hs1 : s ⊆ {x | 1 ≤ |x|}) (hfr : frontier s ⊆ {x | |x| = 1}) :
    Tendsto (fun n ↦ (T n).levyMeasure.real s) atTop (𝓝 (T₀.levyMeasure.real s)) :=
  hT.tendsto_measureReal_of_null_frontier (r := 1 / 2) (by norm_num) (by norm_num)
    (fun n ↦ ((T n).measure_abs_ge_lt_top (by norm_num)).ne)
    (T₀.measure_abs_ge_lt_top (by norm_num)).ne hs hs1 (measure_mono_null hfr h1)

private theorem tendsto_levyMeasure_real_one_lt_abs
    (hT : TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure)
    (h1 : T₀.levyMeasure {x | |x| = 1} = 0) :
    Tendsto (fun n ↦ (T n).levyMeasure.real {x | 1 < |x|}) atTop
      (𝓝 (T₀.levyMeasure.real {x | 1 < |x|})) :=
  tendsto_levyMeasure_real hT h1 (measurableSet_lt measurable_const (by fun_prop))
    (fun x hx ↦ (show 1 < |x| from hx).le)
    ((frontier_lt_subset_eq continuous_const continuous_abs).trans
      fun x hx ↦ (show 1 = |x| from hx).symm)

private theorem tendsto_integral_max_neg_min_sub_truncate_one
    (hT : TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure)
    (h1 : T₀.levyMeasure {x | |x| = 1} = 0) :
    Tendsto (fun n ↦ ∫ x, (max (-1) (min x 1) - Real.truncate 1 x) ∂(T n).levyMeasure) atTop
      (𝓝 (∫ x, (max (-1) (min x 1) - Real.truncate 1 x) ∂T₀.levyMeasure)) := by
  simp only [integral_max_neg_min_sub_truncate_one]
  refine (tendsto_levyMeasure_real hT h1 measurableSet_Ioi (fun x hx ↦ ?_) ?_).sub
    (tendsto_levyMeasure_real hT h1 measurableSet_Iio (fun x hx ↦ ?_) ?_)
  · exact (mem_Ioi.1 hx).le.trans (le_abs_self x)
  · simp
  · rw [mem_ofPred_eq, abs_of_neg (by linarith [mem_Iio.1 hx])]
    linarith [mem_Iio.1 hx]
  · simp

/-- Weak convergence of the sinc measures gives convergence of the Lévy measures away from the
origin. -/
theorem tendstoAwayFromZero_of_tendsto_sincFiniteMeasure
    (h : Tendsto (fun n ↦ (T n).sincFiniteMeasure) atTop (𝓝 T₀.sincFiniteMeasure)) :
    TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure := by
  rintro f ⟨ε, hε, hf0⟩
  have hC (x : ℝ) : |f x| ≤ ‖f‖ := (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm x)
  have hlim := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le _
    (continuous_div_one_sub_sinc f.continuous hε hf0)
    (fun x ↦ (Real.norm_eq_abs _).trans_le (abs_div_one_sub_sinc_le hC hε hf0 x)) h
  simpa only [toMeasure_sincFiniteMeasure, integral_div_one_sub_sinc f.continuous hC hε hf0]
    using hlim

private theorem tendsto_truncVar_of_tendsto_sincFiniteMeasure
    (h : Tendsto (fun n ↦ (T n).sincFiniteMeasure) atTop (𝓝 T₀.sincFiniteMeasure))
    (h1 : T₀.levyMeasure {x | |x| = 1} = 0) :
    Tendsto (fun n ↦ (T n).truncVar) atTop (𝓝 T₀.truncVar) := by
  have hk := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le _ continuous_truncVarKernel
    norm_truncVarKernel_le h
  simp only [toMeasure_sincFiniteMeasure, integral_truncVarKernel] at hk
  simp only [truncVar_eq_integral_min_one_sq]
  exact hk.sub (tendsto_levyMeasure_real_one_lt_abs
    (tendstoAwayFromZero_of_tendsto_sincFiniteMeasure h) h1)

/-- Convergence of the cut-off second moments `σ² + ∫ x² χ dν`, for a continuous `χ` equal to
`1` near the origin and supported in `(-1, 1)`. -/
private theorem tendsto_gaussVar_add_integral_sq_mul
    (hT : TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure)
    (hv : Tendsto (fun n ↦ (T n).truncVar) atTop (𝓝 T₀.truncVar))
    (h1 : T₀.levyMeasure {x | |x| = 1} = 0) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hχs : ∀ x, 1 ≤ |x| → χ x = 0) {ε : ℝ}
    (hε : 0 < ε) (hχε : ∀ x, |x| < ε → χ x = 1) :
    Tendsto (fun n ↦ ((T n).gaussVar : ℝ) + ∫ x, x ^ 2 * χ x ∂(T n).levyMeasure) atTop
      (𝓝 (T₀.gaussVar + ∫ x, x ^ 2 * χ x ∂T₀.levyMeasure)) := by
  have key (S : LevyTriplet) : (S.gaussVar : ℝ) + ∫ x, x ^ 2 * χ x ∂S.levyMeasure =
      S.truncVar + S.levyMeasure.real {x | 1 < |x|} -
        ∫ x, (min 1 (x ^ 2) - x ^ 2 * χ x) ∂S.levyMeasure := by
    rw [truncVar_eq_integral_min_one_sq, integral_sub S.integrable_min_one_sq
      (integrable_sq_mul hχ0 hχ1 hχs hχ S)]
    ring
  simp only [key]
  refine (hv.add (tendsto_levyMeasure_real_one_lt_abs hT h1)).sub
    (hT.tendsto_integral (C := 1) (by fun_prop) (fun x ↦ ?_) (lt_min hε one_pos) fun x hx ↦ ?_)
  · have h := abs_sq_mul_le hχ0 hχ1 hχs x
    rw [abs_le] at h ⊢
    constructor <;> linarith [min_le_left 1 (x ^ 2), mul_nonneg (sq_nonneg x) (hχ0 x)]
  · have hx1 : x ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg x, sq_abs x, (lt_min_iff.1 hx).2]
    simp [hχε x (lt_min_iff.1 hx).1, min_eq_right hx1]

private theorem tendsto_sincFiniteMeasure_of_tendstoAwayFromZero
    (hT : TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure)
    (hv : Tendsto (fun n ↦ (T n).truncVar) atTop (𝓝 T₀.truncVar))
    (h1 : T₀.levyMeasure {x | |x| = 1} = 0) :
    Tendsto (fun n ↦ (T n).sincFiniteMeasure) atTop (𝓝 T₀.sincFiniteMeasure) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ ↦ ?_
  simp only [toMeasure_sincFiniteMeasure]
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have hV := T₀.truncVar_nonneg
  set η := ε / (4 * (T₀.truncVar + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_abs_mul_one_sub_sinc_sub_le φ.continuous.continuousAt hη0
  -- A cutoff `χ` equal to `1` on `[-δ/2, δ/2]` and supported in `(-δ, δ)`.
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  have hχ0 (x : ℝ) : 0 ≤ b x := b.nonneg
  have hχ1 (x : ℝ) : b x ≤ 1 := b.le_one
  have hχδ (x : ℝ) (hx : δ ≤ |x|) : b x = 0 := b.zero_of_le_dist (by simpa using hx)
  have hχs (x : ℝ) (hx : 1 ≤ |x|) : b x = 0 := hχδ x (hδ1.trans hx)
  have hA := tendsto_gaussVar_add_integral_sq_mul hT hv h1 b.continuous hχ0 hχ1 hχs
    (half_pos hδ0) fun x hx ↦ b.one_of_mem_closedBall (by simpa using hx.le)
  have hG : Tendsto (fun n ↦ ∫ x, φ x * (1 - Real.sinc x) * (1 - b x) ∂(T n).levyMeasure) atTop
      (𝓝 (∫ x, φ x * (1 - Real.sinc x) * (1 - b x) ∂T₀.levyMeasure)) := by
    refine hT.tendsto_integral (C := ‖φ‖ * 2 * 1) (by fun_prop) (fun x ↦ ?_) (half_pos hδ0)
      fun x hx ↦ by simp [b.one_of_mem_closedBall (by simpa using hx.le)]
    have e₁ : 0 ≤ 1 - Real.sinc x := sub_nonneg.2 (Real.sinc_le_one x)
    have e₂ : 0 ≤ 1 - b x := sub_nonneg.2 (hχ1 x)
    rw [abs_mul, abs_mul, abs_of_nonneg e₁, abs_of_nonneg e₂]
    exact mul_le_mul (mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (φ.norm_coe_le_norm x))
      (by linarith [Real.neg_one_le_sinc x]) e₁ (norm_nonneg _)) (by linarith [hχ0 x]) e₂
      (by positivity)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 ((hA.const_mul (φ 0 / 6)).add hG) (ε / 2)
    (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hA 1 one_pos
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hM := hN₁ n (le_of_max_le_left hn)
  have hAn := hN₂ n (le_of_max_le_right hn)
  have hEn := abs_integral_error_le hχ0 hχ1 hχs b.continuous (T n) φ hη0.le hχδ hδ
  have hE₀ := abs_integral_error_le hχ0 hχ1 hχs b.continuous T₀ φ hη0.le hχδ hδ
  have hA₀ := gaussVar_add_integral_sq_mul_le_truncVar hχ0 hχ1 hχs b.continuous T₀
  rw [Real.dist_eq] at hM hAn ⊢
  rw [integral_sincMeasure_eq hχ0 hχ1 hχs b.continuous (T n),
    integral_sincMeasure_eq hχ0 hχ1 hχs b.continuous T₀]
  set Aₙ := ((T n).gaussVar : ℝ) + ∫ x, x ^ 2 * b x ∂(T n).levyMeasure
  set A₀ := (T₀.gaussVar : ℝ) + ∫ x, x ^ 2 * b x ∂T₀.levyMeasure
  have hηA : η * Aₙ + η * A₀ ≤ ε / 2 := by
    have h1' : Aₙ ≤ T₀.truncVar + 1 := by linarith [(abs_lt.1 hAn).2]
    have h2' : η * (2 * T₀.truncVar + 1) ≤ ε / 2 := by
      rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1' hη0.le, mul_le_mul_of_nonneg_left hA₀ hη0.le]
  rw [abs_lt] at hM ⊢
  rw [abs_le] at hEn hE₀
  constructor <;> linarith [hM.1, hM.2, hEn.1, hEn.2, hE₀.1, hE₀.2]

/-- **Weak convergence of the sinc measures.** When the limiting Lévy measure does not charge
`{|x| = 1}`, the sinc measures of triplets converge weakly exactly when the Lévy measures converge
away from the origin and the truncated second moments converge. -/
theorem tendsto_sincFiniteMeasure_iff (h1 : T₀.levyMeasure {x | |x| = 1} = 0) :
    Tendsto (fun n ↦ (T n).sincFiniteMeasure) atTop (𝓝 T₀.sincFiniteMeasure) ↔
      TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure ∧
        Tendsto (fun n ↦ (T n).truncVar) atTop (𝓝 T₀.truncVar) :=
  ⟨fun h ↦ ⟨tendstoAwayFromZero_of_tendsto_sincFiniteMeasure h,
      tendsto_truncVar_of_tendsto_sincFiniteMeasure h h1⟩,
    fun h ↦ tendsto_sincFiniteMeasure_of_tendstoAwayFromZero h.1 h.2 h1⟩

/-- Weak convergence of the sinc measures, together with convergence of the drifts for the
continuous truncation, gives pointwise convergence of the exponents. -/
private theorem tendsto_exponent_of_tendsto_sincFiniteMeasure
    (hκ : Tendsto (fun n ↦ (T n).sincFiniteMeasure) atTop (𝓝 T₀.sincFiniteMeasure))
    (hβ : Tendsto (fun n ↦ (T n).drift +
        ∫ x, (max (-1) (min x 1) - Real.truncate 1 x) ∂(T n).levyMeasure) atTop
      (𝓝 (T₀.drift + ∫ x, (max (-1) (min x 1) - Real.truncate 1 x) ∂T₀.levyMeasure)))
    (t : ℝ) : Tendsto (fun n ↦ (T n).exponent t) atTop (𝓝 (T₀.exponent t)) := by
  have hK := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hκ
    (sincLevyKernelBCF t)
  simp only [toMeasure_sincFiniteMeasure, sincLevyKernelBCF_apply] at hK
  simp only [exponent_eq_integral_sincLevyKernel]
  refine ((Tendsto.mul_const _ ?_).mul_const _).add hK
  simpa only [Function.comp_def, ofReal_add] using (continuous_ofReal.tendsto _).comp hβ

/-- Locally uniform convergence of the exponents gives weak convergence of the sinc measures,
whose characteristic functions are averaged second differences of the exponents. -/
private theorem tendsto_sincFiniteMeasure_of_tendstoLocallyUniformly
    (h : TendstoLocallyUniformly (fun n ↦ (T n).exponent) T₀.exponent atTop) :
    Tendsto (fun n ↦ (T n).sincFiniteMeasure) atTop (𝓝 T₀.sincFiniteMeasure) := by
  obtain ⟨κ, ⟨hκ, hlim⟩, -⟩ := exists_finiteMeasure_of_tendsto_charFun
    (μ := fun n ↦ (T n).sincFiniteMeasure) (f := charFun T₀.sincMeasure)
    continuous_charFun_of_opensMeasurableSpace.continuousAt fun t ↦ by
      simpa only [toMeasure_sincFiniteMeasure, ← charFun_sincMeasure] using
        tendsto_charFun_sincMeasure h t
  rwa [show κ = T₀.sincFiniteMeasure from
    FiniteMeasure.toMeasure_injective (Measure.ext_of_charFun (by simpa using hκ))] at hlim

/-- Locally uniform convergence of the exponents gives convergence of the drifts for the
continuous truncation, read off from the exponents at frequency `1`. -/
private theorem tendsto_drift_add_of_tendstoLocallyUniformly
    (h : TendstoLocallyUniformly (fun n ↦ (T n).exponent) T₀.exponent atTop)
    (hκ : Tendsto (fun n ↦ (T n).sincFiniteMeasure) atTop (𝓝 T₀.sincFiniteMeasure)) :
    Tendsto (fun n ↦ (T n).drift +
        ∫ x, (max (-1) (min x 1) - Real.truncate 1 x) ∂(T n).levyMeasure) atTop
      (𝓝 (T₀.drift + ∫ x, (max (-1) (min x 1) - Real.truncate 1 x) ∂T₀.levyMeasure)) := by
  have hK := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hκ
    (sincLevyKernelBCF 1)
  simp only [toMeasure_sincFiniteMeasure, sincLevyKernelBCF_apply] at hK
  have key (S : LevyTriplet) : S.drift +
      ∫ x, (max (-1) (min x 1) - Real.truncate 1 x) ∂S.levyMeasure =
        (S.exponent 1 - ∫ x, sincLevyKernel 1 x ∂S.sincMeasure).im := by
    simp [exponent_eq_integral_sincLevyKernel]
  simp only [key]
  exact (continuous_im.tendsto _).comp ((h.tendsto_at 1).sub hK)

end Sequence

end LevyTriplet

/-- **Convergence of infinitely divisible laws.** Let the laws `μ n` and `μ₀` on `ℝ` have triplets
`T n` and `T₀`, where the Lévy measure of `T₀` does not charge `{|x| = 1}`. Then `μ n → μ₀` weakly
if and only if the Lévy measures converge away from the origin, the truncated second moments
converge and the drifts converge (Kallenberg, *Foundations of Modern Probability*,
Theorem 7.7(ii)). -/
theorem tendsto_iff_levyTriplet {μ : ℕ → ProbabilityMeasure ℝ} {μ₀ : ProbabilityMeasure ℝ}
    {T : ℕ → LevyTriplet} {T₀ : LevyTriplet} (hT : ∀ n, HasLevyTriplet (μ n) (T n))
    (hT₀ : HasLevyTriplet μ₀ T₀) (h1 : T₀.levyMeasure {x | |x| = 1} = 0) :
    Tendsto μ atTop (𝓝 μ₀) ↔
      TendstoAwayFromZero (fun n ↦ (T n).levyMeasure) T₀.levyMeasure ∧
        Tendsto (fun n ↦ (T n).truncVar) atTop (𝓝 T₀.truncVar) ∧
        Tendsto (fun n ↦ (T n).drift) atTop (𝓝 T₀.drift) := by
  constructor
  · intro h
    -- The exponents, the distinguished logarithms of the characteristic functions, converge
    -- locally uniformly.
    have hψ : TendstoLocallyUniformly (fun n ↦ (T n).exponent) T₀.exponent atTop := by
      have := tendstoLocallyUniformly_distLog (fun n ↦ continuous_charFun_of_opensMeasurableSpace)
        (fun n ↦ by simp) (fun n t ↦ by simp [(hT n).charFun_eq t])
        (fun t ↦ by simp [hT₀.charFun_eq t]) (tendstoLocallyUniformly_charFun h)
      simpa only [(hT _).distLog_charFun, hT₀.distLog_charFun] using this
    have hκ := LevyTriplet.tendsto_sincFiniteMeasure_of_tendstoLocallyUniformly hψ
    obtain ⟨hν, hv⟩ := (LevyTriplet.tendsto_sincFiniteMeasure_iff h1).1 hκ
    refine ⟨hν, hv, ?_⟩
    simpa using (LevyTriplet.tendsto_drift_add_of_tendstoLocallyUniformly hψ hκ).sub
      (LevyTriplet.tendsto_integral_max_neg_min_sub_truncate_one hν h1)
  · rintro ⟨hν, hv, hb⟩
    have hκ := (LevyTriplet.tendsto_sincFiniteMeasure_iff h1).2 ⟨hν, hv⟩
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
    simp only [(hT _).charFun_eq t, hT₀.charFun_eq t]
    exact (continuous_exp.tendsto _).comp
      (LevyTriplet.tendsto_exponent_of_tendsto_sincFiniteMeasure hκ
        (hb.add (LevyTriplet.tendsto_integral_max_neg_min_sub_truncate_one hν h1)) t)

end TauCeti
