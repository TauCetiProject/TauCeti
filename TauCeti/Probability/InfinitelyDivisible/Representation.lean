/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Basic
public import TauCeti.Probability.InfinitelyDivisible.Uniqueness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.InfinitelyDivisible.Existence
import TauCeti.Probability.InfinitelyDivisible.Root

/-!
# The Lévy–Khintchine representation of infinitely divisible laws

Every infinitely divisible law on `ℝ` has a Lévy–Khintchine triplet.

The proof passes to the limit in the exponents through the finite measures
`T.sincMeasure = (σ² / 6) δ₀ + (1 - sinc x) ν(dx)` of `TauCeti.LevyTriplet.sincMeasure`.

* **A bounded continuous kernel.** Dividing the Lévy–Khintchine integrand with the continuous
  truncation `max (-1) (min x 1)` by `1 - sinc x` gives a function `sincLevyKernel t` of `x`
  which extends continuously by `-3 t²` to `x = 0` and is bounded, since `1 - sinc x` is at least
  `min 1 (x²) / 14`. Every exponent is a drift term plus the integral of this kernel against the
  sinc measure (`TauCeti.LevyTriplet.exponent_eq_integral_sincLevyKernel`).
* **Closure under locally uniform limits.** If the exponents of triplets `T n` converge locally
  uniformly to `ψ`, then the characteristic functions of their sinc measures, which are averaged
  second differences of the exponents, converge to a continuous function. Lévy's continuity theorem
  for finite measures gives a weak limit `κ`, the integrals of the kernel converge, and so do the
  drifts. The triplet whose sinc measure is `κ` then has exponent `ψ`
  (`TauCeti.LevyTriplet.exists_exponent_eq_of_tendstoLocallyUniformly`).
* **Representation.** If `ν n` is the `n`-th root of an infinitely divisible law `μ`, then
  `n (φ_{ν n} - 1)` is the exponent of the compound Poisson triplet with jump measure
  `n • ν n`, and it tends to `distLog (charFun μ)` locally uniformly
  (`TauCeti.IsInfinitelyDivisible.tendstoLocallyUniformly_mul_charFun_root_sub_one`), so
  `distLog (charFun μ)` is an exponent (`TauCeti.IsInfinitelyDivisible.exists_hasLevyTriplet`).

## Main results

* `TauCeti.LevyTriplet.exponent_eq_integral_sincLevyKernel`: an exponent as the integral of
  `sincLevyKernel t` against the sinc measure, plus a drift.
* `TauCeti.LevyTriplet.tendsto_charFun_sincMeasure`: locally uniform convergence of exponents
  gives pointwise convergence of the characteristic functions of the sinc measures.
* `TauCeti.LevyTriplet.exists_exponent_eq_of_tendstoLocallyUniformly`: a locally uniform limit of
  Lévy–Khintchine exponents is a Lévy–Khintchine exponent.
* `TauCeti.IsInfinitelyDivisible.exists_hasLevyTriplet`: every infinitely divisible law on `ℝ`
  has a Lévy–Khintchine triplet.
* `TauCeti.isInfinitelyDivisible_iff_exists_hasLevyTriplet`: a law on `ℝ` is infinitely divisible
  if and only if it has a triplet.

The same theorem is proved in B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>),
`CKMA/Probability/InfinitelyDivisible/Existence.lean`
(`exists_levyTriplet_of_isInfinitelyDivisible`), by a bounded continuous kernel with a continuous
cutoff against the weighted measures `n min 1 (x²) ν n (dx)`, whose tightness it proves directly.

## References

* A. Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed., Universitext, Springer,
  2020, Theorem 16.17, p. 376.
* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Theorem II.5, p. 32.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped ENNReal NNReal

namespace TauCeti

/-- The Lévy–Khintchine integrand with the continuous truncation `max (-1) (min x 1)`, divided by
`1 - sinc x` and extended continuously by `-3 t²` at `x = 0`. Its integral against the sinc
measure of a triplet is the exponent up to a drift term
(`TauCeti.LevyTriplet.exponent_eq_integral_sincLevyKernel`). -/
def sincLevyKernel (t x : ℝ) : ℂ :=
  if x = 0 then -3 * t ^ 2 else
    (cexp (t * x * I) - 1 - t * (max (-1) (min x 1) : ℝ) * I) / (1 - Real.sinc x : ℝ)

/-- The kernel at jump size `0` is `-3 t²`. -/
@[simp]
theorem sincLevyKernel_zero_right (t : ℝ) : sincLevyKernel t 0 = -3 * t ^ 2 := by
  simp only [sincLevyKernel, ↓reduceIte]

/-- The kernel away from jump size `0`. -/
theorem sincLevyKernel_of_ne_zero (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    sincLevyKernel t x =
      (cexp (t * x * I) - 1 - t * (max (-1) (min x 1) : ℝ) * I) / (1 - Real.sinc x : ℝ) := by
  simp only [sincLevyKernel, hx, ↓reduceIte]

/-- Away from the origin, multiplying the kernel by `1 - sinc x` gives the Lévy–Khintchine
integrand, corrected by the difference of the continuous truncation and `truncOne`. -/
theorem one_sub_sinc_mul_sincLevyKernel (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ((1 - Real.sinc x : ℝ) : ℂ) * sincLevyKernel t x =
      levyIntegrand t x - t * (max (-1) (min x 1) - Real.truncOne x : ℝ) * I := by
  have h : ((1 - Real.sinc x : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (sub_ne_zero.2 (Real.sinc_lt_one hx).ne')
  rw [sincLevyKernel_of_ne_zero t hx, mul_div_cancel₀ _ h, levyIntegrand_def]
  push_cast
  ring

/-- The kernel is bounded in the jump size `x`, uniformly for `t` in compact sets. -/
theorem norm_sincLevyKernel_le (t x : ℝ) :
    ‖sincLevyKernel t x‖ ≤ 14 * (t ^ 2 / 2 + |t| + 2) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [sincLevyKernel_zero_right, norm_mul, norm_neg, norm_pow, Complex.norm_ofNat, norm_real,
      Real.norm_eq_abs, sq_abs]
    nlinarith [abs_nonneg t, sq_nonneg t]
  have hpos : 0 < 1 - Real.sinc x := sub_pos.2 (Real.sinc_lt_one hx)
  have hnum : ‖levyIntegrand t x - t * (max (-1) (min x 1) - Real.truncOne x : ℝ) * I‖ ≤
      (t ^ 2 / 2 + |t| + 2) * min 1 (x ^ 2) := by
    refine (norm_sub_le _ _).trans ?_
    have h2 : ‖(t : ℂ) * ((max (-1) (min x 1) - Real.truncOne x : ℝ) : ℂ) * I‖ ≤
        |t| * min 1 (x ^ 2) := by
      rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (Real.abs_max_neg_min_sub_truncOne_le x) (abs_nonneg t)
    linarith [norm_levyIntegrand_le t x]
  have hmul : ‖sincLevyKernel t x‖ * (1 - Real.sinc x) ≤
      14 * (t ^ 2 / 2 + |t| + 2) * (1 - Real.sinc x) := by
    have heq : ‖sincLevyKernel t x‖ * (1 - Real.sinc x) =
        ‖levyIntegrand t x - t * (max (-1) (min x 1) - Real.truncOne x : ℝ) * I‖ := by
      rw [← one_sub_sinc_mul_sincLevyKernel t hx, norm_mul, norm_real,
        Real.norm_of_nonneg hpos.le, mul_comm]
    rw [heq]
    refine hnum.trans ?_
    have := Real.min_one_sq_le_mul_one_sub_sinc x
    have : 0 ≤ t ^ 2 / 2 + |t| + 2 := by positivity
    nlinarith
  exact le_of_mul_le_mul_right hmul hpos

/-- The kernel is continuous in the jump size, including at `x = 0`. -/
theorem continuous_sincLevyKernel (t : ℝ) : Continuous (sincLevyKernel t) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, sincLevyKernel_zero_right]
    -- The numerator divided by `x²` tends to `-t² / 2`.
    have hN : Tendsto (fun x : ℝ ↦ (cexp (t * x * I) - 1 - t * x * I) / (x ^ 2 : ℝ))
        (𝓝[≠] 0) (𝓝 (-(t ^ 2 : ℝ) / 2 : ℂ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (((continuous_const.mul continuous_abs).tendsto' 0 0 (by simp)).mono_left
          nhdsWithin_le_nhds (f := fun x : ℝ ↦ |t| ^ 3 / 6 * |x|))
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
      have hb := norm_exp_ofReal_mul_I_sub_le_cube (t * x)
      have heq : (cexp (t * x * I) - 1 - t * x * I) / (x ^ 2 : ℝ) - (-(t ^ 2 : ℝ) / 2 : ℂ) =
          (cexp ((t * x : ℝ) * I) - (1 + (t * x : ℝ) * I - ((t * x : ℝ) : ℂ) ^ 2 / 2)) /
            (x ^ 2 : ℝ) := by
        push_cast
        field_simp
        ring
      rw [heq, norm_div, norm_real, Real.norm_of_nonneg (sq_nonneg x),
        div_le_iff₀ (pow_pos (abs_pos.2 hx) 2 |>.trans_eq (sq_abs x))]
      calc _ ≤ |t * x| ^ 3 / 6 := hb
        _ = |t| ^ 3 / 6 * |x| * x ^ 2 := by rw [abs_mul, ← sq_abs x]; ring
    have hD : Tendsto (fun x : ℝ ↦ (((1 - Real.sinc x) / x ^ 2 : ℝ) : ℂ)) (𝓝[≠] 0)
        (𝓝 ((1 / 6 : ℝ) : ℂ)) :=
      (continuous_ofReal.tendsto _).comp Real.tendsto_one_sub_sinc_div_sq
    have hlim := hN.div hD (by norm_num)
    rw [show (-(t ^ 2 : ℝ) / 2 : ℂ) / ((1 / 6 : ℝ) : ℂ) = -3 * t ^ 2 by push_cast; ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with x (hx : x ≠ 0) hx1
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx1
    rw [sincLevyKernel_of_ne_zero t hx, min_eq_left (abs_le.1 hx1).2,
      max_eq_right (abs_le.1 hx1).1]
    simp only [Pi.div_apply]
    push_cast
    rw [div_div_div_cancel_right₀ (by exact_mod_cast pow_ne_zero 2 hx)]
  · have hden : ((1 - Real.sinc x₀ : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (sub_ne_zero.2 (Real.sinc_lt_one hx₀).ne')
    refine ContinuousAt.congr ?_ ((eventually_ne_nhds hx₀).mono fun x hx ↦
      (sincLevyKernel_of_ne_zero t hx).symm)
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hden

/-- The kernel as a bounded continuous function of the jump size. -/
def sincLevyKernelBCF (t : ℝ) : BoundedContinuousFunction ℝ ℂ :=
  .ofNormedAddCommGroup (sincLevyKernel t) (continuous_sincLevyKernel t) _
    (norm_sincLevyKernel_le t)

/-- The bounded continuous kernel evaluates to the kernel. -/
@[simp]
theorem sincLevyKernelBCF_apply (t x : ℝ) : sincLevyKernelBCF t x = sincLevyKernel t x :=
  (rfl)

namespace LevyTriplet

/-- The difference of the continuous truncation and `truncOne` is integrable against a Lévy
measure. -/
theorem integrable_max_neg_min_sub_truncOne (T : LevyTriplet) :
    Integrable (fun x ↦ max (-1) (min x 1) - Real.truncOne x) T.levyMeasure :=
  T.integrable_min_one_sq.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
    simpa using Real.abs_max_neg_min_sub_truncOne_le x)

/-- **The exponent through the sinc measure.** For every triplet `T = (b, σ², ν)`,
`ψ(t) = i b' t + ∫ sincLevyKernel t x d(T.sincMeasure)`, where the drift
`b' = b + ∫ (max (-1) (min x 1) - truncOne x) dν` belongs to the continuous truncation. -/
theorem exponent_eq_integral_sincLevyKernel (T : LevyTriplet) (t : ℝ) :
    T.exponent t =
      (T.drift + ∫ x, (max (-1) (min x 1) - Real.truncOne x) ∂T.levyMeasure) * t * I +
        ∫ x, sincLevyKernel t x ∂T.sincMeasure := by
  have hK : Integrable (sincLevyKernel t) T.sincMeasure := (sincLevyKernelBCF t).integrable _
  rw [sincMeasure_def] at hK ⊢
  have hw : Measurable fun x : ℝ ↦ ENNReal.ofReal (1 - Real.sinc x) := by fun_prop
  rw [integral_add_measure (hK.mono_measure (Measure.le_add_right le_rfl))
      (hK.mono_measure (Measure.le_add_left le_rfl)),
    integral_smul_nnreal_measure, integral_dirac, sincLevyKernel_zero_right,
    integral_withDensity_eq_integral_toReal_smul hw (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hjump : ∫ x, (ENNReal.ofReal (1 - Real.sinc x)).toReal • sincLevyKernel t x ∂T.levyMeasure =
      ∫ x, levyIntegrand t x - t * (max (-1) (min x 1) - Real.truncOne x : ℝ) * I
        ∂T.levyMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr T.measure_zero] with x (hx : x ≠ 0)
    rw [ENNReal.toReal_ofReal (sub_nonneg.2 (Real.sinc_le_one x)), Complex.real_smul,
      one_sub_sinc_mul_sincLevyKernel t hx]
  have hR : Integrable (fun x ↦ (t : ℂ) * ((max (-1) (min x 1) - Real.truncOne x : ℝ) : ℂ) * I)
      T.levyMeasure :=
    (T.integrable_max_neg_min_sub_truncOne.ofReal.const_mul (t : ℂ)).mul_const I
  rw [hjump, integral_sub (T.integrable_levyIntegrand t) hR,
    integral_mul_const, integral_const_mul, integral_complex_ofReal, exponent_def]
  simp only [NNReal.smul_def, NNReal.coe_div, NNReal.coe_ofNat, Complex.real_smul]
  push_cast
  ring

/-- The triplet whose sinc measure is a given finite measure `κ` and whose drift for the
continuous truncation is `b`. -/
private def ofSincMeasure (b : ℝ) (κ : Measure ℝ) [IsFiniteMeasure κ] : LevyTriplet where
  drift := b - ∫ x, (max (-1) (min x 1) - Real.truncOne x)
    ∂κ.withDensity fun x ↦ ENNReal.ofReal (1 - Real.sinc x)⁻¹
  gaussVar := 6 * (κ {0}).toNNReal
  levyMeasure := κ.withDensity fun x ↦ ENNReal.ofReal (1 - Real.sinc x)⁻¹
  measure_zero := by
    simp [Measure.restrict_singleton]
  lintegral_min_lt_top := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    refine (lintegral_mono fun x ↦ ?_).trans_lt (lintegral_const_lt_top (c := ENNReal.ofReal 14)
      ENNReal.ofReal_ne_top)
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (sub_nonneg.2 (Real.sinc_le_one x)))]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hpos : 0 < 1 - Real.sinc x := sub_pos.2 (Real.sinc_lt_one hx)
    rw [inv_mul_le_iff₀ hpos]
    exact (Real.min_one_sq_le_mul_one_sub_sinc x).trans_eq (mul_comm _ _)

private theorem sincMeasure_ofSincMeasure (b : ℝ) (κ : Measure ℝ) [IsFiniteMeasure κ] :
    (ofSincMeasure b κ).sincMeasure = κ := by
  have hdens : (fun x ↦ ENNReal.ofReal (1 - Real.sinc x)⁻¹) * (fun x ↦
      ENNReal.ofReal (1 - Real.sinc x)) = ({0}ᶜ : Set ℝ).indicator 1 := by
    funext x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hpos : 0 < 1 - Real.sinc x := sub_pos.2 (Real.sinc_lt_one hx)
    simp [hx, ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
  rw [sincMeasure_def]
  change (6 * (κ {0}).toNNReal / 6 : ℝ≥0) • Measure.dirac 0 +
    (κ.withDensity _).withDensity _ = κ
  rw [← withDensity_mul _ (by fun_prop) (by fun_prop), hdens,
    withDensity_indicator_one (measurableSet_singleton 0).compl,
    mul_div_cancel_left₀ _ (by norm_num : (6 : ℝ≥0) ≠ 0)]
  conv_rhs => rw [← Measure.restrict_add_restrict_compl (μ := κ) (measurableSet_singleton 0)]
  rw [Measure.restrict_singleton, ENNReal.smul_def, ENNReal.coe_toNNReal (measure_ne_top κ _)]

private theorem exponent_ofSincMeasure (b : ℝ) (κ : Measure ℝ) [IsFiniteMeasure κ] (t : ℝ) :
    (ofSincMeasure b κ).exponent t = b * t * I + ∫ x, sincLevyKernel t x ∂κ := by
  have hb : (ofSincMeasure b κ).drift +
      ∫ x, (max (-1) (min x 1) - Real.truncOne x) ∂(ofSincMeasure b κ).levyMeasure = b :=
    sub_add_cancel _ _
  rw [exponent_eq_integral_sincLevyKernel, sincMeasure_ofSincMeasure, ← ofReal_add, hb]

/-- If the exponents of triplets `T n` converge locally uniformly to `ψ`, the characteristic
functions of their sinc measures converge to the averaged second differences of `ψ`. -/
theorem tendsto_charFun_sincMeasure {T : ℕ → LevyTriplet} {ψ : ℝ → ℂ}
    (h : TendstoLocallyUniformly (fun n ↦ (T n).exponent) ψ atTop) (t : ℝ) :
    Tendsto (fun n ↦ charFun (T n).sincMeasure t) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, ψ t - (ψ (t + u) + ψ (t - u)) / 2)) := by
  have hψ : Continuous ψ :=
    h.continuous (Eventually.of_forall fun n ↦ (T n).continuous_exponent).frequently
  have hpt (s : ℝ) : Tendsto (fun n ↦ (T n).exponent s) atTop (𝓝 (ψ s)) :=
    (tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ s)
  simp_rw [charFun_sincMeasure]
  -- Dominated convergence, with the exponents bounded uniformly on `[t - 1, t + 1]`.
  have hK : IsCompact (Icc (t - 1) (t + 1)) := isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  have hunif := Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformly_iff_forall_isCompact.1 h) _ hK) 1 one_pos
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * (M + 1))
    (Eventually.of_forall fun n ↦ (by fun_prop : Continuous fun u ↦ (T n).exponent t -
      ((T n).exponent (t + u) + (T n).exponent (t - u)) / 2).aestronglyMeasurable) ?_
    intervalIntegrable_const (ae_of_all _ fun u _ ↦
      (hpt t).sub (((hpt (t + u)).add (hpt (t - u))).div_const 2))
  filter_upwards [hunif] with n hn
  refine ae_of_all _ fun u hu ↦ ?_
  rw [uIoc_of_le zero_le_one] at hu
  have hb (s : ℝ) (hs : s ∈ Icc (t - 1) (t + 1)) : ‖(T n).exponent s‖ ≤ M + 1 := by
    have := hn s hs
    rw [dist_eq_norm'] at this
    linarith [norm_le_insert' ((T n).exponent s) (ψ s), hM s hs]
  have h1 := hb t ⟨by linarith, by linarith⟩
  have h2 := hb (t + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h3 := hb (t - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  calc _ ≤ ‖(T n).exponent t‖ +
        (‖(T n).exponent (t + u)‖ + ‖(T n).exponent (t - u)‖) / 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_div, Complex.norm_ofNat]
        gcongr
        exact norm_add_le _ _
    _ ≤ 2 * (M + 1) := by linarith

/-- **Closure of Lévy–Khintchine exponents.** A locally uniform limit of Lévy–Khintchine
exponents is the exponent of a triplet. -/
theorem exists_exponent_eq_of_tendstoLocallyUniformly {T : ℕ → LevyTriplet} {ψ : ℝ → ℂ}
    (h : TendstoLocallyUniformly (fun n ↦ (T n).exponent) ψ atTop) :
    ∃ S : LevyTriplet, S.exponent = ψ := by
  have hψ : Continuous ψ :=
    h.continuous (Eventually.of_forall fun n ↦ (T n).continuous_exponent).frequently
  have hpt (t : ℝ) : Tendsto (fun n ↦ (T n).exponent t) atTop (𝓝 (ψ t)) :=
    (tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ t)
  -- The sinc measures converge weakly to a finite measure `κ`.
  have hχ : Continuous fun t ↦ ∫ u in (0 : ℝ)..1, ψ t - (ψ (t + u) + ψ (t - u)) / 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  obtain ⟨κ, ⟨-, hlim⟩, -⟩ := exists_finiteMeasure_of_tendsto_charFun
    (μ := fun n ↦ ⟨(T n).sincMeasure, inferInstance⟩) hχ.continuousAt
    (tendsto_charFun_sincMeasure h)
  have hint (t : ℝ) : Tendsto (fun n ↦ ∫ x, sincLevyKernel t x ∂(T n).sincMeasure) atTop
      (𝓝 (∫ x, sincLevyKernel t x ∂(κ : Measure ℝ))) :=
    (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hlim (sincLevyKernelBCF t)
  -- The drifts for the continuous truncation converge.
  set β : ℕ → ℝ := fun n ↦
    (T n).drift + ∫ x, (max (-1) (min x 1) - Real.truncOne x) ∂(T n).levyMeasure
  set w : ℂ := -((ψ 1 - ∫ x, sincLevyKernel 1 x ∂(κ : Measure ℝ)) * I)
  have hβ : Tendsto (fun n ↦ (β n : ℂ)) atTop (𝓝 w) := by
    refine (((hpt 1).sub (hint 1)).mul_const I).neg.congr fun n ↦ ?_
    rw [exponent_eq_integral_sincLevyKernel, add_sub_cancel_right, ofReal_one, mul_one,
      mul_assoc, I_mul_I, mul_neg_one, neg_neg]
    simp [β]
  have hβr : Tendsto β atTop (𝓝 w.re) := by
    simpa [Function.comp_def] using (continuous_re.tendsto _).comp hβ
  refine ⟨ofSincMeasure w.re κ, funext fun t ↦ ?_⟩
  rw [exponent_ofSincMeasure]
  refine tendsto_nhds_unique ?_ (hpt t)
  simp_rw [exponent_eq_integral_sincLevyKernel]
  refine (((((continuous_ofReal.tendsto _).comp hβr).mul_const (t : ℂ)).mul_const I).add
    (hint t)).congr fun n ↦ ?_
  simp [β]

end LevyTriplet

/-- The triplet `(∫ x 1_{|x| ≤ 1} dλ, 0, λ|_{ℝ ∖ {0}})` of the compound Poisson law with finite
jump measure `λ`. -/
private def compoundPoissonTriplet (l : Measure ℝ) [IsFiniteMeasure l] : LevyTriplet where
  drift := ∫ x, Real.truncOne x ∂l
  gaussVar := 0
  levyMeasure := l.restrict {0}ᶜ
  measure_zero := by simp
  lintegral_min_lt_top := by
    refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (min_le_left 1 (x ^ 2))).trans_lt ?_
    simp [measure_lt_top]

private theorem exponent_compoundPoissonTriplet (l : Measure ℝ) [IsFiniteMeasure l] (t : ℝ) :
    (compoundPoissonTriplet l).exponent t = ∫ x, (cexp (t * x * I) - 1) ∂l := by
  have hL : Integrable (levyIntegrand t) l :=
    (integrable_const (t ^ 2 / 2 + 2)).mono' (by fun_prop) (ae_of_all _ fun x ↦
      (norm_levyIntegrand_le t x).trans (mul_le_of_le_one_right (by positivity) (min_le_left _ _)))
  have htrunc : Integrable (fun x ↦ (Real.truncOne x : ℂ)) l :=
    (Integrable.of_bound Real.measurable_truncOne.aestronglyMeasurable 1
      (ae_of_all _ fun x => by simp [Real.abs_truncOne_le_one x])).ofReal
  rw [LevyTriplet.exponent_def]
  change (∫ x, Real.truncOne x ∂l : ℝ) * t * I - ((0 : ℝ≥0) : ℂ) * t ^ 2 / 2 +
    ∫ x in {0}ᶜ, levyIntegrand t x ∂l = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    simp only [mem_compl_iff, mem_singleton_iff, not_not] at hx
    rw [hx, levyIntegrand_zero_right]]
  have hsplit : (fun x : ℝ ↦ cexp (t * x * I) - 1) =
      fun x ↦ levyIntegrand t x + t * I * (Real.truncOne x : ℂ) := by
    funext x
    rw [levyIntegrand_def]
    ring
  rw [hsplit, integral_add hL (htrunc.const_mul _), integral_const_mul, integral_complex_ofReal]
  push_cast
  ring

/-- **The Lévy–Khintchine representation.** Every infinitely divisible law on `ℝ` has a
Lévy–Khintchine triplet. -/
theorem IsInfinitelyDivisible.exists_hasLevyTriplet {μ : Measure ℝ} (h : IsInfinitelyDivisible μ) :
    ∃ T : LevyTriplet, HasLevyTriplet μ T := by
  have := h.isProbabilityMeasure
  -- Roots `ν n` of `μ` for `n ≥ 1`; `ν 0 = μ` is a placeholder.
  have hex (n : ℕ) : ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (0 < n → iidSumLaw ν n = μ) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨μ, inferInstance, fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
    · obtain ⟨ν, hν, hroot⟩ := h.exists_iidSumLaw_eq hn
      exact ⟨ν, hν, fun _ ↦ hroot⟩
  choose ν hν hroot using hex
  -- The compound Poisson triplet with jump measure `n • ν n` has exponent `n (φ_{ν n} - 1)`.
  have hexp (n : ℕ) : (compoundPoissonTriplet ((n : ℝ≥0) • ν n)).exponent =
      fun t ↦ n * (charFun (ν n) t - 1) := by
    funext t
    have hint : Integrable (fun x : ℝ ↦ cexp (t * x * I)) (ν n) :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
        rw [← ofReal_mul, norm_exp_ofReal_mul_I])
    rw [exponent_compoundPoissonTriplet, integral_smul_nnreal_measure,
      integral_sub hint (integrable_const _), ← charFun_apply_real]
    simp [NNReal.smul_def, Complex.real_smul]
  obtain ⟨S, hS⟩ := LevyTriplet.exists_exponent_eq_of_tendstoLocallyUniformly
    (T := fun n ↦ compoundPoissonTriplet ((n : ℝ≥0) • ν n)) (by
      simpa only [hexp] using tendstoLocallyUniformly_mul_charFun_root_sub_one hroot)
  refine ⟨S, hasLevyTriplet_iff.2 fun t ↦ ?_⟩
  rw [hS, cexp_distLog continuous_charFun_of_opensMeasurableSpace (by simp) h.charFun_ne_zero]

/-- A law on `ℝ` is infinitely divisible if and only if it has a Lévy–Khintchine triplet. -/
theorem isInfinitelyDivisible_iff_exists_hasLevyTriplet {μ : Measure ℝ} :
    IsInfinitelyDivisible μ ↔ ∃ T : LevyTriplet, HasLevyTriplet μ T :=
  ⟨IsInfinitelyDivisible.exists_hasLevyTriplet, fun ⟨_, hT⟩ ↦ hT.isInfinitelyDivisible⟩

end TauCeti
