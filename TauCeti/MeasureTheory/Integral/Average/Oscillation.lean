/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.MeasureTheory.Integral.Average
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Average.Comparison
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Mean oscillation about the average

On a set `s` of finite measure, the `L¹` deviation of an integrable `f` from its average
`f_s = ⨍_s f` is at most twice its deviation from any constant `c`:

`∫_s ‖f - f_s‖ ≤ 2 ∫_s ‖f - c‖`,

and for `1 ≤ γ` the `γ`-th powers satisfy `∫_s ‖f - f_s‖^γ ≤ 2^γ ∫_s ‖f - c‖^γ`; the former is
the case `γ = 1` of the latter. Divided by `μ s`, the same comparison holds for the means:

`⨍_s ‖f - f_s‖ ^ γ ≤ 2 ^ γ ⨍_s ‖f - c‖ ^ γ`.

These are the Bochner-integral forms of the `Lᵖ` comparison `TauCeti.eLpNorm_sub_setAverage_le`;
the `L²` analogue, with factor `4`, is `TauCeti.setIntegral_norm_sub_setAverage_sq_le`. Jensen's
inequality `(⨍_s ‖g‖) ^ γ ≤ ⨍_s ‖g‖ ^ γ` is recorded alongside. In a real inner product space the
average is the best constant for the square deviation, with no loss, and this also holds for the
averaged square deviation: `⨍_s ‖f - f_s‖² ≤ ⨍_s ‖f - c‖²`.

In a real inner product space, the square mean oscillation about the average on a subset `t ⊆ s`
is at most the `L²` mass on `s`: `∫_t ‖f - f_t‖² ≤ ∫_s ‖f‖²`. On balls of a finite-dimensional
space with an additive Haar measure, the averaged form is
`⨍_{B(c, t)} ‖g - g_{B(c, t)}‖² ≤ (R / t)^d ⨍_{B(c, R)} ‖g‖²` for `t ≤ R`, with `d` the dimension,
and in any normed space of values the `γ`-th powers satisfy the same bound up to the factor `2^γ`.
If `H = Hh + Hw` on `B(c, R)`, the `L^γ` mean oscillation of `H` on `B(c, t)` is controlled by
that of `Hh` and by `(R / t)^d ⨍_{B(c, R)} ‖Hw‖^γ`.

## Main results

* `TauCeti.setIntegral_norm_sub_setAverage_le_two_mul`: `∫_s ‖f - f_s‖ ≤ 2 ∫_s ‖f - c‖`.
* `TauCeti.setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul`:
  `∫_s ‖f - f_s‖^γ ≤ 2^γ ∫_s ‖f - c‖^γ` for `1 ≤ γ`.
* `TauCeti.rpow_setAverage_norm_le_setAverage_norm_rpow`: Jensen's inequality
  `(⨍_s ‖g‖) ^ γ ≤ ⨍_s ‖g‖ ^ γ` for `γ ≥ 1`.
* `TauCeti.setAverage_norm_sub_setAverage_rpow_le`: `⨍_s ‖f - f_s‖ ^ γ ≤ 2 ^ γ ⨍_s ‖f - c‖ ^ γ`
  for `γ ≥ 1`.
* `TauCeti.setAverage_norm_sub_setAverage_sq_le_setAverage_norm_sub_sq`:
  `⨍_s ‖f - f_s‖² ≤ ⨍_s ‖f - c‖²` in a real inner product space.
* `TauCeti.setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sq_of_subset`:
  `∫_t ‖f - f_t‖² ≤ ∫_s ‖f‖²` for `t ⊆ s`.
* `TauCeti.setAverage_norm_sub_setAverage_sq_le_mul`:
  `⨍_{B(c, t)} ‖g - g_{B(c, t)}‖² ≤ (R / t)^d ⨍_{B(c, R)} ‖g‖²` for `g ∈ Lᵖ`, `2 ≤ p`, `t ≤ R`.
* `TauCeti.setAverage_norm_sub_setAverage_rpow_le_mul`: for `1 ≤ γ ≤ p`,
  `⨍_{B(c, t)} ‖g - g_{B(c, t)}‖^γ ≤ 2^γ (R / t)^d ⨍_{B(c, R)} ‖g‖^γ`.
* `TauCeti.setAverage_norm_sub_setAverage_rpow_le_of_ae_eq_add`: the `L^γ` mean oscillation of a
  sum `H = Hh + Hw` on `B(c, t)` is at most `2^γ 2^(γ - 1)` times that of `Hh` plus
  `(R / t)^d ⨍_{B(c, R)} ‖Hw‖^γ`.
-/

public section

namespace TauCeti

open _root_.MeasureTheory

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {f : X → F} {s : Set X}

/-- **The `L^γ` mean oscillation about the average.** On a set `s` of finite measure, for
`1 ≤ γ`, `∫_s ‖f - f_s‖^γ ≤ 2^γ ∫_s ‖f - c‖^γ` for every constant `c` with `‖f - c‖^γ` integrable
on `s`, where `f_s` is the average of `f` over `s`. -/
theorem setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul (hs : μ s ≠ ⊤) {γ : ℝ} (hγ : 1 ≤ γ)
    (hf : AEStronglyMeasurable f (μ.restrict s)) (c : F)
    (hfc : IntegrableOn (fun x ↦ ‖f x - c‖ ^ γ) s μ) :
    ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ γ ∂μ ≤ 2 ^ γ * ∫ x in s, ‖f x - c‖ ^ γ ∂μ := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  -- `∫_s ‖g‖^γ` is the real part of `‖g‖_{L^γ(s)}^γ`, the `L¹` norm of `‖g‖^γ`.
  have hconv : ∀ g : X → F, AEStronglyMeasurable g (μ.restrict s) →
      eLpNorm (fun x ↦ ‖g x‖ ^ γ) 1 (μ.restrict s) =
          eLpNorm g (ENNReal.ofReal γ) (μ.restrict s) ^ γ ∧
        ∫ x in s, ‖g x‖ ^ γ ∂μ = (eLpNorm g (ENNReal.ofReal γ) (μ.restrict s) ^ γ).toReal :=
    fun g hg ↦ by
      have h := eLpNorm_norm_rpow (p := 1) g hg hγ0
      rw [one_mul] at h
      refine ⟨h, ?_⟩
      have hm := (hg.norm.aemeasurable.pow_const γ).aestronglyMeasurable
      rw [← h, eLpNorm_one_eq_lintegral_eNorm hm, ← integral_norm_eq_lintegral_eNorm hm]
      simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) γ)]
  have ha := hconv (fun x ↦ f x - ⨍ y in s, f y ∂μ) (hf.sub aestronglyMeasurable_const)
  have hc := hconv (fun x ↦ f x - c) (hf.sub aestronglyMeasurable_const)
  -- The `Lᵖ` comparison at `p = γ`, raised to the power `γ`.
  have h := ENNReal.rpow_le_rpow (eLpNorm_sub_setAverage_le (μ := μ) (f := f) hs
    (p := ENNReal.ofReal γ) (by simpa using ENNReal.ofReal_le_ofReal hγ) c) hγ0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hγ0.le] at h
  have hfin : eLpNorm (fun x ↦ f x - c) (ENNReal.ofReal γ) (μ.restrict s) ^ γ ≠ ⊤ := by
    rw [← hc.1]
    exact (memLp_one_iff_integrable.2 hfc).eLpNorm_ne_top
  rw [ha.2, hc.2]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
  simp

/-- **The `L¹` mean oscillation about the average.** On a set `s` of finite measure,
`∫_s ‖f - f_s‖ ≤ 2 ∫_s ‖f - c‖` for every constant `c`, where `f_s` is the average of `f` over
`s`. -/
theorem setIntegral_norm_sub_setAverage_le_two_mul (hs : μ s ≠ ⊤) (hf : IntegrableOn f s μ)
    (c : F) : ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ∂μ ≤ 2 * ∫ x in s, ‖f x - c‖ ∂μ := by
  simpa using setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul hs le_rfl hf.aestronglyMeasurable
    c (by simp_rw [Real.rpow_one]; exact (hf.sub (integrableOn_const hs)).norm)

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- **Jensen's inequality for a power of a mean.** For `γ ≥ 1`, if `‖g‖ ^ γ` is integrable on
`s`, then `(⨍_s ‖g‖) ^ γ ≤ ⨍_s ‖g‖ ^ γ`. If `μ s` is `0` or `∞`, both averages are `0`. -/
theorem rpow_setAverage_norm_le_setAverage_norm_rpow {g : X → F} {γ : ℝ} (hγ : 1 ≤ γ)
    (hg : IntegrableOn (fun x ↦ ‖g x‖ ^ γ) s μ) :
    (⨍ x in s, ‖g x‖ ∂μ) ^ γ ≤ ⨍ x in s, ‖g x‖ ^ γ ∂μ := by
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  have ha : 0 ≤ ⨍ x in s, ‖g x‖ ∂μ := average_nonneg fun _ ↦ norm_nonneg _
  have h1 := ENNReal.rpow_le_rpow (enorm_setAverage_le_setLAverage μ (fun x ↦ ‖g x‖) s) hγ0
  simp only [eNorm_norm, Real.eNorm_of_nonneg ha] at h1
  have h := h1.trans ((rpow_laverage_le_laverage_rpow (μ := μ.restrict s)
    (u := fun x ↦ ‖g x‖ₑ) hγ).trans_eq (ofReal_setAverage_norm_rpow hγ0 hg).symm)
  rw [ENNReal.ofReal_rpow_of_nonneg ha hγ0] at h
  exact (ENNReal.ofReal_le_ofReal_iff (average_nonneg fun _ ↦ by positivity)).1 h

/-- **The `L^γ` mean oscillation about the average.** For `γ ≥ 1`,
`⨍_s ‖f - f_s‖ ^ γ ≤ 2 ^ γ ⨍_s ‖f - c‖ ^ γ` for every constant `c` with `‖f - c‖ ^ γ`
integrable on `s`, where `f_s` is the average of `f` over `s`. This is
`TauCeti.setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul` divided by `μ s`. -/
theorem setAverage_norm_sub_setAverage_rpow_le (hf : IntegrableOn f s μ) {γ : ℝ} (hγ : 1 ≤ γ)
    {c : F} (hfc : IntegrableOn (fun x ↦ ‖f x - c‖ ^ γ) s μ) :
    ⨍ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ γ ∂μ ≤ 2 ^ γ * ⨍ x in s, ‖f x - c‖ ^ γ ∂μ := by
  rcases eq_or_ne (μ s) ⊤ with hs | hs
  · simp [setAverage_eq, measureReal_def, hs]
  rw [setAverage_eq (f := fun x ↦ ‖f x - ⨍ y in s, f y ∂μ‖ ^ γ),
    setAverage_eq (f := fun x ↦ ‖f x - c‖ ^ γ), smul_eq_mul, smul_eq_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul hs hγ
    hf.aestronglyMeasurable c hfc) (inv_nonneg.2 measureReal_nonneg)

/-- In a real inner product space, the average of `g` over a set `s` of finite measure minimizes
the averaged square deviation: `⨍_s ‖g - g_s‖² ≤ ⨍_s ‖g - c‖²` for every constant `c`. -/
theorem setAverage_norm_sub_setAverage_sq_le_setAverage_norm_sub_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {g : X → E} (hs : μ s ≠ ⊤)
    (hg : IntegrableOn g s μ) {c : E} (hgc : IntegrableOn (fun x ↦ ‖g x - c‖ ^ 2) s μ) :
    ⨍ x in s, ‖g x - ⨍ y in s, g y ∂μ‖ ^ 2 ∂μ ≤ ⨍ x in s, ‖g x - c‖ ^ 2 ∂μ := by
  rw [setAverage_eq (f := fun x ↦ ‖g x - ⨍ y in s, g y ∂μ‖ ^ 2),
    setAverage_eq (f := fun x ↦ ‖g x - c‖ ^ 2), smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq hs hg hgc) (by positivity)

/-- **The square mean oscillation on a subset is at most the `L²` mass.** In a real inner product
space, for `f` square integrable on a set `s` and `t ⊆ s` of finite measure, the square mean
oscillation of `f` about its average over `t` is at most the `L²` mass of `f` over `s`:
`∫_t ‖f - f_t‖² ≤ ∫_s ‖f‖²`. -/
theorem setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sq_of_subset {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {g : X → E} {t : Set X}
    (hg : MemLp g 2 (μ.restrict s)) (hts : t ⊆ s) (ht : μ t ≠ ⊤) :
    ∫ x in t, ‖g x - ⨍ y in t, g y ∂μ‖ ^ 2 ∂μ ≤ ∫ x in s, ‖g x‖ ^ 2 ∂μ := by
  have h := setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq ht
    (hg.integrableOn_of_subset one_le_two hts ht) (hg.integrableOn_norm_sub_sq_of_subset hts ht 0)
  simp only [sub_zero] at h
  exact h.trans (setIntegral_mono_set (hg.integrable_norm_pow two_ne_zero)
    (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall hts))

open Metric Module in
/-- **The trivial bound for the mean oscillation on a smaller ball.** In a finite-dimensional real
normed space with an additive Haar measure `μ`, the square mean oscillation of `g ∈ Lᵖ(μ)`,
`2 ≤ p`, with values in a real inner product space, on `B(c, t)` is at most `(R / t)^d` times the
average of `‖g‖²` over `B(c, R)`, for `0 < t ≤ R` and `d` the dimension. -/
theorem setAverage_norm_sub_setAverage_sq_le_mul {Y E : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}
    [μ.IsAddHaarMeasure] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {g : Y → E} {p : ENNReal} (hg : MemLp g p μ) (h2p : 2 ≤ p) {c : Y} {t R : ℝ} (ht : 0 < t)
    (htR : t ≤ R) :
    ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y ∂μ‖ ^ 2 ∂μ ≤
      (R / t) ^ finrank ℝ Y * ⨍ x in ball c R, ‖g x‖ ^ 2 ∂μ := by
  refine (setAverage_norm_sub_setAverage_sq_le_setAverage_norm_sub_sq measure_ball_lt_top.ne
    ((hg.restrict (ball c t)).integrableOn_of_subset (one_le_two.trans h2p) subset_rfl
      measure_ball_lt_top.ne)
    ((hg.restrict (ball c t)).integrableOn_norm_sub_sq_of_two_le h2p subset_rfl
      measure_ball_lt_top.ne 0)).trans ?_
  simp only [sub_zero]
  exact μ.setAverage_ball_le_div_pow_mul_setAverage_ball (fun x => by positivity) ht
    (ball_subset_ball htR)
    (by simpa using ((hg.restrict (ball c R)).integrableOn_norm_sub_sq_of_two_le h2p subset_rfl
      measure_ball_lt_top.ne 0))

open Metric Module in
/-- **The trivial bound for the `L^γ` mean oscillation on a smaller ball.** In a finite-dimensional
real normed space with an additive Haar measure `μ`, for `1 ≤ γ` and `g ∈ Lᵖ(μ)` with `γ ≤ p`, the
`L^γ` mean oscillation of `g` on `B(c, t)` is at most `2^γ (R / t)^d` times the average of `‖g‖^γ`
over `B(c, R)`, for `0 < t ≤ R` and `d` the dimension. -/
theorem setAverage_norm_sub_setAverage_rpow_le_mul {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}
    [μ.IsAddHaarMeasure] {g : Y → F} {p : ENNReal} (hg : MemLp g p μ) {γ : ℝ} (hγ : 1 ≤ γ)
    (hγp : ENNReal.ofReal γ ≤ p) {c : Y} {t R : ℝ} (ht : 0 < t) (htR : t ≤ R) :
    ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y ∂μ‖ ^ γ ∂μ ≤
      2 ^ γ * (R / t) ^ finrank ℝ Y * ⨍ x in ball c R, ‖g x‖ ^ γ ∂μ := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hrpow (r : ℝ) : IntegrableOn (fun x ↦ ‖g x‖ ^ γ) (ball c r) μ :=
    (hg.restrict (ball c r)).integrableOn_norm_rpow_of_subset hγ0 hγp subset_rfl
      measure_ball_lt_top.ne
  refine (setAverage_norm_sub_setAverage_rpow_le
    ((hg.restrict (ball c t)).integrableOn_of_subset ((ENNReal.one_le_ofReal.2 hγ).trans hγp)
      subset_rfl measure_ball_lt_top.ne) hγ (c := 0) (by simpa using hrpow t)).trans ?_
  simp only [sub_zero, mul_assoc]
  gcongr
  exact μ.setAverage_ball_le_div_pow_mul_setAverage_ball (fun x ↦ by positivity) ht
    (ball_subset_ball htR) (hrpow R)

open Metric Module in
/-- **Comparison of mean oscillations in `L^γ` for a sum.** In a finite-dimensional real normed
space with an additive Haar measure `μ`, let `H = Hh + Hw` almost everywhere on `B(c, r)`, with all
three in `L^γ(B(c, r))` and `γ ≥ 1`. Then for `0 < ρ ≤ r` the mean oscillation of `H` in `L^γ` on
`B(c, ρ)` is at most `2^γ 2^(γ - 1)` times the sum of that of `Hh` and of
`(r / ρ)^d ⨍_{B(c, r)} ‖Hw‖^γ`, with `d` the dimension, and
`⨍_{B(c, r)} ‖Hh‖^γ ≤ 2^(γ - 1) (⨍_{B(c, r)} ‖H‖^γ + ⨍_{B(c, r)} ‖Hw‖^γ)`. -/
theorem setAverage_norm_sub_setAverage_rpow_le_of_ae_eq_add {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}
    [μ.IsAddHaarMeasure] {γ : ℝ} (hγ : 1 ≤ γ) {c : Y} {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    {H Hh Hw : Y → F} (hH : MemLp H (ENNReal.ofReal γ) (μ.restrict (ball c r)))
    (hHh : MemLp Hh (ENNReal.ofReal γ) (μ.restrict (ball c r)))
    (hHw : MemLp Hw (ENNReal.ofReal γ) (μ.restrict (ball c r)))
    (hsplit : ∀ᵐ x ∂μ.restrict (ball c r), H x = Hh x + Hw x) :
    ⨍ y in ball c ρ, ‖H y - ⨍ z in ball c ρ, H z ∂μ‖ ^ γ ∂μ ≤
        2 ^ γ * (2 ^ (γ - 1) * ((⨍ y in ball c ρ, ‖Hh y - ⨍ z in ball c ρ, Hh z ∂μ‖ ^ γ ∂μ) +
          (r / ρ) ^ finrank ℝ Y * ⨍ y in ball c r, ‖Hw y‖ ^ γ ∂μ)) ∧
      ⨍ y in ball c r, ‖Hh y‖ ^ γ ∂μ ≤
        2 ^ (γ - 1) * ((⨍ y in ball c r, ‖H y‖ ^ γ ∂μ) + ⨍ y in ball c r, ‖Hw y‖ ^ γ ∂μ) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have : IsFiniteMeasure (μ.restrict (ball c r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hrp : ∀ {g : Y → F}, MemLp g (ENNReal.ofReal γ) (μ.restrict (ball c r)) →
      IntegrableOn (fun x => ‖g x‖ ^ γ) (ball c r) μ := fun hg =>
    (memLp_ofReal_iff_integrable_norm_rpow hγ0 hg.aestronglyMeasurable).1 hg
  have hρsub : ball c ρ ⊆ ball c r := ball_subset_ball hρr
  set m := ⨍ y in ball c ρ, Hh y ∂μ
  -- Compare with the constant `m`, then split `H - m = (Hh - m) + Hw`.
  have hA1 := setAverage_norm_sub_setAverage_rpow_le (μ := μ) (s := ball c ρ)
    (IntegrableOn.mono_set (hH.integrable (by simpa using hγ)) hρsub) hγ (c := m)
    ((hrp (hH.sub (memLp_const m))).mono_set hρsub)
  have hB1 : ⨍ y in ball c ρ, ‖H y - m‖ ^ γ ∂μ ≤
      2 ^ (γ - 1) * ((⨍ y in ball c ρ, ‖Hh y - m‖ ^ γ ∂μ) + ⨍ y in ball c ρ, ‖Hw y‖ ^ γ ∂μ) :=
    setAverage_le_mul_add_of_ae_le ((hrp (hHh.sub (memLp_const m))).mono_set hρsub)
      ((hrp hHw).mono_set hρsub) (ae_of_all _ fun x => by positivity) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hρsub hsplit] with x hx
        have htri : ‖H x - m‖ ≤ ‖Hh x - m‖ + ‖Hw x‖ := by
          rw [hx]
          calc ‖Hh x + Hw x - m‖ = ‖(Hh x - m) + Hw x‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        exact (Real.rpow_le_rpow (norm_nonneg _) htri hγ0.le).trans
          (Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hγ))
  have hC1 := μ.setAverage_ball_le_div_pow_mul_setAverage_ball (fun x => by positivity) hρ hρsub
    (hrp hHw)
  refine ⟨hA1.trans (by gcongr; exact hB1.trans (by gcongr)),
    setAverage_le_mul_add_of_ae_le (hrp hH) (hrp hHw) (ae_of_all _ fun x => by positivity) ?_⟩
  filter_upwards [hsplit] with x hx
  have htri : ‖Hh x‖ ≤ ‖H x‖ + ‖Hw x‖ := by
    rw [hx]
    calc ‖Hh x‖ = ‖(Hh x + Hw x) - Hw x‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  exact (Real.rpow_le_rpow (norm_nonneg _) htri hγ0.le).trans
    (Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hγ)

end TauCeti
