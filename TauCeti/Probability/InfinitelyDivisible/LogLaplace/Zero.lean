/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.Basic
public import TauCeti.Analysis.SpecialFunctions.Exp.ExpNegRemainder
public import TauCeti.Data.Real.Truncation
public import TauCeti.Probability.InfinitelyDivisible.Affine
/-!
# Behaviour of the Laplace exponent at zero

Let `T = (b, σ², ν)` be a Lévy–Khintchine triplet with `ν` carried by `[0, ∞)` and integrable
`x` over `(1, ∞)`. As `y ↓ 0`, `ψ_T(y) / y → -(b + ∫_{(1, ∞)} x ν(dx))`, by dominated
convergence for the Laplace integrand. The same integrand relates the exponential remainder and
gives `∫ expNegRemainder y x ν(dx) = ψ_T(y) + (b + ∫_{(1, ∞)} x ν(dx)) y - σ² y² / 2`.
-/
public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-- For `r ≥ 0` and `0 < y < 1`, the Laplace integrand divided by `y` is dominated by `min 1 r²`
on `r ≤ 1` and by `r` on `r > 1`. -/
private theorem abs_levyLaplaceIntegrand_div_le_of_nonneg {r y : ℝ} (hr : 0 ≤ r) (hy0 : 0 < y)
    (hy1 : y < 1) :
    |levyLaplaceIntegrand y r / y| ≤
      (Iic (1 : ℝ)).indicator (fun r => min 1 (r ^ 2)) r +
        (Ioi (1 : ℝ)).indicator (fun r => r) r := by
  by_cases hr1 : r ≤ 1
  · have htr : Real.truncate 1 r = r := by
      rw [Real.truncate_of_abs_le (by rwa [abs_of_nonneg hr])]
    rw [levyLaplaceIntegrand_def, htr, abs_div, abs_of_pos hy0]
    have hyabs : |y * r| ≤ 1 := by
      rw [abs_mul, abs_of_pos hy0, abs_of_nonneg hr]; nlinarith [hy1, hr, hy0]
    have hmain : |Real.exp ((-y) * r) - 1 + y * r| ≤ y ^ 2 * r ^ 2 := by
      simpa only [expNegRemainder_def] using abs_expNegRemainder_le (y := y) (r := r) hyabs
    have hdiv : |Real.exp ((-y) * r) - 1 + y * r| / y ≤ y * r ^ 2 := by
      rw [div_le_iff₀ hy0]
      have : y * r ^ 2 * y = y ^ 2 * r ^ 2 := by ring
      rw [this]; exact hmain
    have hyr : y * r ^ 2 ≤ min 1 (r ^ 2) := by
      rw [min_eq_right (by nlinarith [hr, hr1] : r ^ 2 ≤ 1)]; nlinarith [hy1, sq_nonneg r]
    simp only [Set.indicator_of_mem (show r ∈ Iic (1 : ℝ) from mem_Iic.mpr hr1),
      Set.indicator_of_notMem (show r ∉ Ioi (1 : ℝ) from not_lt.mpr hr1), add_zero]
    exact hdiv.trans hyr
  · have hrgt : 1 < r := lt_of_not_ge hr1
    have htr : Real.truncate 1 r = 0 := by
      rw [Real.truncate_of_lt_abs]; rw [abs_of_nonneg hr]; exact hrgt
    rw [levyLaplaceIntegrand_def, htr, mul_zero, add_zero, abs_div, abs_of_pos hy0]
    have hneg : (-y) * r ≤ 0 := by
      have hmul : 0 ≤ y * r := mul_nonneg hy0.le hr
      rw [neg_mul]; linarith
    have hpos : 0 ≤ 1 - Real.exp ((-y) * r) := by
      have := Real.exp_le_one_iff.2 hneg
      linarith
    have heq : Real.exp ((-y) * r) - 1 = -(1 - Real.exp ((-y) * r)) := by ring
    rw [heq, abs_neg, abs_of_nonneg hpos]
    have hineq : 1 - Real.exp ((-y) * r) ≤ y * r := by
      have h := Real.one_sub_le_exp_neg (y * r)
      have harg : -(y * r) = (-y) * r := by ring
      rw [harg] at h; linarith
    have hdiv : (1 - Real.exp ((-y) * r)) / y ≤ r := by
      rw [div_le_iff₀ hy0]; nlinarith [hineq]
    simp only [Set.indicator_of_notMem (show r ∉ Iic (1 : ℝ) from hr1),
      Set.indicator_of_mem (show r ∈ Ioi (1 : ℝ) from mem_Ioi.mpr hrgt), zero_add]
    exact hdiv
/-- For `r ≥ 0`, the Laplace integrand divided by `y` tends to `-r 1_{r > 1}` as `y ↓ 0`. -/
private theorem tendsto_levyLaplaceIntegrand_div_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun y : ℝ => levyLaplaceIntegrand y r / y) (𝓝[>] (0 : ℝ))
      (𝓝 (-((Ioi (1 : ℝ)).indicator (fun r : ℝ => r) r))) := by
  have hderiv : HasDerivAt (fun y : ℝ => Real.exp ((-y) * r)) (-r) 0 := by
    have hlin : HasDerivAt (fun y : ℝ => (-y) * r) (-r) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).neg.mul_const r
      simpa using h
    have h := hlin.exp
    simpa using h
  have hslope := hderiv.tendsto_slope_zero_right
  have hlim_quot : Tendsto (fun y : ℝ => (Real.exp ((-y) * r) - 1) / y) (𝓝[>] (0 : ℝ))
      (𝓝 (-r)) := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y _
    simp [div_eq_inv_mul]
  have hf_eq : -((Ioi (1 : ℝ)).indicator (fun r : ℝ => r) r) = -r + Real.truncate 1 r := by
    have h := Real.truncate_add_indicator_Ioi_eq_self_of_nonneg 1 hr
    linarith
  rw [hf_eq]
  have hsum := hlim_quot.add (tendsto_const_nhds (x := Real.truncate 1 r))
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hypos
  have hy0 : 0 < y := hypos
  rw [levyLaplaceIntegrand_def]
  field_simp [hy0.ne']
/-- If `ν` is supported on `[0, ∞)` and integrable on `(1, ∞)`, then `ψ_T(y) / y` tends to minus
the drift minus the tail first moment. -/
theorem tendsto_tripletLogLaplace_div (T : LevyTriplet)
    (hν : ∀ᵐ r ∂T.levyMeasure, 0 ≤ r)
    (hint : IntegrableOn (fun r : ℝ => r) (Ioi (1 : ℝ)) T.levyMeasure) :
    Tendsto (fun y : ℝ => tripletLogLaplace T y / y) (𝓝[>] (0 : ℝ))
      (𝓝 (-(T.drift + ∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure))) := by
  let g : ℝ → ℝ := fun r =>
    (Iic (1 : ℝ)).indicator (fun r => min 1 (r ^ 2)) r +
      (Ioi (1 : ℝ)).indicator (fun r => r) r
  have hint1 : Integrable (fun r : ℝ => (Iic (1 : ℝ)).indicator (fun r => min 1 (r ^ 2)) r)
    T.levyMeasure :=
    T.integrable_min_one_sq.indicator measurableSet_Iic
  have hint2 : Integrable (fun r : ℝ => (Ioi (1 : ℝ)).indicator (fun r => r) r) T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2 hint
  have hintg : Integrable g T.levyMeasure := hint1.add hint2
  have hbound : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ r ∂T.levyMeasure,
      ‖levyLaplaceIntegrand y r / y‖ ≤ g r := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds zero_lt_one)] with y hypos hy1
    filter_upwards [hν] with r hr
    exact abs_levyLaplaceIntegrand_div_le_of_nonneg hr hypos hy1
  let f : ℝ → ℝ := -((Ioi (1 : ℝ)).indicator (fun r => r))
  have hlim : ∀ᵐ r ∂T.levyMeasure,
      Tendsto (fun y : ℝ => levyLaplaceIntegrand y r / y) (𝓝[>] (0 : ℝ))
        (𝓝 (f r)) := by
    filter_upwards [hν] with r hr
    exact tendsto_levyLaplaceIntegrand_div_of_nonneg hr
  have hlimInt : Tendsto (fun y : ℝ => ∫ r, levyLaplaceIntegrand y r / y ∂T.levyMeasure)
    (𝓝[>] (0 : ℝ)) (𝓝 (-∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure)) := by
    have hF_meas : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun r : ℝ =>
      levyLaplaceIntegrand y r / y) T.levyMeasure :=
      Eventually.of_forall fun y =>
        ((measurable_levyLaplaceIntegrand y).div_const y).aestronglyMeasurable
    have h := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
      (μ := T.levyMeasure) (F := fun y r => levyLaplaceIntegrand y r / y)
      (f := f) g hF_meas hbound hintg hlim
    have hval : (∫ r, f r ∂T.levyMeasure) = -∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure := by
      dsimp only [f]
      simp only [Pi.neg_apply]
      rw [integral_neg, integral_indicator measurableSet_Ioi]
    simpa only [hval] using h
  have hgauss : Tendsto (fun y : ℝ => (T.gaussVar : ℝ) * y / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun y : ℝ => y) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (h.const_mul (T.gaussVar : ℝ)).div_const 2
  have htriplet : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), tripletLogLaplace T y / y =
      -T.drift + (T.gaussVar : ℝ) * y / 2 +
        ∫ r, levyLaplaceIntegrand y r / y ∂T.levyMeasure := by
    filter_upwards [self_mem_nhdsWithin] with y hypos
    have hy0 : 0 < y := hypos
    rw [tripletLogLaplace_def, add_div, add_div]
    have h1 : (-T.drift * y) / y = -T.drift := by field_simp [hy0.ne']
    have h2 : ((T.gaussVar : ℝ) * y ^ 2 / 2) / y = (T.gaussVar : ℝ) * y / 2 := by
      field_simp [hy0.ne']
    rw [h1, h2, ← integral_div]
  have hrel0 : Tendsto (fun y : ℝ => -T.drift + (T.gaussVar : ℝ) * y / 2 +
      ∫ r, levyLaplaceIntegrand y r / y ∂T.levyMeasure) (𝓝[>] (0 : ℝ))
      (𝓝 (-(T.drift + ∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure))) := by
    have h := (hlimInt.const_add (-T.drift)).add hgauss
    have hlim_eq : (-T.drift + -∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure) + 0 =
        -(T.drift + ∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure) := by ring
    rw [hlim_eq] at h
    refine h.congr' ?_
    filter_upwards with y
    ring
  refine hrel0.congr' ?_
  exact htriplet.mono fun y hy => hy.symm

namespace LevyTriplet

/-- A Lévy measure carried by `[0, ∞)` that integrates `x` over `(1, ∞)` also integrates `x` over
`(c, ∞)` for every `c > 0`. -/
theorem integrableOn_id_Ioi (T : LevyTriplet)
    (hint : IntegrableOn (fun r : ℝ => r) (Ioi (1 : ℝ)) T.levyMeasure)
    {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun r : ℝ => r) (Ioi c) T.levyMeasure := by
  -- If `c ≥ 1`, restrict the given integrability; otherwise glue `(c, 1]` to `(1, ∞)`.
  rcases le_or_gt 1 c with hc1 | hc1
  · exact hint.mono_set (Ioi_subset_Ioi hc1)
  · have h1ind : Integrable ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r)) T.levyMeasure :=
      (integrable_indicator_iff measurableSet_Ioi).2 hint
    -- On `(c, 1]`, use `r ≤ r² / c ≤ min 1 r² / c` and the small-jump moment bound.
    have hid : IntegrableOn (fun r : ℝ => r) (Ioc c 1) T.levyMeasure := by
      have hmin : Integrable (fun r : ℝ => min 1 (r ^ 2)) (T.levyMeasure.restrict (Ioc c 1)) :=
        T.integrable_min_one_sq.integrableOn
      have hsq : Integrable (fun r : ℝ => r ^ 2) (T.levyMeasure.restrict (Ioc c 1)) := by
        refine hmin.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hrpos : 0 < r := lt_trans hc hr.1
        have hr1 : r ≤ 1 := hr.2
        have hr2 : r ^ 2 ≤ 1 := by nlinarith [hrpos, hr1]
        rw [min_eq_right hr2]
      have hbound : Integrable (fun r : ℝ => r ^ 2 / c) (T.levyMeasure.restrict (Ioc c 1)) :=
        hsq.div_const c
      refine hbound.mono' (by fun_prop : AEStronglyMeasurable (fun r : ℝ => r)
        (T.levyMeasure.restrict (Ioc c 1))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hrpos : 0 < r := lt_trans hc hr.1
      rw [Real.norm_eq_abs, abs_of_pos hrpos, le_div_iff₀ hc]
      nlinarith [hr.1]
    have h2ind : Integrable ((Ioc c 1).indicator (fun r : ℝ => r)) T.levyMeasure :=
      (integrable_indicator_iff measurableSet_Ioc).2 hid
    have hunion : Integrable ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r) +
        (Ioc c 1).indicator (fun r : ℝ => r)) T.levyMeasure := h1ind.add h2ind
    have hindicator : Integrable ((Ioi c).indicator (fun r : ℝ => r)) T.levyMeasure := by
      refine hunion.congr ?_
      filter_upwards with r
      simp only [Pi.add_apply]
      by_cases h1 : (1 : ℝ) < r
      · have hc_mem : r ∈ Ioi c := mem_Ioi.mpr (lt_trans hc1 h1)
        have hn2 : r ∉ Ioc c 1 := fun h => not_lt_of_ge h.2 h1
        rw [indicator_of_mem (mem_Ioi.mpr h1), indicator_of_notMem hn2, add_zero,
          indicator_of_mem hc_mem]
      · have hnot1 : r ∉ Ioi (1 : ℝ) := not_lt.mpr (le_of_not_gt h1)
        by_cases hc_r : c < r
        · have hle1 : r ≤ 1 := le_of_not_gt h1
          have hmem : r ∈ Ioc c 1 := ⟨hc_r, hle1⟩
          have hc_mem : r ∈ Ioi c := mem_Ioi.mpr hc_r
          rw [indicator_of_notMem hnot1, indicator_of_mem hmem, zero_add,
            indicator_of_mem hc_mem]
        · have hnotc : r ∉ Ioi c := not_lt.mpr (le_of_not_gt hc_r)
          have hn2 : r ∉ Ioc c 1 := fun h => hc_r h.1
          rw [indicator_of_notMem hnot1, indicator_of_notMem hn2, add_zero,
            indicator_of_notMem hnotc]
    exact (integrable_indicator_iff measurableSet_Ioi).1 hindicator

/-- For a triplet carried by `[0, ∞)` with integrable tail on `(1, ∞)`, `c` times the drift of the
affine image by `x ↦ c⁻¹ x` equals the drift plus the integral over `(1, ∞)` minus `(c, ∞)`. -/
theorem mul_mapAffine_drift (T : LevyTriplet) {c : ℝ} (hc : 0 < c)
    (hν : ∀ᵐ r ∂T.levyMeasure, 0 ≤ r)
    (hint : IntegrableOn (fun r : ℝ => r) (Ioi (1 : ℝ)) T.levyMeasure) :
    c * (T.mapAffine (ne_of_gt (inv_pos.mpr hc)) 0).drift =
      T.drift + ∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure -
        ∫ r in Ioi c, r ∂T.levyMeasure := by
  have hI1 : Integrable ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r)) T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2 hint
  have hIc : Integrable ((Ioi c).indicator (fun r : ℝ => r)) T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2
      (LevyTriplet.integrableOn_id_Ioi T hint hc)
  have hformula : c * (T.mapAffine (ne_of_gt (inv_pos.mpr hc)) 0).drift =
      T.drift + ∫ x, x * ((Icc (-c) c).indicator (1 : ℝ → ℝ) x -
        (Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) x) ∂T.levyMeasure := by
    rw [LevyTriplet.mapAffine_drift]
    have habs : |c⁻¹|⁻¹ = c := by rw [abs_of_pos (inv_pos.mpr hc), inv_inv]
    simp only [habs]
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, one_mul]
    ring
  -- Stage 2: truncation identity.
  have hae : ∀ᵐ x ∂T.levyMeasure,
      x * ((Icc (-c) c).indicator (1 : ℝ → ℝ) x - (Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) x) =
        (Ioi (1 : ℝ)).indicator (fun x : ℝ => x) x -
          (Ioi c).indicator (fun x : ℝ => x) x := by
    filter_upwards [hν] with x hx
    have hc_id := Real.truncate_add_indicator_Ioi_eq_self_of_nonneg c hx
    have h1_id := Real.truncate_add_indicator_Ioi_eq_self_of_nonneg 1 hx
    have hsub := Real.truncate_sub_truncate c 1 x
    rw [← hsub]
    linarith
  -- Stage 3: integrate over the Lévy measure.
  have hint_eq : (∫ x, x * ((Icc (-c) c).indicator (1 : ℝ → ℝ) x -
      (Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) x) ∂T.levyMeasure) =
      ∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure - ∫ r in Ioi c, r ∂T.levyMeasure := by
    rw [integral_congr_ae hae, integral_sub hI1 hIc]
    simp only [integral_indicator measurableSet_Ioi]
  rw [hformula, hint_eq]
  ring

/-- On `[0, ∞)`, the exponential remainder equals the Laplace integrand plus the tail indicator. -/
theorem ae_eq_expNegRemainder (T : LevyTriplet)
    (hν : ∀ᵐ r ∂T.levyMeasure, 0 ≤ r) (y : ℝ) :
    (fun r : ℝ => expNegRemainder y r) =ᵐ[T.levyMeasure]
      fun r => levyLaplaceIntegrand y r +
        y * ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r) r) := by
  filter_upwards [hν] with r hr
  have h := Real.truncate_add_indicator_Ioi_eq_self_of_nonneg 1 hr
  have hy : y * r = y * Real.truncate 1 r +
      y * ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r) r) := by
    calc y * r = y * (Real.truncate 1 r +
          (Ioi (1 : ℝ)).indicator (fun r : ℝ => r) r) := by rw [h]
      _ = _ := by ring
  rw [expNegRemainder_def, levyLaplaceIntegrand_def, hy]
  ring

/-- The exponential remainder is integrable against a `[0, ∞)`-supported Lévy measure with
integrable tail on `(1, ∞)`, for `y ≥ 0`. -/
theorem integrable_expNegRemainder (T : LevyTriplet)
    (hν : ∀ᵐ r ∂T.levyMeasure, 0 ≤ r)
    (hint : IntegrableOn (fun r : ℝ => r) (Ioi (1 : ℝ)) T.levyMeasure)
    {y : ℝ} (hy : 0 ≤ y) :
    Integrable (fun r : ℝ => expNegRemainder y r) T.levyMeasure := by
  have hLK : Integrable (levyLaplaceIntegrand y) T.levyMeasure :=
    T.integrable_levyLaplaceIntegrand hν hy
  have hI : Integrable ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r)) T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2 hint
  exact (hLK.add (hI.const_mul y)).congr
    (LevyTriplet.ae_eq_expNegRemainder T hν y).symm

/-- Integral of the exponential remainder against a `[0, ∞)`-supported Lévy measure. -/
theorem integral_expNegRemainder_eq (T : LevyTriplet)
    (hν : ∀ᵐ r ∂T.levyMeasure, 0 ≤ r)
    (hint : IntegrableOn (fun r : ℝ => r) (Ioi (1 : ℝ)) T.levyMeasure)
    {y : ℝ} (hy : 0 ≤ y) :
    (∫ r, expNegRemainder y r ∂T.levyMeasure) =
      tripletLogLaplace T y + (T.drift + ∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure) * y -
        (T.gaussVar : ℝ) * y ^ 2 / 2 := by
  have hLK : Integrable (levyLaplaceIntegrand y) T.levyMeasure :=
    T.integrable_levyLaplaceIntegrand hν hy
  have hI : Integrable ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r)) T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2 hint
  have hae := LevyTriplet.ae_eq_expNegRemainder T hν y
  rw [integral_congr_ae hae, integral_add hLK (hI.const_mul y), integral_const_mul,
    integral_indicator measurableSet_Ioi]
  rw [tripletLogLaplace_def]
  ring

end LevyTriplet

end TauCeti
