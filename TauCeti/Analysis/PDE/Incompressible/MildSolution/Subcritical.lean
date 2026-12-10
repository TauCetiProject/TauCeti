/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.Kato
import TauCeti.Analysis.ODE.WeaklySingular.Unweighted
import TauCeti.Data.ENNReal.Holder

/-!
# Subcritical lifespan for Navier–Stokes mild solutions

For finite exponents above the spatial dimension, the unweighted fixed-point estimate gives
local existence with a quantitative lifespan and continuity up to the initial time.

## Main results

* `exists_isNavierStokesMildSolution_of_subcritical_time_norm_le` gives existence under
  `T^(1-a) ‖u₀‖ᵣ ≤ c ν^a`, where `a = (1 + d/r)/2`.
* `exists_isNavierStokesMildSolution_of_time_mul_norm_pow_le` specializes this to
  `T ‖u₀‖⁴ ≤ c ν³` for data in `L^{2d}`.
-/

public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
  [ENNReal.HolderTriple r r p] {ν T t : ℝ}

/-! ### A quantitative lifespan for subcritical initial data -/

private theorem isNavierStokesMildSolution_iff_eq_heatSemigroup_add_integral (hr : r ≠ ∞)
    {u₀ : Lp E r (volume : Measure E)} {u : ℝ → Lp E r (volume : Measure E)} :
    IsNavierStokesMildSolution p hr ν T u₀ u ↔ ∀ t ∈ Ioc 0 T,
      u t = (heatSemigroup hr).realOperator (ν * t) u₀ +
        ∫ s in 0..t, oseenConvolutionL (ENNReal.HolderTriple.le r r p) (ν * (t - s))
          ((-tensorLpL p) (u s) (u s)) := by
  rw [isNavierStokesMildSolution_iff]
  refine forall₂_congr fun t _ ↦ ?_
  simp only [neg_apply, map_neg, intervalIntegral.integral_neg, ← oseenDuhamel_def,
    ← sub_eq_add_neg, Lp.ext_iff]
  exact ⟨fun h ↦ h.trans (Lp.coeFn_sub _ _).symm, fun h ↦ h.trans (Lp.coeFn_sub _ _)⟩

private theorem subcritical_fixedPoint_smallness {C b ν a T M : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hν : 0 < ν) (htime : T ^ (1 - a) * M ≤ (8 * (C * b + 1))⁻¹ * ν ^ a) :
    4 * (C * ν ^ (-a) * b * T ^ (1 - a) * 1) * M < 1 := by
  have hpos := Real.rpow_pos_of_pos hν a
  rw [Real.rpow_neg hν.le]
  calc
    _ = (4 * (C * b) * (T ^ (1 - a) * M)) / ν ^ a := by ring
    _ ≤ 4 * (C * b) * (8 * (C * b + 1))⁻¹ := (div_le_iff₀ hpos).2 (by
      calc
        _ ≤ 4 * (C * b) * ((8 * (C * b + 1))⁻¹ * ν ^ a) := by gcongr
        _ = _ := by ring)
    _ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]
      nlinarith [mul_nonneg hC hb]

variable (E p r) in
/-- **Subcritical local existence in** `Lʳ`, for finite `r > d` and `r ≥ 2` (so that the tensor
product lies in `L^{r/2}`). With `a = (1 + d/r)/2`, the condition `T^(1-a) ‖u₀‖ᵣ ≤ c ν^a`
guarantees a mild solution, continuous up to time zero, of norm at most twice the initial norm.
The constant is uniform in the viscosity, final time, and initial velocity. -/
theorem exists_isNavierStokesMildSolution_of_subcritical_time_norm_le
    (hd : (Module.finrank ℝ E : ℝ) < r.toReal) (hr : r ≠ ∞) :
    let a := (1 + (Module.finrank ℝ E : ℝ) / r.toReal) / 2
    ∃ c : ℝ, 0 < c ∧ ∀ {ν T : ℝ}, 0 < ν → 0 ≤ T →
      ∀ u₀ : Lp E r (volume : Measure E), T ^ (1 - a) * ‖u₀‖ ≤ c * ν ^ a →
        ∃ u : ℝ → Lp E r (volume : Measure E),
          IsNavierStokesMildSolution p hr ν T u₀ u ∧ ContinuousOn u (Icc 0 T) ∧
          u 0 = u₀ ∧ ∀ t ∈ Icc 0 T, ‖u t‖ ≤ 2 * ‖u₀‖ := by
  intro a
  have hr₀ := lt_of_le_of_lt (Nat.cast_nonneg _) hd
  have ha₀ : 0 < a := by dsimp [a]; positivity
  have ha : a < 1 := by dsimp [a]; linarith [(div_lt_one hr₀).mpr hd]
  obtain ⟨C, hC, hS⟩ := exists_norm_oseenConvolutionL_le E
  let b := beta a (1 - a)
  have hb : 0 < b := beta_pos ha₀ (sub_pos.mpr ha)
  let c := (8 * (C * b + 1))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro ν T hν hT u₀ htime
  let U := fun t : ℝ ↦ (heatSemigroup hr).realOperator (ν * t) u₀
  have hU : Continuous U := ((heatSemigroup hr).continuous_realOperator_apply u₀).comp (by fun_prop)
  have hUM (t : ℝ) : ‖U t‖ ≤ ‖u₀‖ := by
    exact (((heatSemigroup hr).realOperator _).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right ((heatSemigroup hr).contracting_real _) (norm_nonneg _)).trans_eq
        (one_mul _))
  let B : Lp E r (volume : Measure E) →L[ℝ] Lp E r (volume : Measure E) →L[ℝ]
      Lp (E →L[ℝ] E) p (volume : Measure E) := -tensorLpL p
  have hSC (t : ℝ) (ht : 0 < t) :
      ‖oseenConvolutionL (E := E) (ENNReal.HolderTriple.le r r p) (ν * t)‖ ≤
        C * ν ^ (-a) * t ^ (-a) := by
    refine (hS (mul_pos hν ht) _).trans_eq ?_
    rw [ENNReal.HolderTriple.inv_toReal_sub_inv_toReal_self (r := r) (p := p)]
    have hpow : -(1 / 2 : ℝ) - (Module.finrank ℝ E : ℝ) / 2 * (1 / r.toReal) = -a := by
      dsimp [a]; ring
    rw [hpow, Real.mul_rpow hν.le ht.le, mul_assoc]
  obtain ⟨u, hu, hbound, heq⟩ := exists_continuousOn_eq_add_integral_clm_apply_bilin B ha₀ ha hT
    (continuousOn_oseenConvolutionL_mul_apply _ hr hν) hSC zero_le_one norm_neg_tensorLpL_le
    hU.continuousOn (fun t _ ↦ hUM t) (subcritical_fixedPoint_smallness hC hb.le hν htime)
  refine ⟨u, ?_, hu, ?_, hbound⟩
  · exact (isNavierStokesMildSolution_iff_eq_heatSemigroup_add_integral hr).2
      fun t ht ↦ heq t (Ioc_subset_Icc_self ht)
  · simpa [U] using heq 0 (left_mem_Icc.mpr hT)


variable (E p r) in
/-- **Power-law lifespan in** `L^{2d}`. If `T ‖u₀‖⁴ ≤ c ν³`, the Navier–Stokes integral
equation has a solution on `[0,T]` which attains its initial datum continuously in `L^{2d}`.
For nonzero initial velocity this gives a lifespan of at least `c ν³ / ‖u₀‖⁴`. -/
theorem exists_isNavierStokesMildSolution_of_time_mul_norm_pow_le
    (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) (hr : r ≠ ∞) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ν T : ℝ}, 0 < ν → 0 ≤ T →
      ∀ u₀ : Lp E r (volume : Measure E), T * ‖u₀‖ ^ 4 ≤ c * ν ^ 3 →
        ∃ u : ℝ → Lp E r (volume : Measure E),
          IsNavierStokesMildSolution p hr ν T u₀ u ∧ ContinuousOn u (Icc 0 T) ∧
          u 0 = u₀ ∧ ∀ t ∈ Icc 0 T, ‖u t‖ ≤ 2 * ‖u₀‖ := by
  have hr₀ := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
  have he := finrank_div_two_mul_sub (r := r) hd
  rw [ENNReal.HolderTriple.inv_toReal_sub_inv_toReal_self (r := r) (p := p)] at he
  have he' : (Module.finrank ℝ E : ℝ) / r.toReal = 1 / 2 := by
    linarith [show (Module.finrank ℝ E : ℝ) / 2 * (1 / r.toReal) =
      ((Module.finrank ℝ E : ℝ) / r.toReal) / 2 by ring]
  have hd' : (Module.finrank ℝ E : ℝ) < r.toReal := (div_lt_one hr₀).1 (by rw [he']; norm_num)
  obtain ⟨c, hc, h⟩ := exists_isNavierStokesMildSolution_of_subcritical_time_norm_le E p r hd' hr
  simp only [he', show (1 + 1 / 2 : ℝ) / 2 = 3 / 4 by norm_num,
    show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num] at h
  refine ⟨c ^ 4, by positivity, ?_⟩
  intro ν T hν hT u₀ htime
  apply h hν hT u₀
  have hroot : (T ^ (1 / 4 : ℝ)) ^ 4 = T := by
    convert Real.rpow_inv_natCast_pow hT (by decide : (4 : ℕ) ≠ 0) using 1
    norm_num
  have hvis : (ν ^ (3 / 4 : ℝ)) ^ 4 = ν ^ 3 := by
    rw [← Real.rpow_mul_natCast hν.le]
    norm_num
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
  rwa [mul_pow, mul_pow, hroot, hvis]

end TauCeti
