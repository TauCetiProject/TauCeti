/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.Kato
public import TauCeti.Analysis.PDE.Incompressible.OseenKernel.Semigroup
import TauCeti.Topology.Order.Interval.Basic

/-!
# Restarting the Navier–Stokes mild equation at positive times

At dimension exponent `p = d` and path exponent `r = 2d`, a mild solution whose
`t^(1/4)`-weighted path is continuous can be continued from its positive-time values.
The initial datum may have any finite Lebesgue exponent. These results supply the continuation
step used in a maximal-lifespan argument.

## Main results

* `oseenDuhamel_add` splits the time integral at the restart time.
* `IsNavierStokesMildSolution.restart` restarts the solution from its value in `Lʳ`.
* `IsNavierStokesMildSolution.eqOn_restart` identifies solutions with that restart datum.
* `IsNavierStokesMildSolution.exists_continuation_of_restart_weighted` glues the weighted
  original path to a continuous restarted solution. The unweighted specialization
  `IsNavierStokesMildSolution.exists_continuation_of_restart` preserves ordinary continuity.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q r : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [ENNReal.HolderTriple r r p]

/-- Split the Oseen time integral into heat evolution of its value at the cut and the
Duhamel integral of the translated paths. -/
theorem oseenDuhamel_add (hpq : p ≤ q) (hq : q ≠ ∞)
    {ν τ h : ℝ} (hν : 0 < ν) (hτ : 0 ≤ τ) (hh : 0 ≤ h)
    {u v : ℝ → Lp E r (volume : Measure E)}
    (hi : IntervalIntegrable (fun s ↦ oseenConvolutionL hpq (ν * (τ - s))
      (tensorLpL p (u s) (v s))) volume 0 τ)
    (hj : IntervalIntegrable (fun s ↦ oseenConvolutionL hpq (ν * (τ + h - s))
      (tensorLpL p (u s) (v s))) volume 0 (τ + h)) :
    oseenDuhamel hpq ν u v (τ + h) =
      (heatSemigroup hq).realOperator (ν * h) (oseenDuhamel hpq ν u v τ) +
      oseenDuhamel hpq ν (fun s ↦ u (τ + s)) (fun s ↦ v (τ + s)) h := by
  let F (s t : ℝ) := oseenConvolutionL hpq (ν * (t - s)) (tensorLpL p (u s) (v s))
  have hs₁ : IntervalIntegrable (fun s ↦ F s (τ + h)) volume 0 τ :=
    hj.mono_set (by
      rw [uIcc_of_le hτ, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right (by linarith))
  have hs₂ : IntervalIntegrable (fun s ↦ F s (τ + h)) volume τ (τ + h) :=
    hj.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_left hτ)
  rw [oseenDuhamel_def, ← intervalIntegral.integral_add_adjacent_intervals hs₁ hs₂]
  congr 1
  · rw [oseenDuhamel_def, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hi]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume τ] with s hne hs
    rw [uIoc_of_le hτ] at hs
    have ha := mul_pos hν (sub_pos.2 (lt_of_le_of_ne hs.2 hne))
    let a : ℝ≥0 := ⟨ν * (τ - s), ha.le⟩
    let b : ℝ≥0 := ⟨ν * h, mul_nonneg hν.le hh⟩
    have H := heatSemigroup_oseenConvolutionL hpq hq b (t := a) (show 0 < a from ha).ne'
      (tensorLpL p (u s) (v s))
    have hb : (heatSemigroup hq).realOperator (ν * h) = heatSemigroup (E := E) (F := E) hq b :=
      (heatSemigroup hq).realOperator_coe b
    rw [hb]
    simp only [F]
    rw [show ν * (τ + h - s) = ((b + a : ℝ≥0) : ℝ) by
      -- Addition of the two nonnegative times adds their underlying real values.
      change ν * (τ + h - s) = ν * h + ν * (τ - s)
      ring]
    exact H.symm
  · rw [oseenDuhamel_def]
    have H := intervalIntegral.integral_comp_add_left (a := 0) (b := h) (fun s ↦ F s (τ + h)) τ
    rw [add_zero] at H
    rw [← H]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [F]
    rw [show τ + h - (τ + s) = h - s by ring]

private theorem subcritical_mild_iff {ν T : ℝ} {a : Lp E r (volume : Measure E)}
    {u : ℝ → Lp E r (volume : Measure E)} (hr : r ≠ ∞) (hν : 0 < ν) :
    IsNavierStokesMildSolution p hr ν T a u ↔ ∀ t ∈ Ioc 0 T,
      u t = (heatSemigroup hr).realOperator (ν * t) a -
        oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u t := by
  rw [isNavierStokesMildSolution_iff_eq_sub_oseenDuhamel hr le_rfl hν]
  refine forall₂_congr fun t ht ↦ ?_
  rw [show heatConvolutionL (le_refl r) (ν * t) a = (heatSemigroup hr).realOperator (ν * t) a from
    Lp.ext (heatConvolutionL_ae_eq_realOperator hr le_rfl (mul_pos hν ht.1) a)]

private theorem heat_mild_endpoint {p₀ : ℝ≥0∞} [Fact (1 ≤ p₀)] {hp₀ : p₀ ≠ ∞}
    {hr : r ≠ ∞} {ν τ T h : ℝ} (hν : 0 ≤ ν) (hh : 0 ≤ h)
    {a : Lp E p₀ (volume : Measure E)} {u : ℝ → Lp E r (volume : Measure E)}
    (hu : IsNavierStokesMildSolution p hp₀ ν T a u) (hτ : τ ∈ Ioc 0 T) :
    ⇑((heatSemigroup hr).realOperator (ν * h)
      (u τ + oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u τ)) =ᵐ[volume]
      ⇑((heatSemigroup hp₀).realOperator (ν * (τ + h)) a) := by
  have H := heatSemigroup_realOperator_ae_eq_of_ae_eq hr hp₀ (mul_nonneg hν hh)
    (hu.add_oseenDuhamel_ae_eq hτ)
  rwa [← Semigroups.StronglyContinuousSemigroup.realOperator_add_apply _ _ _
    (mul_nonneg hν hh) (mul_nonneg hν hτ.1.le), show ν * h + ν * τ = ν * (τ + h) by ring] at H

/-- At a positive time, a Kato-class mild solution restarts from its value in `Lʳ`.
The original datum may lie in any finite-exponent `L^p₀`. -/
theorem IsNavierStokesMildSolution.restart {p₀ : ℝ≥0∞} [Fact (1 ≤ p₀)]
    {hp₀ : p₀ ≠ ∞} (hr : r ≠ ∞)
    (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) {ν T τ : ℝ} (hν : 0 < ν)
    {u₀ : Lp E p₀ (volume : Measure E)} {u : ℝ → Lp E r (volume : Measure E)}
    (hu : IsNavierStokesMildSolution p hp₀ ν T u₀ u)
    (hc : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • u s) (Icc 0 T)) (hτ : τ ∈ Ioc 0 T) :
    IsNavierStokesMildSolution p hr ν (T - τ) (u τ) (fun s ↦ u (τ + s)) := by
  rw [subcritical_mild_iff hr hν]
  intro h hh
  have ht : τ + h ∈ Ioc 0 T := ⟨add_pos hτ.1 hh.1, by linarith [hh.2]⟩
  have hi {t : ℝ} (ht : t ∈ Icc 0 T) :=
    intervalIntegrable_oseenConvolutionL_tensorLpL hd hν hc hc ht
  have hsplit := oseenDuhamel_add (ENNReal.HolderTriple.le r r p) hr hν hτ.1.le hh.1.le
    (hi ⟨hτ.1.le, hτ.2⟩) (hi ⟨ht.1.le, ht.2⟩)
  have H := heat_mild_endpoint (hr := hr) hν.le hh.1.le hu hτ
  have he := Lp.ext ((hu.add_oseenDuhamel_ae_eq ht).trans H.symm)
  rw [hsplit, map_add] at he
  apply eq_sub_iff_add_eq.mpr
  linear_combination (norm := abel) he

/-- Any Kato solution starting from the value at a positive time agrees with the translated
original solution for their common remaining lifetime. -/
theorem IsNavierStokesMildSolution.eqOn_restart {p₀ : ℝ≥0∞} [Fact (1 ≤ p₀)]
    {hp₀ : p₀ ≠ ∞} {hr : r ≠ ∞} (hd : (Module.finrank ℝ E : ℝ≥0∞) = p)
    {ν T τ S : ℝ} (hν : 0 < ν)
    {u₀ : Lp E p₀ (volume : Measure E)} {u v : ℝ → Lp E r (volume : Measure E)}
    (hu : IsNavierStokesMildSolution p hp₀ ν T u₀ u)
    (hc : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • u s) (Icc 0 T)) (hτ : τ ∈ Ioc 0 T)
    (hS : S ≤ T - τ) (hv : IsNavierStokesMildSolution p hr ν S (u τ) v)
    (hv' : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • v s) (Icc 0 S)) :
    EqOn (fun s ↦ u (τ + s)) v (Ioc 0 S) := by
  apply ((hu.restart hr hd hν hc hτ).mono hS).eqOn hv hd hν _ hv'
  have hmap : MapsTo (fun s ↦ τ + s) (Icc 0 S) (Icc 0 T) := fun s hs ↦
    ⟨by linarith [hs.1, hτ.1], by linarith [hs.2]⟩
  have hw := hc.comp (show ContinuousOn (fun s : ℝ ↦ τ + s) (Icc 0 S) by fun_prop) hmap
  have hn {s : ℝ} (hs : s ∈ Icc 0 S) : (τ + s) ^ (1 / 4 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (by linarith [hs.1, hτ.1]) _).ne'
  have ha : ContinuousOn (fun s ↦ (τ + s) ^ (1 / 4 : ℝ)) (Icc 0 S) := by fun_prop
  have hu' : ContinuousOn (fun s ↦ u (τ + s)) (Icc 0 S) := by
    refine ((ha.inv₀ fun s hs ↦ hn hs).smul hw).congr ?_
    intro s hs
    -- Evaluate the pointwise scalar action and the translated path at s.
    change u (τ + s) = ((τ + s) ^ (1 / 4 : ℝ))⁻¹ • ((τ + s) ^ (1 / 4 : ℝ) • u (τ + s))
    rw [smul_smul, inv_mul_cancel₀ (hn hs), one_smul]
  exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousOn.smul hu'

/-- Splicing a continuous restarted solution to a Kato path preserves its weighted continuity.
The original datum may be in any finite-exponent Lebesgue space. -/
theorem IsNavierStokesMildSolution.piecewise_restart_weighted
    {p₀ : ℝ≥0∞} [Fact (1 ≤ p₀)] {hp₀ : p₀ ≠ ∞}
    {ν τ T : ℝ} (hr : r ≠ ∞) (hd : (Module.finrank ℝ E : ℝ≥0∞) = p)
    (hν : 0 < ν) (hτ : 0 < τ)
    {a : Lp E p₀ (volume : Measure E)} {u v : ℝ → Lp E r (volume : Measure E)}
    (hu : IsNavierStokesMildSolution p hp₀ ν τ a u)
    (cu : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • u s) (Icc 0 τ))
    (hv : IsNavierStokesMildSolution p hr ν T (u τ) v) (cv : ContinuousOn v (Icc 0 T))
    (hv₀ : v 0 = u τ) :
    let z := (Iic τ).piecewise u fun t ↦ v (t - τ)
    IsNavierStokesMildSolution p hp₀ ν (τ + T) a z ∧
      ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • z s) (Icc 0 (τ + T)) ∧
      EqOn z u (Icc 0 τ) ∧ ∀ h ∈ Icc 0 T, z (τ + h) = v h := by
  intro z
  have he : EqOn z u (Icc 0 τ) := fun t ht ↦ ite_eq_left ht.2
  have hs (h : ℝ) (hh : h ∈ Icc 0 T) : z (τ + h) = v h := by
    rcases hh.1.eq_or_lt with rfl | hh'
    · simp [z, hv₀]
    · simp [z, not_le.mpr (lt_add_of_pos_right _ hh')]
  have cr : ContinuousOn (fun s : ℝ ↦ (τ + s) ^ (1 / 4 : ℝ)) (Icc 0 T) := by fun_prop
  have cw : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • z s) (Icc 0 (τ + T)) := by
    refine (continuousOn_piecewise_Iic_add cu (cr.smul cv) (by simp [hv₀])).congr ?_
    intro t _
    by_cases h : t ≤ τ <;> simp [z, Set.piecewise, h]
  refine ⟨(isNavierStokesMildSolution_iff hp₀).2 ?_, cw, he, hs⟩
  intro t ht
  by_cases htτ : t ≤ τ
  · have hpre := he.mono (Icc_subset_Icc_right htτ)
    rw [he ⟨ht.1.le, htτ⟩, oseenDuhamel_congr _ ht.1.le hpre hpre]
    exact (isNavierStokesMildSolution_iff hp₀).1 hu t ⟨ht.1, htτ⟩
  · let h := t - τ
    have hh : h ∈ Ioc 0 T := ⟨sub_pos.mpr (lt_of_not_ge htτ), by dsimp [h]; linarith [ht.2]⟩
    have ht' : t = τ + h := by dsimp [h]; ring
    have hi {s : ℝ} (hs' : s ∈ Icc 0 (τ + T)) :=
      intervalIntegrable_oseenConvolutionL_tensorLpL hd hν cw cw hs'
    have hsplit := oseenDuhamel_add (ENNReal.HolderTriple.le r r p) hr hν hτ.le hh.1.le
      (hi ⟨hτ.le, by linarith [hh.2, hh.1]⟩) (hi ⟨by linarith [hh.1], by linarith [hh.2]⟩)
    have hpost : EqOn (fun s ↦ z (τ + s)) v (Icc 0 h) := fun s hs' ↦
      hs s ⟨hs'.1, hs'.2.trans hh.2⟩
    rw [oseenDuhamel_congr _ hτ.le he he, oseenDuhamel_congr _ hh.1.le hpost hpost] at hsplit
    have heq : z t + oseenDuhamel (ENNReal.HolderTriple.le r r p) ν z z t =
        (heatSemigroup hr).realOperator (ν * h)
          (u τ + oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u τ) := by
      rw [ht', hs h ⟨hh.1.le, hh.2⟩, hsplit, (subcritical_mild_iff hr hν).1 hv h hh, map_add]
      abel
    have hheat := heat_mild_endpoint (hr := hr) hν.le hh.1.le hu ⟨hτ, le_rfl⟩
    rw [← ht', ← heq] at hheat
    filter_upwards [hheat, Lp.coeFn_add (z t)
      (oseenDuhamel (ENNReal.HolderTriple.le r r p) ν z z t)] with x hx hsum
    exact eq_sub_iff_add_eq.mpr (hsum.symm.trans hx)

/-- Splicing a continuous restarted solution to a Kato path preserves its weighted continuity.
The original datum may be in any finite-exponent Lebesgue space. -/
theorem IsNavierStokesMildSolution.exists_continuation_of_restart_weighted
    {p₀ : ℝ≥0∞} [Fact (1 ≤ p₀)] {hp₀ : p₀ ≠ ∞}
    {ν τ T : ℝ} (hr : r ≠ ∞) (hd : (Module.finrank ℝ E : ℝ≥0∞) = p)
    (hν : 0 < ν) (hτ : 0 < τ)
    {a : Lp E p₀ (volume : Measure E)} {u v : ℝ → Lp E r (volume : Measure E)}
    (hu : IsNavierStokesMildSolution p hp₀ ν τ a u)
    (cu : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • u s) (Icc 0 τ))
    (hv : IsNavierStokesMildSolution p hr ν T (u τ) v) (cv : ContinuousOn v (Icc 0 T))
    (hv₀ : v 0 = u τ) :
    ∃ z, IsNavierStokesMildSolution p hp₀ ν (τ + T) a z ∧
      ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • z s) (Icc 0 (τ + T)) ∧
      EqOn z u (Icc 0 τ) ∧ ∀ h ∈ Icc 0 T, z (τ + h) = v h :=
  ⟨_, hu.piecewise_restart_weighted hr hd hν hτ cu hv cv hv₀⟩

/-- Splicing two continuous mild solutions gives a solution continuous throughout the combined
interval, including the joining time. The initial datum may have any finite exponent. -/
theorem IsNavierStokesMildSolution.exists_continuation_of_restart
    {p₀ : ℝ≥0∞} [Fact (1 ≤ p₀)] {hp₀ : p₀ ≠ ∞}
    {ν τ T : ℝ} (hr : r ≠ ∞) (hd : (Module.finrank ℝ E : ℝ≥0∞) = p)
    (hν : 0 < ν) (hτ : 0 < τ)
    {a : Lp E p₀ (volume : Measure E)} {u v : ℝ → Lp E r (volume : Measure E)}
    (hu : IsNavierStokesMildSolution p hp₀ ν τ a u) (cu : ContinuousOn u (Icc 0 τ))
    (hv : IsNavierStokesMildSolution p hr ν T (u τ) v) (cv : ContinuousOn v (Icc 0 T))
    (hv₀ : v 0 = u τ) :
    ∃ z, IsNavierStokesMildSolution p hp₀ ν (τ + T) a z ∧ ContinuousOn z (Icc 0 (τ + T)) ∧
      EqOn z u (Icc 0 τ) ∧ ∀ h ∈ Icc 0 T, z (τ + h) = v h := by
  have cr : Continuous (fun t : ℝ ↦ t ^ (1 / 4 : ℝ)) := by fun_prop
  obtain ⟨hz, _, he, hs⟩ := hu.piecewise_restart_weighted hr hd hν hτ
    (cr.continuousOn.smul cu) hv cv hv₀
  exact ⟨_, hz, continuousOn_piecewise_Iic_add cu cv hv₀, he, hs⟩

end TauCeti
