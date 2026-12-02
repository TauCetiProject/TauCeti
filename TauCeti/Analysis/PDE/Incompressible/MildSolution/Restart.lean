/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.Kato
public import TauCeti.Analysis.PDE.Incompressible.OseenKernel.Semigroup

/-!
# Restarting the Navier–Stokes mild equation at positive times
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
    change oseenConvolutionL hpq (ν * (τ + h - s)) _ = _
    rw [show ν * (τ + h - s) = ((b + a : ℝ≥0) : ℝ) by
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

/-- At a positive time, a Kato-class mild solution restarts from its value in `Lʳ`.
The original datum may lie in any finite-exponent `L^p₀`. -/
theorem IsNavierStokesMildSolution.restart {p₀ : ℝ≥0∞} [Fact (1 ≤ p₀)]
    {hp₀ : p₀ ≠ ∞} (hr : r ≠ ∞)
    (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) {ν T τ : ℝ} (hν : 0 < ν)
    {u₀ : Lp E p₀ (volume : Measure E)} {u : ℝ → Lp E r (volume : Measure E)}
    (hu : IsNavierStokesMildSolution p hp₀ ν T u₀ u)
    (hc : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • u s) (Icc 0 T)) (hτ : τ ∈ Ioc 0 T) :
    IsNavierStokesMildSolution p hr ν (T - τ) (u τ) (fun s ↦ u (τ + s)) := by
  rw [isNavierStokesMildSolution_iff_eq_sub_oseenDuhamel hr le_rfl hν]
  intro h hh
  have ht : τ + h ∈ Ioc 0 T := ⟨add_pos hτ.1 hh.1, by linarith [hh.2]⟩
  have hi {t : ℝ} (ht : t ∈ Icc 0 T) :=
    intervalIntegrable_oseenConvolutionL_tensorLpL hd hν hc hc ht
  have hsplit := oseenDuhamel_add (ENNReal.HolderTriple.le r r p) hr hν hτ.1.le hh.1.le
    (hi ⟨hτ.1.le, hτ.2⟩) (hi ⟨ht.1.le, ht.2⟩)
  have hsame (v : Lp E r (volume : Measure E)) :
      heatConvolutionL (le_refl r) (ν * h) v = (heatSemigroup hr).realOperator (ν * h) v :=
    Lp.ext (heatConvolutionL_ae_eq_realOperator hr le_rfl (mul_pos hν hh.1) v)
  let b : ℝ≥0 := ⟨ν * h, (mul_pos hν hh.1).le⟩
  have hb₀ : (heatSemigroup hp₀).realOperator (ν * h) = heatSemigroup (E := E) (F := E) hp₀ b :=
    (heatSemigroup hp₀).realOperator_coe b
  have hbr : (heatSemigroup hr).realOperator (ν * h) = heatSemigroup (E := E) (F := E) hr b :=
    (heatSemigroup hr).realOperator_coe b
  have H := heatSemigroup_ae_eq_of_ae_eq hr hp₀ b (hu.add_oseenDuhamel_ae_eq hτ)
  rw [← hbr, ← hb₀, ← Semigroups.StronglyContinuousSemigroup.realOperator_add_apply _ _ _
    (mul_pos hν hh.1).le (mul_pos hν hτ.1).le, show ν * h + ν * τ = ν * (τ + h) by ring] at H
  have he := Lp.ext ((hu.add_oseenDuhamel_ae_eq ht).trans H.symm)
  rw [hsplit, map_add] at he
  rw [hsame]
  exact eq_sub_iff_add_eq.mpr (by grind [add_comm, add_left_comm, add_assoc])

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
    change u (τ + s) = ((τ + s) ^ (1 / 4 : ℝ))⁻¹ • ((τ + s) ^ (1 / 4 : ℝ) • u (τ + s))
    rw [smul_smul, inv_mul_cancel₀ (hn hs), one_smul]
  exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousOn.smul hu'

private theorem oseenDuhamel_congrOn {ν t : ℝ} (ht : 0 ≤ t)
    {u v : ℝ → Lp E r (volume : Measure E)} (h : EqOn u v (Icc 0 t)) :
    oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u t =
      oseenDuhamel (ENNReal.HolderTriple.le r r p) ν v v t := by
  simp only [oseenDuhamel_def]
  exact intervalIntegral.integral_congr fun s hs ↦ by rw [h (uIcc_of_le ht ▸ hs)]

private theorem continuousOn_pasteAt {F : Type*} [TopologicalSpace F] {u v : ℝ → F} {τ T : ℝ}
    (hu : ContinuousOn u (Icc 0 τ)) (hv : ContinuousOn v (Icc 0 T)) (h : v 0 = u τ) :
    ContinuousOn (fun t ↦ if t ≤ τ then u t else v (t - τ)) (Icc 0 (τ + T)) := by
  change ContinuousOn ((Iic τ).piecewise u (fun t ↦ v (t - τ))) _
  apply ContinuousOn.piecewise
  · intro a ha
    rw [frontier_Iic] at ha
    have he : a = τ := ha.2
    simpa [he] using h.symm
  · rw [isClosed_Iic.closure_eq]
    exact hu.mono fun t ht ↦ ⟨ht.1.1, ht.2⟩
  · apply hv.comp (by fun_prop)
    intro t ht
    have hh := ht.2
    rw [compl_Iic, closure_Ioi] at hh
    exact ⟨sub_nonneg.mpr hh, by linarith [ht.1.2]⟩

private theorem subcritical_mild_iff {ν T : ℝ} {a : Lp E r (volume : Measure E)}
    {u : ℝ → Lp E r (volume : Measure E)} (hr : r ≠ ∞) (hν : 0 < ν) :
    IsNavierStokesMildSolution p hr ν T a u ↔ ∀ t ∈ Ioc 0 T,
      u t = (heatSemigroup hr).realOperator (ν * t) a -
        oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u t := by
  rw [isNavierStokesMildSolution_iff_eq_sub_oseenDuhamel hr le_rfl hν]
  refine forall₂_congr fun t ht ↦ ?_
  rw [show heatConvolutionL (le_refl r) (ν * t) a = (heatSemigroup hr).realOperator (ν * t) a from
    Lp.ext (heatConvolutionL_ae_eq_realOperator hr le_rfl (mul_pos hν ht.1) a)]

/-- Splicing a continuous subcritical solution onto a positive-time endpoint continues the
original mild equation and preserves the initial value and all earlier path values. -/
theorem IsNavierStokesMildSolution.exists_continuation_of_restart
    {ν τ T : ℝ} (hr : r ≠ ∞) (hd : (Module.finrank ℝ E : ℝ≥0∞) = p)
    (hν : 0 < ν) (hτ : 0 < τ)
    {a : Lp E r (volume : Measure E)} {u v : ℝ → Lp E r (volume : Measure E)}
    (hu : IsNavierStokesMildSolution p hr ν τ a u) (cu : ContinuousOn u (Icc 0 τ))
    (hv : IsNavierStokesMildSolution p hr ν T (u τ) v) (cv : ContinuousOn v (Icc 0 T))
    (hv₀ : v 0 = u τ) :
    ∃ z, IsNavierStokesMildSolution p hr ν (τ + T) a z ∧ ContinuousOn z (Icc 0 (τ + T)) ∧
      EqOn z u (Icc 0 τ) ∧ ∀ h ∈ Icc 0 T, z (τ + h) = v h := by
  let z (t : ℝ) := if t ≤ τ then u t else v (t - τ)
  have cz : ContinuousOn z (Icc 0 (τ + T)) := continuousOn_pasteAt cu cv hv₀
  have he : EqOn z u (Icc 0 τ) := fun t ht ↦ ite_eq_left ht.2
  have hs (h : ℝ) (hh : h ∈ Icc 0 T) : z (τ + h) = v h := by
    rcases hh.1.eq_or_lt with rfl | hh'
    · simp [z, hv₀]
    · simp [z, not_le.mpr (lt_add_of_pos_right _ hh')]
  refine ⟨z, (subcritical_mild_iff hr hν).2 ?_, cz, he, hs⟩
  intro t ht
  by_cases htτ : t ≤ τ
  · rw [he ⟨ht.1.le, htτ⟩, oseenDuhamel_congrOn ht.1.le (he.mono (Icc_subset_Icc_right htτ))]
    exact (subcritical_mild_iff hr hν).1 hu t ⟨ht.1, htτ⟩
  · let h := t - τ
    have hh : h ∈ Ioc 0 T := ⟨sub_pos.mpr (lt_of_not_ge htτ), by dsimp [h]; linarith [ht.2]⟩
    have ht' : t = τ + h := by dsimp [h]; ring
    have cw : ContinuousOn (fun s ↦ s ^ (1 / 4 : ℝ) • z s) (Icc 0 (τ + T)) :=
      (show Continuous (fun s : ℝ ↦ s ^ (1 / 4 : ℝ)) by fun_prop).continuousOn.smul cz
    have hi {s : ℝ} (hs' : s ∈ Icc 0 (τ + T)) :=
      intervalIntegrable_oseenConvolutionL_tensorLpL hd hν cw cw hs'
    have hsplit := oseenDuhamel_add (ENNReal.HolderTriple.le r r p) hr hν hτ.le hh.1.le
      (hi ⟨hτ.le, by linarith [hh.2, hh.1]⟩) (hi ⟨by linarith [hh.1], by linarith [hh.2]⟩)
    rw [ht', hs h ⟨hh.1.le, hh.2⟩, hsplit,
      oseenDuhamel_congrOn hτ.le he,
      oseenDuhamel_congrOn hh.1.le (fun s hs' ↦ hs s ⟨hs'.1, hs'.2.trans hh.2⟩),
      (subcritical_mild_iff hr hν).1 hv h hh,
      (subcritical_mild_iff hr hν).1 hu τ ⟨hτ, le_rfl⟩, map_sub,
      show ν * (τ + h) = ν * h + ν * τ by ring,
      Semigroups.StronglyContinuousSemigroup.realOperator_add_apply _ _ _
        (mul_nonneg hν.le hh.1.le) (mul_nonneg hν.le hτ.le)]
    abel

end TauCeti
