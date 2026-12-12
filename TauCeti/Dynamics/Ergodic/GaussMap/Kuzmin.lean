/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.GaussMap.Duality
public import TauCeti.Dynamics.Ergodic.GaussMap.Contraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quantitative Gauss–Kuzmin theorem

Starting with Lebesgue probability on (0,1], the density after n iterations differs
uniformly from the Gauss density by at most (9/10)^n. The normalized iterates have small
oscillation by Lipschitz contraction, and conservation of mass fixes their weighted mean.
Integrating the density error gives an estimate proportional to the length of any Borel
event, in particular the digit interval (1/(a+1),1/a] for positive a.

The digit index starts at zero. The probability is over the initial point.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TauCeti.Gauss

/-- Density after `n` Gauss map steps starting with Lebesgue probability on the unit interval. -/
noncomputable def density (n : ℕ) := gaussDensityTransfer^[n] (fun _ ↦ 1)

/-- The next density is obtained by a single transfer. -/
theorem density_succ (n : ℕ) : density (n+1) = gaussDensityTransfer (density n) :=
  Function.iterate_succ_apply' _ _ _

/-- Every iterate of the initial density is continuous on the closed interval. -/
theorem density_cont (n : ℕ) : ContinuousOn (density n) (Icc 0 1) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih => rw [density_succ]; exact density_continuous ih

/-- Every iterate of the initial density integrates to one. -/
theorem density_mass (n : ℕ) : (∫ x in Ioc (0 : ℝ) 1, density n x) = 1 := by
  induction n with
  | zero => simp [density]
  | succ n ih =>
    rw [density_succ]
    have h := density_duality (density_cont n) (ψ := fun _ ↦ 1) measurable_const
      (C := 1) (by simp)
    simpa only [one_mul, ih] using h

private theorem normalized_density (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    (normalizedGaussTransfer^[n] (fun t ↦ 1+t)) x = (1+x)*density n x := by
  induction n generalizing x with
  | zero => simp [density]
  | succ n ih =>
    rw [Function.iterate_succ_apply', density_succ, ← transfer_conjugate _ hx]
    unfold normalizedGaussTransfer
    exact tsum_congr fun j ↦ congrArg (w j x * ·) (ih (v_mem_Icc j hx))

/-- The normalized densities have exponentially decreasing oscillation. -/
theorem density_oscillation (n : ℕ) {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |(1+x)*density n x - (1+y)*density n y| ≤ (9/10)^n := by
  have h := iterate_lipschitz_contraction (g := fun t ↦ 1+t) (M := 1)
    (by intro a _ b _; simp) n x hx y hy
  rw [normalized_density n hx, normalized_density n hy, mul_one] at h
  exact h.trans (mul_le_of_le_one_right (by positivity)
    (abs_le.mpr ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩))

private theorem integral_weight :
    (∫ x in Ioc (0 : ℝ) 1, (1+x)⁻¹) = Real.log 2 := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ x⁻¹) (1 : ℝ),
    integral_inv_of_pos (by norm_num) (by norm_num)]
  norm_num

private theorem weighted_error (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |(1+x)*density n x * Real.log 2 - 1| ≤ (9/10)^n * Real.log 2 := by
  let c := (1+x)*density n x
  let q : ℝ := (9/10)^n
  have hi : IntegrableOn (fun y : ℝ ↦ (1+y)⁻¹) (Ioc 0 1) := by
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
    exact (continuousOn_const.add continuousOn_id).inv₀ (fun y hy ↦ by
      change (1 : ℝ)+y ≠ 0
      linarith [hy.1])
  have hj : IntegrableOn (density n) (Ioc 0 1) :=
    (density_cont n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : |(∫ y in Ioc (0 : ℝ) 1, c * (1+y)⁻¹ - density n y)| ≤
      ∫ y in Ioc (0 : ℝ) 1, q * (1+y)⁻¹ := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply setIntegral_mono_on ((hi.const_mul c).sub hj).norm (hi.const_mul q) measurableSet_Ioc
    intro y hy
    have hp : 0 < 1+y := by linarith [hy.1]
    have h : c * (1+y)⁻¹ - density n y = (c - (1+y)*density n y)*(1+y)⁻¹ := by
      field_simp
    simp only [Pi.sub_apply, h, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hp)]
    exact mul_le_mul_of_nonneg_right (density_oscillation n hx (Ioc_subset_Icc_self hy))
      (inv_nonneg.mpr hp.le)
  rw [integral_sub (hi.const_mul c) hj, integral_const_mul, integral_const_mul,
    integral_weight, density_mass] at he
  exact he

/-- Uniform exponential bound for the error relative to the invariant density. -/
theorem density_uniform_error (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |density n x - 1/((1+x)*Real.log 2)| ≤ (9/10)^n := by
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hx0 := hx.1
  have hh : 0 < (1+x)*Real.log 2 := by positivity
  rw [← mul_le_mul_iff_left₀ hh, ← abs_of_pos hh, ← abs_mul, abs_of_pos hh, sub_mul,
    div_mul_cancel₀ _ hh.ne']
  rw [show density n x * ((1+x)*Real.log 2) = (1+x)*density n x * Real.log 2 by ring]
  apply (weighted_error n hx).trans
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp.le (by linarith)) (by positivity)

private theorem density_duality_iterate (n : ℕ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {C : ℝ} (hb : ∀ x, ‖ψ x‖ ≤ C) :
    (∫ x in Ioc (0 : ℝ) 1, ψ x * density n x) =
      ∫ x in Ioc (0 : ℝ) 1, ψ (gaussMap^[n] x) := by
  induction n generalizing ψ with
  | zero => simp [density]
  | succ n ih =>
    rw [density_succ, density_duality (density_cont n) hψ (fun x _ ↦ hb x)]
    simpa only [Function.comp_apply, Function.iterate_succ_apply'] using
      ih (ψ := ψ ∘ gaussMap) (hψ.comp measurable_gaussMap) (fun x ↦ hb (gaussMap x))

/-- The `n`th Gauss density integrates to the initial interval's mass of each Borel preimage. -/
theorem measureReal_preimage_iterate (n : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    (volume.restrict (Ioc (0 : ℝ) 1)).real ((gaussMap^[n]) ⁻¹' S) =
      ∫ y in S ∩ Ioc (0 : ℝ) 1, density n y := by
  classical
  let ψ := S.indicator (fun _ : ℝ ↦ (1 : ℝ))
  have hb (x : ℝ) : ‖ψ x‖ ≤ 1 := by by_cases hx : x ∈ S <;> simp [ψ, hx]
  have h := density_duality_iterate n (ψ := ψ) (measurable_const.indicator hS) hb
  have hpre (x : ℝ) : ψ (gaussMap^[n] x) = (((gaussMap^[n]) ⁻¹' S).indicator
      (1 : ℝ → ℝ)) x := by
    by_cases hx : gaussMap^[n] x ∈ S <;> simp [ψ, Set.indicator, hx]
  have hmul (x : ℝ) : ψ x * density n x = S.indicator (density n) x := by
    by_cases hx : x ∈ S <;> simp [ψ, hx]
  simp_rw [hpre, hmul] at h
  rw [integral_indicator_one (hS.preimage (measurable_gaussMap.iterate n)),
    setIntegral_indicator hS, Set.inter_comm] at h
  exact h.symm

private theorem reference_density_continuousOn :
    ContinuousOn (fun y : ℝ ↦ 1 / ((1+y)*Real.log 2)) (Icc 0 1) := by
  refine ContinuousOn.div (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun y : ℝ ↦ (1+y)*Real.log 2)
    continuousOn_const (by fun_prop) fun y hy ↦ ?_
  have hp : (0 : ℝ) < 1+y := by linarith [hy.1]
  exact (mul_pos hp (Real.log_pos one_lt_two)).ne'

/-- The real mass of a measurable set is the integral of the Gauss density
over its intersection with the fundamental interval. -/
theorem gaussMeasure_real_eq_setIntegral (S : Set ℝ) (hS : MeasurableSet S) :
    gaussMeasure.real S = ∫ y in S ∩ Ioc (0 : ℝ) 1, 1 / ((1+y)*Real.log 2) := by
  rw [measureReal_def, gaussMeasure_def, withDensity_apply _ hS,
    Measure.restrict_restrict hS]
  symm
  apply integral_eq_lintegral_of_nonneg_ae
  · exact ae_restrict_of_forall_mem (hS.inter measurableSet_Ioc) fun y hy ↦
      (one_div_pos.mpr (mul_pos (by linarith [hy.2.1]) (Real.log_pos one_lt_two))).le
  · exact (by fun_prop : Measurable (fun y : ℝ ↦ 1 / ((1+y)*Real.log 2))).aestronglyMeasurable

/-- The first digit cuts out a half-open interval. At zero this interval is empty. -/
theorem digit_inter_Ioc (a : ℕ) :
    {x : ℝ | ⌊x⁻¹⌋₊ = a} ∩ Ioc 0 1 = Ioc (1 / ((a : ℝ)+1)) (1 / (a : ℝ)) := by
  by_cases ha : 1 ≤ a
  case neg =>
    have hz : a = 0 := by omega
    subst a
    have he : {x : ℝ | ⌊x⁻¹⌋₊ = 0} ∩ Ioc 0 1 = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have hh : 1 ≤ ⌊x⁻¹⌋₊ := Nat.le_floor (by
        rw [← one_div, Nat.cast_one]
        exact (one_le_div hx.2.1).mpr hx.2.2)
      exact (Nat.ne_of_gt hh) hx.1
    rw [he]
    norm_num
  have ha1 : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have ha0 : 0 < (a : ℝ) := by linarith
  ext x
  constructor
  · rintro ⟨hd, hx⟩
    obtain ⟨hl, hu⟩ := (Nat.floor_eq_iff (inv_nonneg.mpr hx.1.le)).mp hd
    exact ⟨(one_div_lt (by positivity) hx.1).mpr (by simpa only [one_div] using hu),
      (le_one_div hx.1 ha0).mpr (by simpa only [one_div] using hl)⟩
  · intro hx
    have hx0 : 0 < x := lt_trans (by positivity) hx.1
    refine ⟨(Nat.floor_eq_iff (inv_nonneg.mpr hx0.le)).mpr ⟨?_, ?_⟩,
      hx0, hx.2.trans ((div_le_one ha0).mpr ha1)⟩
    · simpa only [one_div] using (le_one_div hx0 ha0).mp hx.2
    · simpa only [one_div] using (one_div_lt (by positivity) hx0).mp hx.1

private theorem gaussMeasure_real_digit (a : ℕ) :
    gaussMeasure.real {x : ℝ | ⌊x⁻¹⌋₊ = a} =
      Real.log (((a : ℝ)+1)^2 / ((a : ℝ)*(a+2))) / Real.log 2 := by
  by_cases ha : 1 ≤ a
  case neg =>
    rw [measureReal_def, ← gaussMeasure_inter_Ioc, digit_inter_Ioc, show a = 0 by omega]
    norm_num
  have ha1 : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have ha0 : 0 < (a : ℝ) := by linarith
  have hle : 1/((a : ℝ)+1) ≤ 1/(a : ℝ) :=
    one_div_le_one_div_of_le ha0 (by linarith)
  have hlo : 0 < 1 + 1/((a : ℝ)+1) := by positivity
  have hhi : 0 < 1 + 1/(a : ℝ) := by positivity
  rw [measureReal_def, ← gaussMeasure_inter_Ioc, digit_inter_Ioc a,
    gaussMeasure_Ioc (by positivity) hle ((div_le_one ha0).mpr ha1), ENNReal.toReal_ofReal
      (div_nonneg (sub_nonneg.mpr (Real.log_le_log hlo (by linarith)))
        (Real.log_pos one_lt_two).le),
    ← Real.log_div hhi.ne' hlo.ne']
  congr 2
  field_simp
  ring

private theorem volume_real_digit_inter_Ioc (a : ℕ) :
    volume.real ({x : ℝ | ⌊x⁻¹⌋₊ = a} ∩ Ioc 0 1) = 1 / ((a : ℝ)*(a+1)) := by
  by_cases ha : 1 ≤ a
  case neg =>
    rw [digit_inter_Ioc, show a = 0 by omega]
    norm_num
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  rw [digit_inter_Ioc a, Real.volume_real_Ioc_of_le
    (one_div_le_one_div_of_le ha0 (by linarith))]
  field_simp
  ring

/-- The probability error for any Borel event is bounded by the exponential rate times its
Lebesgue length inside the initial interval. -/
theorem event_error (n : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    |(volume.restrict (Ioc (0 : ℝ) 1)).real ((gaussMap^[n]) ⁻¹' S) - gaussMeasure.real S| ≤
      volume.real (S ∩ Ioc 0 1) * (9/10)^n := by
  let A := S ∩ Ioc (0 : ℝ) 1
  have ha : MeasurableSet A := hS.inter measurableSet_Ioc
  have hsub : A ⊆ Icc (0 : ℝ) 1 := fun _ h ↦ Ioc_subset_Icc_self h.2
  have hf : IntegrableOn (density n) A := (density_cont n).integrableOn_Icc.mono_set hsub
  have hg : IntegrableOn (fun y : ℝ ↦ 1 / ((1+y)*Real.log 2)) A :=
    reference_density_continuousOn.integrableOn_Icc.mono_set hsub
  rw [measureReal_preimage_iterate n hS, gaussMeasure_real_eq_setIntegral S hS,
    ← integral_sub hf hg, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hi : IntegrableOn (fun _ : ℝ ↦ (9/10 : ℝ)^n) A :=
    continuousOn_const.integrableOn_Icc.mono_set hsub
  have h := setIntegral_mono_on (hf.sub hg).norm hi ha (fun y hy ↦ by
    rw [Real.norm_eq_abs]
    exact density_uniform_error n (hsub hy))
  rw [setIntegral_const, smul_eq_mul] at h
  exact h

/-- The nth marginal from Lebesgue initial data, with an explicit digit-dependent factor.
At digit zero both the event probability and the totalized comparison value vanish. -/
theorem digit_marginal_error (a n : ℕ) :
    |(volume.restrict (Ioc (0 : ℝ) 1)).real {x | ⌊(gaussMap^[n] x)⁻¹⌋₊ = a} -
      Real.log (((a : ℝ)+1)^2/((a : ℝ)*(a+2))) / Real.log 2| ≤
      1/((a : ℝ)*(a+1)) * (9/10)^n := by
  have hs : MeasurableSet {x : ℝ | ⌊x⁻¹⌋₊ = a} :=
    (Nat.measurable_floor.comp measurable_inv) (measurableSet_singleton a)
  have h := event_error n hs
  rw [volume_real_digit_inter_Ioc a, gaussMeasure_real_digit a] at h
  exact h

/-- Uniform exponential convergence of the Gauss digit marginals with zero-based indexing. -/
theorem gauss_kuzmin :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ a n : ℕ,
      |(volume.restrict (Ioc (0 : ℝ) 1)).real {x | ⌊(gaussMap^[n] x)⁻¹⌋₊ = a} -
        Real.log (((a : ℝ)+1)^2/((a : ℝ)*(a+2))) / Real.log 2| ≤ C * ρ^n := by
  refine ⟨1/2, 9/10, by norm_num, by norm_num, by norm_num, fun a n ↦ ?_⟩
  apply (digit_marginal_error a n).trans
  by_cases ha : 1 ≤ a
  case neg =>
    rw [show a = 0 by omega]
    simp only [Nat.cast_zero, zero_mul, div_zero]
    positivity
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  exact mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by norm_num) (by nlinarith)) (by positivity)

end TauCeti.Gauss
