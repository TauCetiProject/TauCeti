/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate
public import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
public import Mathlib.Analysis.Complex.Liouville
public import TauCeti.Analysis.RCLike.Basic

/-!
# Exponential growth of Serre iterates

For holomorphic upper-half-plane functions, uniform exponential bounds at imaginary infinity
are preserved by normalized and Serre derivatives and by changing-weight Serre iteration.

The estimates retain every real rate, including decay, and supply growth bounds for the
modular Wronskian at the cusp.
-/

public noncomputable section

open Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups ModularForm

namespace TauCeti

/-- A unit-circle bound controls the normalized derivative at its center. -/
theorem norm_normalizedDerivOfComplex_le_of_forall_mem_sphere_norm_le {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) {z : ℍ} (hz : 1 < z.im) {M : ℝ}
    (hM : ∀ w ∈ Metric.sphere (z : ℂ) 1, ‖(f ∘ UpperHalfPlane.ofComplex) w‖ ≤ M) :
    ‖Derivative.normalizedDerivOfComplex f z‖ ≤
      ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * M := by
  have him : ∀ w ∈ Metric.closedBall (z : ℂ) 1, 0 < w.im := by
    intro w hw
    have h := RCLike.abs_im_sub_le_of_mem_closedBall hw
    simp only [RCLike.im_eq_complex_im, UpperHalfPlane.coe_im] at h
    rw [abs_le] at h
    linarith [h.1]
  have hd : ‖deriv (f ∘ UpperHalfPlane.ofComplex) (z : ℂ)‖ ≤ M := by
    simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0 : ℝ) < 1)
      ((UpperHalfPlane.mdifferentiable_iff.mp hf).diffContOnCl_ball
        fun w hw => him w hw) hM
  calc
    ‖Derivative.normalizedDerivOfComplex f z‖ =
        ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
          ‖deriv (f ∘ UpperHalfPlane.ofComplex) (z : ℂ)‖ := by
      simp [Derivative.normalizedDerivOfComplex]
    _ ≤ ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * M := by gcongr

/-- A normalized derivative of a holomorphic function of finite exponential growth again has
the same exponential rate, including negative rates. The unit-circle variation contributes
only the constant factor `exp |C|`. -/
theorem normalizedDerivOfComplex_isBigO_exp {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) {C : ℝ}
    (hgrowth : f =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C * z.im)) :
    Derivative.normalizedDerivOfComplex f =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C * z.im) := by
  rw [Asymptotics.isBigO_iff] at hgrowth ⊢
  obtain ⟨c, hc⟩ := hgrowth
  have hcmem : {z : ℍ | ‖f z‖ ≤ c * ‖Real.exp (C * z.im)‖} ∈
      UpperHalfPlane.atImInfty := hc
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hcmem
  refine ⟨‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * (|c| * Real.exp |C|), ?_⟩
  apply (UpperHalfPlane.atImInfty_mem _).mpr
  refine ⟨max (A + 1) 2, fun z hz => ?_⟩
  have hzA : A + 1 ≤ z.im := (le_max_left _ _).trans hz
  have hz2 : 2 ≤ z.im := (le_max_right _ _).trans hz
  have hcircle (w : ℂ) (hw : w ∈ Metric.sphere (z : ℂ) 1) :
      ‖(f ∘ UpperHalfPlane.ofComplex) w‖ ≤ |c| * Real.exp |C| * Real.exp (C * z.im) := by
    have hwabs := RCLike.abs_im_sub_le_of_mem_closedBall
      (Metric.sphere_subset_closedBall hw)
    simp only [RCLike.im_eq_complex_im, UpperHalfPlane.coe_im] at hwabs
    rw [abs_le] at hwabs
    have hwA : A ≤ w.im := by linarith [hwabs.1]
    have hwpos : 0 < w.im := by linarith [hwabs.1, hz2]
    have hbound := hA ⟨w, hwpos⟩ hwA
    have hbound' : ‖f ⟨w, hwpos⟩‖ ≤ c * ‖Real.exp (C * w.im)‖ := by
      simpa only [Set.mem_ofPred_eq, UpperHalfPlane.mk_im] using hbound
    simp only [Real.norm_eq_abs, Real.abs_exp] at hbound'
    rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hwpos]
    calc
      ‖f ⟨w, hwpos⟩‖ ≤ c * Real.exp (C * w.im) := hbound'
      _ ≤ |c| * Real.exp (C * w.im) := by
        gcongr
        exact le_abs_self c
      _ ≤ |c| * Real.exp |C| * Real.exp (C * z.im) := by
        rw [mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg c)
        have hdist : |w.im - z.im| ≤ 1 := abs_le.mpr hwabs
        have hprod := mul_le_mul_of_nonneg_left hdist (abs_nonneg C)
        rw [← abs_mul, mul_one] at hprod
        have hboundC := (le_abs_self (C * (w.im - z.im))).trans hprod
        linarith
  have hzstrict : 1 < z.im := by linarith
  refine
    (norm_normalizedDerivOfComplex_le_of_forall_mem_sphere_norm_le hf hzstrict hcircle).trans ?_
  simp only [Real.norm_eq_abs, Real.abs_exp]
  ring_nf
  exact le_rfl

/-- The Serre derivative preserves the exact exponential rate, including exponential decay.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. -/
theorem serreDerivative_isBigO_exp (w : ℂ) {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) {C : ℝ}
    (hgrowth : f =O[UpperHalfPlane.atImInfty] fun z => Real.exp (C * z.im)) :
    Derivative.serreDerivative w f =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C * z.im) := by
  have hD := normalizedDerivOfComplex_isBigO_exp hf hgrowth
  have hEf : (fun z => (w * 12⁻¹) * EisensteinSeries.E2 z * f z) =O[
      UpperHalfPlane.atImInfty] fun z => Real.exp (C * z.im) := by
    have hw : (fun _ : ℍ => w * 12⁻¹) =O[UpperHalfPlane.atImInfty]
        fun _ => (1 : ℝ) := Filter.const_boundedAtFilter _ _
    have hE : EisensteinSeries.E2 =O[UpperHalfPlane.atImInfty]
        fun _ => (1 : ℝ) := EisensteinSeries.isBoundedAtImInfty_E2
    simpa only [one_mul] using
      (hw.mul hE).mul hgrowth
  exact hD.sub hEf

/-- Every actual changing-weight Serre iterate has finite exponential growth, derived from the
growth of the original function.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. -/
theorem serreIter_isBigO_exp (k : ℤ) (n : ℕ) {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) {C : ℝ}
    (hgrowth : f =O[UpperHalfPlane.atImInfty] fun z => Real.exp (C * z.im)) :
    serreIter k n f =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C * z.im) := by
  induction n with
  | zero => simpa using hgrowth
  | succ n ih =>
      have h := serreDerivative_isBigO_exp
        (((k + 2 * (n : ℤ) : ℤ) : ℂ))
        (mdifferentiable_serreIter hf k n) ih
      simpa only [serreIter_succ] using h

end TauCeti
