/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.NormalizedJet
public import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Exponential growth of changing-weight Serre jets

This stage of the actual global divisor construction uses the canonical Serre iterates and
modular Wronskian from main. Only the growth estimates specific to cusp descent are supplied here.
The component bounds are uniform over all real parts at `atImInfty`, not just a cusp strip.
They do not cover arbitrary logarithmic or nonunitary-translation families.

This work was aided by Muse Spark and Codex.
-/

public noncomputable section

open Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups ModularForm

namespace TauCeti.GlobalWronskianValence

/-- The weight of the actual modular Wronskian of a rank-`r`, weight-`k` family. -/
@[expose] public def totalWeight (r : ℕ) (k : ℤ) : ℤ := (r : ℤ) * (k + (r : ℤ) - 1)

private lemma norm_normalizedDeriv_le_on_unit_circle {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) {z : ℍ} (hz : 1 < z.im) {M : ℝ}
    (hM : ∀ w ∈ Metric.sphere (z : ℂ) 1, ‖(f ∘ UpperHalfPlane.ofComplex) w‖ ≤ M) :
    ‖Derivative.normalizedDerivOfComplex f z‖ ≤
      ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * M := by
  have him : ∀ w ∈ Metric.closedBall (z : ℂ) 1, 0 < w.im := by
    intro w hw
    have h := (Complex.abs_im_le_norm (w - (z : ℂ))).trans
      (mem_closedBall_iff_norm.mp hw)
    rw [Complex.sub_im, UpperHalfPlane.coe_im, abs_le] at h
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
finite exponential growth.  The doubled rate is convenient for iteration and avoids any
boundedness hypothesis. -/
theorem normalizedDeriv_isBigO_exp {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : f =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C * z.im)) :
    Derivative.normalizedDerivOfComplex f =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp ((2 * C) * z.im) := by
  rw [Asymptotics.isBigO_iff] at hgrowth ⊢
  obtain ⟨c, hc⟩ := hgrowth
  have hcmem : {z : ℍ | ‖f z‖ ≤ c * ‖Real.exp (C * z.im)‖} ∈
      UpperHalfPlane.atImInfty := hc
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hcmem
  refine ⟨‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * |c|, ?_⟩
  apply (UpperHalfPlane.atImInfty_mem _).mpr
  refine ⟨max (A + 1) 2, fun z hz => ?_⟩
  have hzA : A + 1 ≤ z.im := (le_max_left _ _).trans hz
  have hz2 : 2 ≤ z.im := (le_max_right _ _).trans hz
  have hcircle (w : ℂ) (hw : w ∈ Metric.sphere (z : ℂ) 1) :
      ‖(f ∘ UpperHalfPlane.ofComplex) w‖ ≤ |c| * Real.exp ((2 * C) * z.im) := by
    have hwabs := Complex.abs_im_le_norm (w - (z : ℂ))
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    rw [hw] at hwabs
    rw [Complex.sub_im, UpperHalfPlane.coe_im, abs_le] at hwabs
    have hwA : A ≤ w.im := by linarith [hwabs.1]
    have hwpos : 0 < w.im := by linarith [hwabs.1, hz2]
    have hbound := hA ⟨w, hwpos⟩ hwA
    change ‖f ⟨w, hwpos⟩‖ ≤ c * ‖Real.exp (C * w.im)‖ at hbound
    simp only [Real.norm_eq_abs, Real.abs_exp] at hbound
    rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hwpos]
    calc
      ‖f ⟨w, hwpos⟩‖ ≤ c * Real.exp (C * w.im) := hbound
      _ ≤ |c| * Real.exp (C * w.im) := by
        gcongr
        exact le_abs_self c
      _ ≤ |c| * Real.exp ((2 * C) * z.im) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg c)
        have hwim : w.im ≤ 2 * z.im := by linarith [hwabs.2, hz2]
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (mul_le_mul_of_nonneg_left hwim hC)
  have hzstrict : 1 < z.im := by linarith
  refine (norm_normalizedDeriv_le_on_unit_circle hf hzstrict hcircle).trans ?_
  simp only [Real.norm_eq_abs, Real.abs_exp]
  ring_nf
  exact le_rfl

/-- The Serre derivative preserves finite exponential growth, with a harmless doubling of a
nonnegative rate.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. -/
theorem serreDerivative_isBigO_exp (w : ℂ) {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : f =O[UpperHalfPlane.atImInfty] fun z => Real.exp (C * z.im)) :
    Derivative.serreDerivative w f =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp ((2 * C) * z.im) := by
  have hD := normalizedDeriv_isBigO_exp hf hC hgrowth
  have hEf : (fun z => (w * 12⁻¹) * EisensteinSeries.E2 z * f z) =O[
      UpperHalfPlane.atImInfty] fun z => Real.exp (C * z.im) := by
    have hw : (fun _ : ℍ => w * 12⁻¹) =O[UpperHalfPlane.atImInfty]
        fun _ => (1 : ℝ) := Filter.const_boundedAtFilter _ _
    have hE : EisensteinSeries.E2 =O[UpperHalfPlane.atImInfty]
        fun _ => (1 : ℝ) := EisensteinSeries.isBoundedAtImInfty_E2
    simpa only [one_mul] using
      (hw.mul hE).mul hgrowth
  exact hD.sub (TauCeti.UpperHalfPlane.isBigO_exp_mul_im_of_le (by linarith) hEf)

/-- Every actual changing-weight Serre iterate has finite exponential growth, derived from the
growth of the original function.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. -/
theorem serreIter_isBigO_exp (k : ℤ) (n : ℕ) {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : f =O[UpperHalfPlane.atImInfty] fun z => Real.exp (C * z.im)) :
    serreIter k n f =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (((2 : ℝ) ^ n * C) * z.im) := by
  induction n with
  | zero => simpa using hgrowth
  | succ n ih =>
      have hrate : 0 ≤ (2 : ℝ) ^ n * C := mul_nonneg (by positivity) hC
      have h := serreDerivative_isBigO_exp
        (((k + 2 * (n : ℤ) : ℤ) : ℂ))
        (mdifferentiable_serreIter hf k n) hrate ih
      simpa only [serreIter_succ, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h

end TauCeti.GlobalWronskianValence
