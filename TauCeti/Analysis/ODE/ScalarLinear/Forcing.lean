/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Energy estimates for forced scalar linear equations

An integrating factor gives the absolutely continuous solution for integrable forcing
from an arbitrary initial time, uniquely characterized among continuous solutions by
the scalar integral equation.
For square-integrable forcing, the scalar equation gives the exact energy identity,
including the final weighted value.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.ScalarLinear

/-- The scalar heat mode with coefficient `c` at initial time `a` and forcing `f`. -/
def spectralMode (lambda a c : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-lambda * t) *
    (Real.exp (lambda * a) * c + ∫ s in a..t, Real.exp (lambda * s) * f s)

/-- The integrating-factor formula for the scalar heat mode. -/
theorem spectralMode_def (lambda a c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    spectralMode lambda a c f t = Real.exp (-lambda * t) *
      (Real.exp (lambda * a) * c + ∫ s in a..t, Real.exp (lambda * s) * f s) := (rfl)

/-- The integrating-factor construction is the scalar heat convolution. -/
theorem spectralMode_eq_exp_mul_add_integral (lambda a c t : ℝ) (f : ℝ → ℝ) :
    spectralMode lambda a c f t = Real.exp (-lambda * (t - a)) * c +
      ∫ s in a..t, Real.exp (-lambda * (t - s)) * f s := by
  rw [spectralMode_def]
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  have he (s : ℝ) : Real.exp (-lambda * t) * Real.exp (lambda * s) =
      Real.exp (-lambda * (t - s)) := by
    rw [mul_comm (Real.exp (-lambda * t))]
    simpa only [neg_mul] using (TauCeti.exp_neg_mul_sub lambda t s).symm
  rw [← mul_assoc, he a]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [← mul_assoc, he s]

/-- At the initial time the mode has its prescribed coefficient. -/
@[simp] theorem spectralMode_self (lambda a c : ℝ) (f : ℝ → ℝ) :
    spectralMode lambda a c f a = c := by
  simp [spectralMode_eq_exp_mul_add_integral]

/-- Integrable forcing produces an absolutely continuous scalar heat mode. -/
theorem absolutelyContinuousOnInterval_spectralMode
    {lambda a c T : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a T) :
    AbsolutelyContinuousOnInterval (spectralMode lambda a c f) a T := by
  have he : Continuous (fun s : ℝ => Real.exp (lambda * s)) := by fun_prop
  have hi := hf.continuousOn_mul he.continuousOn
  have hprimitive := hi.absolutelyContinuousOnInterval_intervalIntegral
    (c := a) (by simp)
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => Real.exp (lambda * a) * c) a T :=
    (contDiff_const.contDiffOn : ContDiffOn ℝ 1 (fun _ : ℝ => Real.exp (lambda * a) * c)
      (uIcc a T)).absolutelyContinuousOnInterval
  have hdecay : AbsolutelyContinuousOnInterval
      (fun s : ℝ => Real.exp (-lambda * s)) a T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    fun_prop
  rw [funext (spectralMode_def lambda a c f)]
  exact hdecay.fun_mul (hconst.fun_add hprimitive)

/-- The actual mode formula satisfies the equation almost everywhere. -/
theorem ae_hasDerivAt_spectralMode
    {lambda a c T : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a T) :
    ∀ᵐ t, t ∈ uIcc a T →
      HasDerivAt (spectralMode lambda a c f)
        (f t - lambda * spectralMode lambda a c f t) t := by
  have he : Continuous (fun s : ℝ => Real.exp (lambda * s)) := by fun_prop
  have hi := hf.continuousOn_mul he.continuousOn
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht hmem
  have hprimitive := (hasDerivAt_const t (Real.exp (lambda * a) * c)).add (ht hmem a (by simp))
  have hp := (Real.hasDerivAt_exp_mul (-lambda) t).mul hprimitive
  rw [funext (spectralMode_def lambda a c f)]
  apply hp.congr_deriv
  have hcancel : Real.exp (-lambda * t) * Real.exp (lambda * t) = 1 := by
    rw [mul_comm]
    simpa only [sub_zero, mul_zero, neg_mul, Real.exp_zero] using
      Real.exp_mul_exp_neg_mul_sub lambda t 0
  calc
    -lambda * Real.exp (-lambda * t) *
          (Real.exp (lambda * a) * c + ∫ s in a..t, Real.exp (lambda * s) * f s) +
        Real.exp (-lambda * t) * (0 + Real.exp (lambda * t) * f t) =
      -lambda * (Real.exp (-lambda * t) *
          (Real.exp (lambda * a) * c + ∫ s in a..t, Real.exp (lambda * s) * f s)) +
        (Real.exp (-lambda * t) * Real.exp (lambda * t)) * f t := by ring
    _ = f t - lambda * (Real.exp (-lambda * t) *
          (Real.exp (lambda * a) * c + ∫ s in a..t, Real.exp (lambda * s) * f s)) := by
      rw [hcancel]
      ring

/-- Square integrability of the equation's time-derivative expression. -/
theorem intervalIntegrable_sub_mul_spectralMode_sq
    {lambda a c T : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a T)
    (hf2 : IntervalIntegrable (fun t => f t ^ 2) volume a T) :
    IntervalIntegrable
      (fun t => (f t - lambda * spectralMode lambda a c f t) ^ 2) volume a T := by
  have hu := (absolutelyContinuousOnInterval_spectralMode
    (lambda := lambda) (c := c) hf).continuousOn
  have hcross : IntervalIntegrable
      (fun t => 2 * lambda * spectralMode lambda a c f t * f t) volume a T :=
    hf.continuousOn_mul (continuousOn_const.mul hu)
  have hA : IntervalIntegrable
      (fun t => (lambda * spectralMode lambda a c f t) ^ 2) volume a T :=
    ((continuousOn_const.mul hu).pow 2).intervalIntegrable
  apply ((hf2.sub hcross).add hA).congr
  intro t _
  ring

/-- The solution equals its initial value plus the integral of its derivative. -/
theorem spectralMode_eq_add_integral_sub_mul
    {lambda a c t : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a t) :
    spectralMode lambda a c f t = c +
      ∫ s in a..t, f s - lambda * spectralMode lambda a c f s := by
  have hu := absolutelyContinuousOnInterval_spectralMode
    (lambda := lambda) (c := c) hf
  have hprimitive := hu.integral_eq_sub_of_ae_hasDerivAt
    ((ae_hasDerivAt_spectralMode (lambda := lambda) (c := c) hf).mono fun _ hs hmem ↦
      hs (uIoc_subset_uIcc hmem))
  rw [spectralMode_self] at hprimitive
  linarith

/-- A continuous solution of the scalar integral equation agrees with the spectral mode
throughout the interval between its initial and final times. -/
theorem eqOn_spectralMode_of_eq_add_integral_sub_mul
    {lambda a c T : ℝ} {f u : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a T) (hu : ContinuousOn u (uIcc a T))
    (heq : ∀ t ∈ uIcc a T, u t = c + ∫ s in a..t, f s - lambda * u s) :
    EqOn u (spectralMode lambda a c f) (uIcc a T) := by
  let M : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ (-lambda) • 1
  have hM : IntegrableOn M (uIcc a T) :=
    continuousOn_const.integrableOn_compact isCompact_uIcc
  have hpicard (v : ℝ → ℝ) (t : ℝ) :
      ODE.picard (fun s z ↦ M s z + f s) a c v t =
        c + ∫ s in a..t, f s - lambda * v s := by
    simp [ODE.picard_apply, M, smul_eq_mul, sub_eq_add_neg, add_comm]
  exact eqOn_of_forall_mem_Icc_eq_picard (M := M) (F := f) (x₀ := c)
    (a := a ⊓ T) (b := a ⊔ T) left_mem_uIcc hM ((intervalIntegrable_iff').mp hf) hu
    (absolutelyContinuousOnInterval_spectralMode hf).continuousOn
    (fun t ht ↦ (heq t ht).trans (hpicard u t).symm)
    (fun t ht ↦ (spectralMode_eq_add_integral_sub_mul
      (hf.mono_set (uIcc_subset_uIcc_left ht))).trans (hpicard _ t).symm)

/-- Exact scalar maximal regularity for integrable square forcing. -/
theorem spectralMode_energy_identity_of_intervalIntegrable
    {lambda a c T : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a T)
    (hf2 : IntervalIntegrable (fun t => f t ^ 2) volume a T) :
    (∫ t in a..T, (f t - lambda * spectralMode lambda a c f t) ^ 2) +
        (∫ t in a..T, (lambda * spectralMode lambda a c f t) ^ 2) +
        lambda * spectralMode lambda a c f T ^ 2 =
      (∫ t in a..T, f t ^ 2) + lambda * c ^ 2 := by
  set u := spectralMode lambda a c f
  have huAC : AbsolutelyContinuousOnInterval u a T :=
    absolutelyContinuousOnInterval_spectralMode hf
  have hu := huAC.continuousOn
  have hdu : IntervalIntegrable (fun t => f t - lambda * u t) volume a T :=
    hf.sub ((continuousOn_const.mul hu).intervalIntegrable)
  have hD : IntervalIntegrable (fun t => (f t - lambda * u t) ^ 2) volume a T :=
    intervalIntegrable_sub_mul_spectralMode_sq hf hf2
  have hA : IntervalIntegrable (fun t => (lambda * u t) ^ 2) volume a T :=
    ((continuousOn_const.mul hu).pow 2).intervalIntegrable
  have hR : IntervalIntegrable
      (fun t => 2 * lambda * u t * (f t - lambda * u t)) volume a T :=
    hdu.continuousOn_mul (continuousOn_const.mul hu)
  have hprimitive (t : ℝ) (ht : t ∈ uIcc a T) :
      u t = c + ∫ s in a..t, f s - lambda * u s :=
    spectralMode_eq_add_integral_sub_mul (hf.mono_set (uIcc_subset_uIcc_left ht))
  have hq := TauCeti.intervalIntegral.sq_add_integral_sub_sq (A := ℝ) c
    (a := a) (by simp : IntervalIntegrable (fun t => f t - lambda * u t) volume a a) hdu
  have hq' : u T ^ 2 - c ^ 2 = 2 * ∫ t in a..T, (f t - lambda * u t) * u t := by
    rw [intervalIntegral.integral_same, add_zero, ← hprimitive T right_mem_uIcc] at hq
    rw [hq]
    congr 1
    exact intervalIntegral.integral_congr fun t ht => by rw [hprimitive t ht]
  have hftc : (∫ t in a..T, 2 * lambda * u t * (f t - lambda * u t)) =
      lambda * u T ^ 2 - lambda * c ^ 2 := by
    rw [← mul_sub, hq', ← mul_assoc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have hsplit : (∫ t in a..T, f t ^ 2) =
      (∫ t in a..T, (f t - lambda * u t) ^ 2) +
      (∫ t in a..T, (lambda * u t) ^ 2) +
      (∫ t in a..T, 2 * lambda * u t * (f t - lambda * u t)) := by
    rw [← intervalIntegral.integral_add hD hA,
      ← intervalIntegral.integral_add (hD.add hA) hR]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [hftc] at hsplit
  linarith

/-- The same exact energy identity holds for arbitrary time-L2 forcing. -/
theorem spectralMode_energy_identity_of_memLp
    {lambda a c T : ℝ} {f : ℝ → ℝ} (hT : a ≤ T)
    (hf : MemLp f 2 (volume.restrict (Ioc a T))) :
    (∫ t in a..T, (f t - lambda * spectralMode lambda a c f t) ^ 2) +
        (∫ t in a..T, (lambda * spectralMode lambda a c f t) ^ 2) +
        lambda * spectralMode lambda a c f T ^ 2 =
      (∫ t in a..T, f t ^ 2) + lambda * c ^ 2 := by
  exact spectralMode_energy_identity_of_intervalIntegrable
    (hf.intervalIntegrable_of_Ioc (by norm_num) hT)
    (hf.intervalIntegrable_sq_of_Ioc hT)

/-- The integrated derivative and multiplier energies are bounded by the forcing energy plus
the weighted initial value. -/
theorem spectralMode_energy_le_of_memLp
    {lambda a c T : ℝ} {f : ℝ → ℝ} (hlambda : 0 ≤ lambda) (hT : a ≤ T)
    (hf : MemLp f 2 (volume.restrict (Ioc a T))) :
    (∫ t in a..T, (f t - lambda * spectralMode lambda a c f t) ^ 2) +
        (∫ t in a..T, (lambda * spectralMode lambda a c f t) ^ 2) ≤
      (∫ t in a..T, f t ^ 2) + lambda * c ^ 2 :=
  (le_add_of_nonneg_right (mul_nonneg hlambda (sq_nonneg _))).trans_eq
    (spectralMode_energy_identity_of_memLp hT hf)

/-- The extended-integral derivative and multiplier energy bound, including initial energy. -/
theorem spectralMode_lintegral_energy_le_of_memLp
    {lambda a c T : ℝ} {f : ℝ → ℝ} (hlambda : 0 ≤ lambda)
    (hf : MemLp f 2 (volume.restrict (Ioc a T))) :
    (∫⁻ t, ENNReal.ofReal ((f t - lambda * spectralMode lambda a c f t) ^ 2)
      ∂(volume.restrict (Ioc a T))) +
    (∫⁻ t, ENNReal.ofReal ((lambda * spectralMode lambda a c f t) ^ 2)
      ∂(volume.restrict (Ioc a T))) ≤
    (∫⁻ t, ENNReal.ofReal (f t ^ 2) ∂(volume.restrict (Ioc a T))) +
      ENNReal.ofReal (lambda * c ^ 2) := by
  by_cases hT : a ≤ T
  swap
  · simp [Ioc_eq_empty_of_le (le_of_not_ge hT)]
  have hfi := hf.intervalIntegrable_of_Ioc (by norm_num) hT
  have hfi2 := hf.intervalIntegrable_sq_of_Ioc hT
  have hD := (intervalIntegrable_sub_mul_spectralMode_sq
    (lambda := lambda) (c := c) hfi hfi2).1
  have hu := (absolutelyContinuousOnInterval_spectralMode
    (lambda := lambda) (c := c) hfi).continuousOn
  have hA : Integrable (fun t => (lambda * spectralMode lambda a c f t) ^ 2)
      (volume.restrict (Ioc a T)) :=
    (((continuousOn_const.mul hu).pow 2).intervalIntegrable (μ := volume)).1
  rw [← ofReal_integral_eq_lintegral_ofReal hD (Filter.Eventually.of_forall (fun _ => sq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hA (Filter.Eventually.of_forall (fun _ => sq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hfi2.1
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)),
    ← ENNReal.ofReal_add (integral_nonneg (fun _ => sq_nonneg _))
      (integral_nonneg (fun _ => sq_nonneg _)),
    ← ENNReal.ofReal_add (integral_nonneg (fun _ => sq_nonneg _))
      (mul_nonneg hlambda (sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  simpa only [intervalIntegral.integral_of_le hT] using
    (spectralMode_energy_le_of_memLp (c := c) hlambda hT hf)

/-- Prefix energy controls the half-generator trace for integrable squares. -/
theorem spectralMode_trace_energy_le_of_intervalIntegrable
    {lambda a c t : ℝ} {f : ℝ → ℝ} (ht : a ≤ t)
    (hf : IntervalIntegrable f volume a t)
    (hf2 : IntervalIntegrable (fun s => f s ^ 2) volume a t) :
    lambda * spectralMode lambda a c f t ^ 2 ≤
      (∫ s in a..t, f s ^ 2) + lambda * c ^ 2 := by
  have he := spectralMode_energy_identity_of_intervalIntegrable
    (lambda := lambda) (c := c) hf hf2
  have hD : 0 ≤ ∫ s in a..t,
      (f s - lambda * spectralMode lambda a c f s) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall ht (fun _ => sq_nonneg _)
  have hA : 0 ≤ ∫ s in a..t,
      (lambda * spectralMode lambda a c f s) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall ht (fun _ => sq_nonneg _)
  linarith

/-- Arbitrary time-L2 forcing has the same pointwise trace estimate. -/
theorem spectralMode_trace_energy_le_of_memLp
    {lambda a c t : ℝ} {f : ℝ → ℝ} (ht : a ≤ t)
    (hf : MemLp f 2 (volume.restrict (Ioc a t))) :
    lambda * spectralMode lambda a c f t ^ 2 ≤
      (∫ s in a..t, f s ^ 2) + lambda * c ^ 2 := by
  exact spectralMode_trace_energy_le_of_intervalIntegrable ht
    (hf.intervalIntegrable_of_Ioc (by norm_num) ht) (hf.intervalIntegrable_sq_of_Ioc ht)

end TauCeti.ScalarLinear
