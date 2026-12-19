/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Energy estimates for forced scalar linear equations

An integrating factor gives the absolutely continuous solution for integrable forcing.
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

/-- The scalar heat mode with initial coefficient `c` and forcing `f`. -/
def spectralMode (lambda c : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-lambda * t) *
    (c + ∫ s in (0 : ℝ)..t, Real.exp (lambda * s) * f s)

/-- The integrating-factor formula for the scalar heat mode. -/
theorem spectralMode_def (lambda c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    spectralMode lambda c f t = Real.exp (-lambda * t) *
      (c + ∫ s in (0 : ℝ)..t, Real.exp (lambda * s) * f s) := (rfl)

@[simp] theorem spectralMode_zero (lambda c : ℝ) (f : ℝ → ℝ) :
    spectralMode lambda c f 0 = c := by
  simp [spectralMode]

/-- The integrating-factor construction is the scalar heat convolution. -/
theorem spectralMode_eq_exp_mul_add_integral (lambda c t : ℝ) (f : ℝ → ℝ) :
    spectralMode lambda c f t = Real.exp (-lambda * t) * c +
      ∫ s in (0 : ℝ)..t, Real.exp (-lambda * (t - s)) * f s := by
  rw [spectralMode_def]
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  have he : Real.exp (-lambda * t) * Real.exp (lambda * s) =
      Real.exp (-lambda * (t - s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  dsimp only
  rw [← mul_assoc, he]

/-- Integrable forcing produces an absolutely continuous scalar heat mode. -/
theorem absolutelyContinuousOnInterval_spectralMode
    {lambda c T : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) :
    AbsolutelyContinuousOnInterval (spectralMode lambda c f) 0 T := by
  have he : Continuous (fun s : ℝ => Real.exp (lambda * s)) := by fun_prop
  have hi := hf.continuousOn_mul he.continuousOn
  have hprimitive := hi.absolutelyContinuousOnInterval_intervalIntegral
    (c := (0 : ℝ)) (by simp)
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 T :=
    (contDiff_const.contDiffOn : ContDiffOn ℝ 1 (fun _ : ℝ => c)
      (uIcc (0 : ℝ) T)).absolutelyContinuousOnInterval
  have hdecay : AbsolutelyContinuousOnInterval
      (fun s : ℝ => Real.exp (-lambda * s)) 0 T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    fun_prop
  exact hdecay.fun_mul (hconst.fun_add hprimitive)

/-- The actual mode formula satisfies the equation almost everywhere. -/
theorem ae_hasDerivAt_spectralMode
    {lambda c T : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) :
    ∀ᵐ t, t ∈ uIcc (0 : ℝ) T →
      HasDerivAt (spectralMode lambda c f)
        (f t - lambda * spectralMode lambda c f t) t := by
  have he : Continuous (fun s : ℝ => Real.exp (lambda * s)) := by fun_prop
  have hi := hf.continuousOn_mul he.continuousOn
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht hmem
  have hprimitive := (hasDerivAt_const t c).add (ht hmem 0 (by simp))
  have hdecay : HasDerivAt (fun s : ℝ => Real.exp (-lambda * s))
      (-lambda * Real.exp (-lambda * t)) t := by
    have h := ((hasDerivAt_id t).const_mul (-lambda)).exp
    apply h.congr_deriv
    simp only [id_eq, mul_one]
    ring
  have hp := hdecay.mul hprimitive
  -- Read the product with its integrating factor as the scalar heat solution.
  change HasDerivAt (spectralMode lambda c f) _ t at hp
  apply hp.congr_deriv
  have hcancel : Real.exp (-lambda * t) * Real.exp (lambda * t) = 1 := by
    rw [← Real.exp_add, show -lambda * t + lambda * t = 0 by ring, Real.exp_zero]
  dsimp only [spectralMode]
  calc
    -lambda * Real.exp (-lambda * t) *
          (c + ∫ s in (0 : ℝ)..t, Real.exp (lambda * s) * f s) +
        Real.exp (-lambda * t) * (0 + Real.exp (lambda * t) * f t) =
      -lambda * (Real.exp (-lambda * t) *
          (c + ∫ s in (0 : ℝ)..t, Real.exp (lambda * s) * f s)) +
        (Real.exp (-lambda * t) * Real.exp (lambda * t)) * f t := by ring
    _ = f t - lambda * (Real.exp (-lambda * t) *
          (c + ∫ s in (0 : ℝ)..t, Real.exp (lambda * s) * f s)) := by
      rw [hcancel]
      ring

/-- Square integrability of the equation's time-derivative expression. -/
theorem intervalIntegrable_sub_mul_spectralMode_sq
    {lambda c T : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T)
    (hf2 : IntervalIntegrable (fun t => f t ^ 2) volume 0 T) :
    IntervalIntegrable
      (fun t => (f t - lambda * spectralMode lambda c f t) ^ 2) volume 0 T := by
  have hu := (absolutelyContinuousOnInterval_spectralMode
    (lambda := lambda) (c := c) hf).continuousOn
  have hcross : IntervalIntegrable
      (fun t => 2 * lambda * spectralMode lambda c f t * f t) volume 0 T :=
    hf.continuousOn_mul (continuousOn_const.mul hu)
  have hA : IntervalIntegrable
      (fun t => (lambda * spectralMode lambda c f t) ^ 2) volume 0 T :=
    ((continuousOn_const.mul hu).pow 2).intervalIntegrable
  apply ((hf2.sub hcross).add hA).congr
  intro t _
  ring

/-- The solution equals its initial value plus the integral of its derivative. -/
theorem spectralMode_eq_add_integral_sub_mul
    {lambda c t : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 t) :
    spectralMode lambda c f t = c +
      ∫ s in (0 : ℝ)..t, f s - lambda * spectralMode lambda c f s := by
  have hu := absolutelyContinuousOnInterval_spectralMode
    (lambda := lambda) (c := c) hf
  have hprimitive :
      (∫ s in (0 : ℝ)..t, f s - lambda * spectralMode lambda c f s) =
        spectralMode lambda c f t - c := by
    calc
      _ = ∫ s in (0 : ℝ)..t, deriv (spectralMode lambda c f) s := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [ae_hasDerivAt_spectralMode (lambda := lambda) (c := c) hf]
          with s hs hmem
        exact (hs (uIoc_subset_uIcc hmem)).deriv.symm
      _ = spectralMode lambda c f t - spectralMode lambda c f 0 :=
        hu.integral_deriv_eq_sub
      _ = _ := by rw [spectralMode_zero]
  linarith

/-- Exact scalar maximal regularity for integrable square forcing. -/
theorem spectralMode_energy_identity_of_intervalIntegrable
    {lambda c T : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T)
    (hf2 : IntervalIntegrable (fun t => f t ^ 2) volume 0 T) :
    (∫ t in (0 : ℝ)..T, (f t - lambda * spectralMode lambda c f t) ^ 2) +
        (∫ t in (0 : ℝ)..T, (lambda * spectralMode lambda c f t) ^ 2) +
        lambda * spectralMode lambda c f T ^ 2 =
      (∫ t in (0 : ℝ)..T, f t ^ 2) + lambda * c ^ 2 := by
  set u := spectralMode lambda c f
  have huAC : AbsolutelyContinuousOnInterval u 0 T :=
    absolutelyContinuousOnInterval_spectralMode hf
  have hu := huAC.continuousOn
  have hdu : IntervalIntegrable (fun t => f t - lambda * u t) volume 0 T :=
    hf.sub ((continuousOn_const.mul hu).intervalIntegrable)
  have hD : IntervalIntegrable (fun t => (f t - lambda * u t) ^ 2) volume 0 T :=
    intervalIntegrable_sub_mul_spectralMode_sq hf hf2
  have hA : IntervalIntegrable (fun t => (lambda * u t) ^ 2) volume 0 T :=
    ((continuousOn_const.mul hu).pow 2).intervalIntegrable
  have hR : IntervalIntegrable
      (fun t => 2 * lambda * u t * (f t - lambda * u t)) volume 0 T :=
    hdu.continuousOn_mul (continuousOn_const.mul hu)
  have hprimitive (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) T) :
      u t = c + ∫ s in (0 : ℝ)..t, f s - lambda * u s :=
    spectralMode_eq_add_integral_sub_mul (hf.mono_set (uIcc_subset_uIcc_left ht))
  have hq := TauCeti.intervalIntegral.sq_add_integral_sub_sq (A := ℝ) c
    (a := 0) (by simp : IntervalIntegrable (fun t => f t - lambda * u t) volume 0 0) hdu
  have hq' : u T ^ 2 - c ^ 2 = 2 * ∫ t in (0 : ℝ)..T, (f t - lambda * u t) * u t := by
    rw [intervalIntegral.integral_same, add_zero, ← hprimitive T right_mem_uIcc] at hq
    rw [hq]
    congr 1
    exact intervalIntegral.integral_congr fun t ht => by rw [hprimitive t ht]
  have hftc : (∫ t in (0 : ℝ)..T, 2 * lambda * u t * (f t - lambda * u t)) =
      lambda * u T ^ 2 - lambda * c ^ 2 := by
    rw [← mul_sub, hq', ← mul_assoc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have hsplit : (∫ t in (0 : ℝ)..T, f t ^ 2) =
      (∫ t in (0 : ℝ)..T, (f t - lambda * u t) ^ 2) +
      (∫ t in (0 : ℝ)..T, (lambda * u t) ^ 2) +
      (∫ t in (0 : ℝ)..T, 2 * lambda * u t * (f t - lambda * u t)) := by
    rw [← intervalIntegral.integral_add hD hA,
      ← intervalIntegral.integral_add (hD.add hA) hR]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [hftc] at hsplit
  linarith

/-- The same exact energy identity holds for arbitrary time-L2 forcing. -/
theorem spectralMode_energy_identity_of_memLp
    {lambda c T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) :
    (∫ t in (0 : ℝ)..T, (f t - lambda * spectralMode lambda c f t) ^ 2) +
        (∫ t in (0 : ℝ)..T, (lambda * spectralMode lambda c f t) ^ 2) +
        lambda * spectralMode lambda c f T ^ 2 =
      (∫ t in (0 : ℝ)..T, f t ^ 2) + lambda * c ^ 2 := by
  exact spectralMode_energy_identity_of_intervalIntegrable
    (hf.intervalIntegrable_of_Ioc (by norm_num) hT)
    (hf.intervalIntegrable_sq_of_Ioc hT)

/-- The integrated derivative and multiplier energies are bounded by the forcing energy plus
the weighted initial value. -/
theorem spectralMode_energy_le_of_memLp
    {lambda c T : ℝ} {f : ℝ → ℝ} (hlambda : 0 ≤ lambda) (hT : 0 ≤ T)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) :
    (∫ t in (0 : ℝ)..T, (f t - lambda * spectralMode lambda c f t) ^ 2) +
        (∫ t in (0 : ℝ)..T, (lambda * spectralMode lambda c f t) ^ 2) ≤
      (∫ t in (0 : ℝ)..T, f t ^ 2) + lambda * c ^ 2 :=
  (le_add_of_nonneg_right (mul_nonneg hlambda (sq_nonneg _))).trans_eq
    (spectralMode_energy_identity_of_memLp hT hf)

/-- The extended-integral derivative and multiplier energy bound, including initial energy. -/
theorem spectralMode_lintegral_energy_le_of_memLp
    {lambda c T : ℝ} {f : ℝ → ℝ} (hlambda : 0 ≤ lambda)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) :
    (∫⁻ t, ENNReal.ofReal ((f t - lambda * spectralMode lambda c f t) ^ 2)
      ∂(volume.restrict (Ioc 0 T))) +
    (∫⁻ t, ENNReal.ofReal ((lambda * spectralMode lambda c f t) ^ 2)
      ∂(volume.restrict (Ioc 0 T))) ≤
    (∫⁻ t, ENNReal.ofReal (f t ^ 2) ∂(volume.restrict (Ioc 0 T))) +
      ENNReal.ofReal (lambda * c ^ 2) := by
  by_cases hT : 0 ≤ T
  swap
  · simp [Ioc_eq_empty_of_le (le_of_not_ge hT)]
  have hfi := hf.intervalIntegrable_of_Ioc (by norm_num) hT
  have hfi2 := hf.intervalIntegrable_sq_of_Ioc hT
  have hD := (intervalIntegrable_sub_mul_spectralMode_sq
    (lambda := lambda) (c := c) hfi hfi2).1
  have hu := (absolutelyContinuousOnInterval_spectralMode
    (lambda := lambda) (c := c) hfi).continuousOn
  have hA : Integrable (fun t => (lambda * spectralMode lambda c f t) ^ 2)
      (volume.restrict (Ioc 0 T)) :=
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
    {lambda c t : ℝ} {f : ℝ → ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t)
    (hf2 : IntervalIntegrable (fun s => f s ^ 2) volume 0 t) :
    lambda * spectralMode lambda c f t ^ 2 ≤
      (∫ s in (0 : ℝ)..t, f s ^ 2) + lambda * c ^ 2 := by
  have he := spectralMode_energy_identity_of_intervalIntegrable
    (lambda := lambda) (c := c) hf hf2
  have hD : 0 ≤ ∫ s in (0 : ℝ)..t,
      (f s - lambda * spectralMode lambda c f s) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall ht (fun _ => sq_nonneg _)
  have hA : 0 ≤ ∫ s in (0 : ℝ)..t,
      (lambda * spectralMode lambda c f s) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall ht (fun _ => sq_nonneg _)
  linarith

/-- Arbitrary time-L2 forcing has the same pointwise trace estimate. -/
theorem spectralMode_trace_energy_le_of_memLp
    {lambda c t : ℝ} {f : ℝ → ℝ} (ht : 0 ≤ t)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) t))) :
    lambda * spectralMode lambda c f t ^ 2 ≤
      (∫ s in (0 : ℝ)..t, f s ^ 2) + lambda * c ^ 2 := by
  exact spectralMode_trace_energy_le_of_intervalIntegrable ht
    (hf.intervalIntegrable_of_Ioc (by norm_num) ht) (hf.intervalIntegrable_sq_of_Ioc ht)

end TauCeti.ScalarLinear
