/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Volumes normalised by a Gaussian integral

A basis-free way to record the normalisation of a volume measure: a `MeasureSpace V` satisfies
`TauCeti.HasGaussianIntegral a q` when for every `t > 0`,
`∫ x : V, Real.exp (-t * q x) = (π / t) ^ a`.

This normalisation holds for `ℝ` (`q x = x ^ 2`, `a = 1 / 2`) and `ℂ` (`q z = ‖z‖ ^ 2`, `a = 1`),
automatically implies σ-finiteness of `volume` (`TauCeti.HasGaussianIntegral.sigmaFinite`), and
passes to binary products (`a + b`, `q x.1 + q' x.2`) and finite powers
(`a * Fintype.card ι`, `∑ i, q (x i)`). Combined with the Gamma integral as a lower Lebesgue
integral, it yields the explicit formula `TauCeti.lintegral_inv_add_rpow` for
`∫⁻ x, ENNReal.ofReal ((c + q x)⁻¹ ^ s)` when `0 < c`, `0 < s`, and `a < s`.

## Main definitions and results

* `MeasureTheory.lintegral_ofReal_eq_of_integral_eq`: a nonnegative a.e. function whose Bochner
  integral is `v ≠ 0` has lower Lebesgue integral `ENNReal.ofReal v` (integrability follows from
  `v ≠ 0`).
* `MeasureTheory.lintegral_const_mul_rpow_mul_exp_neg_mul_Ioi`: the Gamma integral
  `∫⁻ t ∈ Ioi 0, ENNReal.ofReal (K * (t ^ (b - 1) * rexp (-(r * t))))` equals
  `ENNReal.ofReal (K * ((1 / r) ^ b * Gamma b))` for `b, r > 0` and any `K : ℝ`.
* `TauCeti.HasGaussianIntegral`: typeclass recording `∫ x, exp (-t * q x) = (π / t) ^ a` for
  `0 < t`, together with `HasGaussianIntegral.sigmaFinite` and instances for `ℝ`, `ℂ`, products
  `V × W`, and finite powers `ι → V`.
* `TauCeti.lintegral_inv_add_rpow`: for a `HasGaussianIntegral a q` space with `q ≥ 0` a.e. and
  `AEMeasurable q`, `∫⁻ x, ENNReal.ofReal ((c + q x)⁻¹ ^ s)` equals
  `ENNReal.ofReal (π ^ a / Gamma s * ((1 / c) ^ (s - a) * Gamma (s - a)))`.

## Provenance

Adapted from `New.lintegral_ofReal_eq_of_integral_eq`,
`New.lintegral_const_mul_rpow_mul_exp_neg_mul_Ioi`, `New.HasGaussianIntegral`,
`New.lintegral_inv_add_rpow`, and the `ℝ`, `ℂ`, product, and finite-power instances in
`grh/src/Lib/General/Measure/HaarNormalisation.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Measure/HaarNormalisation.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to universe-polymorphic
spaces `V`, `W`, and index types `ι`.
-/

public section

namespace MeasureTheory

open Real

/-- If `f` is nonnegative almost everywhere and its Bochner integral is `v ≠ 0`, then its lower
Lebesgue integral is `ENNReal.ofReal v`. Integrability follows automatically from `v ≠ 0`. -/
theorem lintegral_ofReal_eq_of_integral_eq {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {f : β → ℝ} {v : ℝ} (hv : ∫ x : β, f x ∂ν = v) (hv_ne : v ≠ 0) (hf : 0 ≤ᵐ[ν] f) :
    ∫⁻ x : β, ENNReal.ofReal (f x) ∂ν = ENNReal.ofReal v := by
  rw [← ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (hv.trans_ne hv_ne)) hf, hv]

/-- The Gamma integral as a lower Lebesgue integral: for positive `b` and `r` and any `K : ℝ`, the
lower integral of `K * t ^ (b - 1) * exp (-(r * t))` over `t > 0` is
`ENNReal.ofReal (K * ((1 / r) ^ b * Γ(b)))`. -/
theorem lintegral_const_mul_rpow_mul_exp_neg_mul_Ioi {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (K : ℝ) :
    ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (K * (t ^ (b - 1) * rexp (-(r * t)))) =
      ENNReal.ofReal (K * ((1 / r) ^ b * Gamma b)) := by
  rcases le_or_gt K 0 with hK | hK
  · have h1 : ∀ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (K * (t ^ (b - 1) * rexp (-(r * t)))) = 0 :=
      fun t (ht : 0 < t) ↦
        ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hK (by positivity))
    rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_zero,
      ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hK (by positivity))]
  · refine lintegral_ofReal_eq_of_integral_eq ?_ (by positivity)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by positivity)
    rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi hb hr]

end MeasureTheory

namespace TauCeti

open MeasureTheory Real GaussianFourier

/-- Gaussian normalisation of the volume on `V` for a real function `q` with exponent `a`: for
every `t > 0`, the integral of `exp (-t * q x)` over `V` equals `(π / t) ^ a`. -/
class HasGaussianIntegral {V : Type*} [MeasureSpace V] (a : outParam ℝ) (q : outParam (V → ℝ)) :
    Prop where
  /-- For `t > 0`, the integral of `exp (-t * q x)` over `V` is `(π / t) ^ a`. -/
  integral_exp_eq {t : ℝ} : 0 < t → ∫ x : V, exp (-t * q x) = (π / t) ^ a

/-- Any measure space satisfying `HasGaussianIntegral a q` has σ-finite volume, since
`x ↦ exp (-1 * q x)` is everywhere positive and integrable. -/
theorem HasGaussianIntegral.sigmaFinite {V : Type*} [MeasureSpace V] {a : ℝ} {q : V → ℝ}
    [h : HasGaussianIntegral a q] : SigmaFinite (volume : Measure V) := by
  have hint : Integrable (fun x : V ↦ exp (-1 * q x)) :=
    .of_integral_ne_zero (by rw [h.integral_exp_eq one_pos]; positivity)
  obtain ⟨t, ht, hzero, hσ⟩ := hint.aefinStronglyMeasurable.exists_set_sigmaFinite
  have hmem : ∀ᵐ x : V, x ∈ t := by
    rw [Filter.EventuallyEq, ae_restrict_iff' ht.compl] at hzero
    filter_upwards [hzero] with x hx
    by_contra hxt
    exact (exp_pos _).ne' (hx hxt)
  rwa [Measure.restrict_eq_self_of_ae_mem hmem] at hσ

/-- Let the volume on `V` satisfy `∫ exp (-t * q) = (π / t) ^ a` for all `t > 0`, and let `q` be
a.e. nonnegative and a.e. measurable. For `c > 0`, `s > 0`, and `a < s`, the lower integral of
`(c + q)⁻¹ ^ s` is `π ^ a / Γ(s) * ((1 / c) ^ (s - a) * Γ(s - a))`. -/
theorem lintegral_inv_add_rpow {V : Type*} [MeasureSpace V] {q : V → ℝ} {a : ℝ}
    [h : HasGaussianIntegral a q] {s c : ℝ} (hc : 0 < c) (ha : a < s)
    (hq_nonneg : 0 ≤ᵐ[volume] q) (hs : 0 < s) (hq : AEMeasurable q := by fun_prop) :
    ∫⁻ x : V, ENNReal.ofReal ((c + q x)⁻¹ ^ s) =
      ENNReal.ofReal (π ^ a / Gamma s * ((1 / c) ^ (s - a) * Gamma (s - a))) := by
  have : SigmaFinite (volume : Measure V) := h.sigmaFinite
  -- Replace `q` by a nonnegative measurable representative `q'` equal to `q` a.e.
  let q' : V → ℝ := fun x ↦ max (hq.mk q x) 0
  have hq'_meas : Measurable q' := hq.measurable_mk.max measurable_const
  have hqq' : q =ᵐ[volume] q' := by
    filter_upwards [hq.ae_eq_mk, hq_nonneg] with x hmk h0
    have h0' : (0 : ℝ) ≤ q x := h0
    dsimp only [q']
    rw [← hmk, max_eq_left h0']
  have h_gauss' (t : ℝ) (ht : 0 < t) : ∫ x : V, exp (-t * q' x) = (π / t) ^ a := by
    rw [← integral_congr_ae (hqq'.mono fun x hx ↦ congrArg (fun r ↦ exp (-t * r)) hx),
      h.integral_exp_eq ht]
  -- Express `(c + q' x)⁻¹ ^ s` as a Gamma integral, swap by Tonelli, and evaluate each slice.
  let F (x : V) (t : ℝ) : ℝ := (Gamma s)⁻¹ * (t ^ (s - 1) * rexp (-((c + q' x) * t)))
  have h_point (x : V) :
      ENNReal.ofReal ((c + q' x)⁻¹ ^ s) = ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (F x t) := by
    have h_pos : 0 < c + q' x := add_pos_of_pos_of_nonneg hc (le_max_right _ _)
    have h_cancel : (c + q' x)⁻¹ ^ s = (Gamma s)⁻¹ * ((1 / (c + q' x)) ^ s * Gamma s) := by
      field_simp
    rw [h_cancel, lintegral_const_mul_rpow_mul_exp_neg_mul_Ioi hs h_pos]
  have h_slice (t : ℝ) (ht : 0 < t) : ∫⁻ x : V, ENNReal.ofReal (F x t) =
      ENNReal.ofReal (π ^ a / Gamma s * (t ^ (s - a - 1) * rexp (-(c * t)))) := by
    refine lintegral_ofReal_eq_of_integral_eq ?_ (by positivity)
      (.of_forall fun x ↦ by dsimp only [F]; positivity)
    have h_split (x : V) :
        F x t = (Gamma s)⁻¹ * t ^ (s - 1) * rexp (-(c * t)) * rexp (-t * q' x) := by
      simp only [F, mul_assoc, ← exp_add]
      ring_nf
    calc ∫ x : V, F x t
        = (Gamma s)⁻¹ * t ^ (s - 1) * rexp (-(c * t)) * (π / t) ^ a := by
          simp only [h_split, integral_const_mul, h_gauss' t ht]
      _ = π ^ a / Gamma s * (t ^ (s - a - 1) * rexp (-(c * t))) := by
          rw [div_rpow pi_pos.le ht.le, sub_right_comm, rpow_sub ht (s - 1) a]
          ring
  rw [lintegral_congr_ae (hqq'.mono fun x hx ↦ by rw [hx]), lintegral_congr h_point,
    lintegral_lintegral_swap (by fun_prop), setLIntegral_congr_fun measurableSet_Ioi h_slice,
    lintegral_const_mul_rpow_mul_exp_neg_mul_Ioi (sub_pos.2 ha) hc]

/-- The Gaussian integral on `ℝ`: the integral of `exp (-t * x ^ 2)` is `(π / t) ^ (1 / 2)`. -/
instance HasGaussianIntegral.real : HasGaussianIntegral (1 / 2) fun x : ℝ ↦ x ^ 2 where
  integral_exp_eq {t} _ := by rw [integral_gaussian t, sqrt_eq_rpow]

/-- The Gaussian integral on `ℂ`: the integral of `exp (-t * ‖z‖ ^ 2)` is `π / t`. -/
instance HasGaussianIntegral.complex : HasGaussianIntegral 1 fun z : ℂ ↦ ‖z‖ ^ 2 where
  integral_exp_eq ht := by
    simpa [Complex.finrank_real_complex] using integral_rexp_neg_mul_sq_norm (V := ℂ) ht

/-- If the volumes on `V` and `W` satisfy `∫ exp (-t * q) = (π / t) ^ a` and
`∫ exp (-t * q') = (π / t) ^ b` for all `t > 0`, then the product volume on `V × W` satisfies the
same with exponent `a + b` for `x ↦ q x.1 + q' x.2`. -/
instance HasGaussianIntegral.prod {V W : Type*} [MeasureSpace V] [MeasureSpace W]
    {q : V → ℝ} {q' : W → ℝ} {a b : ℝ} [h : HasGaussianIntegral a q]
    [h' : HasGaussianIntegral b q'] :
    HasGaussianIntegral (a + b) fun x : V × W ↦ q x.1 + q' x.2 where
  integral_exp_eq {t} ht := by
    have : SigmaFinite (volume : Measure V) := h.sigmaFinite
    have : SigmaFinite (volume : Measure W) := h'.sigmaFinite
    calc ∫ x : V × W, exp (-t * (q x.1 + q' x.2))
        = (∫ v : V, exp (-t * q v)) * ∫ w : W, exp (-t * q' w) := by
          simp only [mul_add, exp_add, Measure.volume_eq_prod, ← integral_prod_mul]
      _ = (π / t) ^ (a + b) := by
          rw [h.integral_exp_eq ht, h'.integral_exp_eq ht, rpow_add (by positivity)]

/-- If the volume on `V` satisfies `∫ exp (-t * q) = (π / t) ^ a` for all `t > 0`, then the
product volume on `ι → V` satisfies the same with exponent `a * Fintype.card ι` for
`x ↦ ∑ i, q (x i)`. -/
instance HasGaussianIntegral.pi {V ι : Type*} [MeasureSpace V] [Fintype ι] {q : V → ℝ} {a : ℝ}
    [h : HasGaussianIntegral a q] :
    HasGaussianIntegral (a * Fintype.card ι) fun x : ι → V ↦ ∑ i, q (x i) where
  integral_exp_eq {t} ht := by
    have : SigmaFinite (volume : Measure V) := h.sigmaFinite
    calc ∫ x : ι → V, exp (-t * ∑ i, q (x i))
        = ∫ x : ι → V, ∏ i, exp (-t * q (x i)) := by simp only [Finset.mul_sum, exp_sum]
      _ = ((π / t) ^ a) ^ Fintype.card ι := by
          rw [integral_fintype_prod_volume_eq_pow fun v : V ↦ exp (-t * q v), h.integral_exp_eq ht]
      _ = (π / t) ^ (a * Fintype.card ι) := by rw [rpow_mul (by positivity), rpow_natCast]

end TauCeti
