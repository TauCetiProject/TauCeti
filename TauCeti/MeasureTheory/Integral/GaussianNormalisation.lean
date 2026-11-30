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

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Volumes normalised by a Gaussian integral

A basis-free way to record the normalisation of a volume measure: a `MeasureSpace V` satisfies
`TauCeti.HasGaussianIntegral a q` when for every `t > 0`,
`∫ x : V, Real.exp (-t * q x) = (π / t) ^ a`.

This normalisation implies integrability of `x ↦ exp (-t * q x)` for every `t > 0`
(`TauCeti.HasGaussianIntegral.integrable_exp`), automatically implies σ-finiteness of `volume`
(`TauCeti.HasGaussianIntegral.sigmaFinite`, registered as an instance), and forces `0 ≤ a` whenever
`0 ≤ᵐ[volume] q` (`TauCeti.HasGaussianIntegral.exponent_nonneg`). It holds for any
finite-dimensional real inner product space with exponent `finrank ℝ V / 2`
(`TauCeti.HasGaussianIntegral.of_innerProductSpace`), specializing to `ℝ` (`q x = x ^ 2`,
`a = 1 / 2`) and `ℂ` (`q z = ‖z‖ ^ 2`, `a = 1`), and passes to binary products (`a + b`,
`q x.1 + q' x.2`) and finite powers (`a * Fintype.card ι`, `∑ i, q (x i)`). Combined with the
Gamma integral as a lower Lebesgue integral
(`MeasureTheory.lintegral_const_mul_rpow_mul_exp_neg_mul_Ioi`), it yields the explicit formula
`TauCeti.lintegral_inv_add_rpow` for `∫⁻ x, ENNReal.ofReal ((c + q x)⁻¹ ^ s)` when `0 < c`,
`a < s`, and `0 ≤ᵐ[volume] q`.

## Main definitions and results

* `TauCeti.HasGaussianIntegral`: typeclass recording `∫ x, exp (-t * q x) = (π / t) ^ a` for
  `0 < t`, together with `HasGaussianIntegral.integrable_exp`, `HasGaussianIntegral.sigmaFinite`
  (instance), `HasGaussianIntegral.exponent_nonneg`, `HasGaussianIntegral.of_innerProductSpace`,
  and instances for `ℝ`, `ℂ`, products `V × W`, and finite powers `ι → V`.
* `TauCeti.lintegral_inv_add_rpow`: for a `HasGaussianIntegral a q` space with `0 ≤ᵐ[volume] q`,
  `0 < c`, and `a < s`, `∫⁻ x, ENNReal.ofReal ((c + q x)⁻¹ ^ s)` equals
  `ENNReal.ofReal (π ^ a / Gamma s * ((1 / c) ^ (s - a) * Gamma (s - a)))`.

## Provenance

Adapted from `New.HasGaussianIntegral`, `New.lintegral_inv_add_rpow`, and the `ℝ`, `ℂ`, product,
and finite-power instances in `grh/src/Lib/General/Measure/HaarNormalisation.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Measure/HaarNormalisation.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to universe-polymorphic
spaces `V`, `W`, and index types `ι`, arbitrary finite-dimensional real inner product spaces, and
without redundant positivity or measurability hypotheses on `lintegral_inv_add_rpow`.
-/

public section

open MeasureTheory Real GaussianFourier

namespace TauCeti

/-- Gaussian normalisation of the volume on `V` for a real function `q` with exponent `a`: for
every `t > 0`, the integral of `exp (-t * q x)` over `V` equals `(π / t) ^ a`. -/
class HasGaussianIntegral {V : Type*} [MeasureSpace V] (a : outParam ℝ) (q : outParam (V → ℝ)) :
    Prop where
  /-- For `t > 0`, the integral of `exp (-t * q x)` over `V` is `(π / t) ^ a`. -/
  integral_exp_eq {t : ℝ} : 0 < t → ∫ x : V, exp (-t * q x) = (π / t) ^ a

/-- In a `HasGaussianIntegral a q` space, `x ↦ exp (-t * q x)` is integrable for every `t > 0`,
since its Bochner integral `(π / t) ^ a` is nonzero. -/
theorem HasGaussianIntegral.integrable_exp {V : Type*} [MeasureSpace V] {a : ℝ} {q : V → ℝ}
    [h : HasGaussianIntegral a q] {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : V ↦ exp (-t * q x)) :=
  .of_integral_ne_zero (by rw [h.integral_exp_eq ht]; positivity)

/-- Any measure space satisfying `HasGaussianIntegral a q` has σ-finite volume, since
`x ↦ exp (-1 * q x)` is everywhere positive and integrable. -/
instance (priority := 100) HasGaussianIntegral.sigmaFinite {V : Type*} [MeasureSpace V] {a : ℝ}
    {q : V → ℝ} [h : HasGaussianIntegral a q] : SigmaFinite (volume : Measure V) := by
  obtain ⟨t, ht, hzero, hσ⟩ :=
    (h.integrable_exp one_pos).aefinStronglyMeasurable.exists_set_sigmaFinite
  have hmem : ∀ᵐ x : V, x ∈ t := by
    rw [Filter.EventuallyEq, ae_restrict_iff' ht.compl] at hzero
    filter_upwards [hzero] with x hx
    by_contra hxt
    exact (exp_pos _).ne' (hx hxt)
  rwa [Measure.restrict_eq_self_of_ae_mem hmem] at hσ

/-- In a `HasGaussianIntegral a q` space with `0 ≤ᵐ[volume] q`, the Gaussian exponent `a` is
nonnegative, since `t ↦ ∫ exp (-t * q)` is non-increasing on `(0, ∞)`. -/
theorem HasGaussianIntegral.exponent_nonneg {V : Type*} [MeasureSpace V] {a : ℝ} {q : V → ℝ}
    [h : HasGaussianIntegral a q] (hq_nonneg : 0 ≤ᵐ[volume] q) : 0 ≤ a := by
  have hle : ∫ x : V, exp (-(2 : ℝ) * q x) ≤ ∫ x : V, exp (-(1 : ℝ) * q x) :=
    integral_mono_ae (h.integrable_exp two_pos) (h.integrable_exp one_pos)
      (hq_nonneg.mono fun x (hx : 0 ≤ q x) ↦ exp_le_exp.mpr (by linarith))
  rw [h.integral_exp_eq two_pos, h.integral_exp_eq one_pos] at hle
  by_contra ha
  push Not at ha
  have hlt : (π / 1) ^ a < (π / 2) ^ a :=
    rpow_lt_rpow_of_neg (by positivity) (by linarith [pi_pos]) ha
  exact hlt.not_ge hle

/-- Let the volume on `V` satisfy `∫ exp (-t * q) = (π / t) ^ a` for all `t > 0`, with `q` a.e.
nonnegative. For `c > 0` and `a < s`, the lower integral of `(c + q)⁻¹ ^ s` is
`π ^ a / Γ(s) * ((1 / c) ^ (s - a) * Γ(s - a))`. -/
theorem lintegral_inv_add_rpow {V : Type*} [MeasureSpace V] {q : V → ℝ} {a : ℝ}
    [h : HasGaussianIntegral a q] {s c : ℝ} (hc : 0 < c) (ha : a < s)
    (hq_nonneg : 0 ≤ᵐ[volume] q) :
    ∫⁻ x : V, ENNReal.ofReal ((c + q x)⁻¹ ^ s) =
      ENNReal.ofReal (π ^ a / Gamma s * ((1 / c) ^ (s - a) * Gamma (s - a))) := by
  have hs : 0 < s := (h.exponent_nonneg hq_nonneg).trans_lt ha
  have hq : AEMeasurable q := by
    have hm : AEMeasurable (fun x : V ↦ exp (-1 * q x)) :=
      (h.integrable_exp one_pos).aestronglyMeasurable.aemeasurable
    simpa [Function.comp_def, Real.log_exp] using
      (measurable_neg.comp Real.measurable_log).comp_aemeasurable hm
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

/-- Any finite-dimensional real inner product space with its canonical Lebesgue measure satisfies
`HasGaussianIntegral (Module.finrank ℝ V / 2) (‖·‖ ^ 2)`. Stated as a theorem rather than an
instance to avoid `outParam` clashes with `HasGaussianIntegral.real`. -/
theorem HasGaussianIntegral.of_innerProductSpace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    HasGaussianIntegral ((Module.finrank ℝ V : ℝ) / 2) fun v : V ↦ ‖v‖ ^ 2 where
  integral_exp_eq ht := integral_rexp_neg_mul_sq_norm ht

/-- The Gaussian integral on `ℝ`: the integral of `exp (-t * x ^ 2)` is `(π / t) ^ (1 / 2)`. -/
instance HasGaussianIntegral.real : HasGaussianIntegral (1 / 2) fun x : ℝ ↦ x ^ 2 where
  integral_exp_eq {t} _ := by rw [integral_gaussian t, sqrt_eq_rpow]

/-- The Gaussian integral on `ℂ`: the integral of `exp (-t * ‖z‖ ^ 2)` is `π / t`. -/
instance HasGaussianIntegral.complex : HasGaussianIntegral 1 fun z : ℂ ↦ ‖z‖ ^ 2 where
  integral_exp_eq {t} ht := by
    simpa [Complex.finrank_real_complex] using
      (HasGaussianIntegral.of_innerProductSpace (V := ℂ)).integral_exp_eq ht

/-- If the volumes on `V` and `W` satisfy `∫ exp (-t * q) = (π / t) ^ a` and
`∫ exp (-t * q') = (π / t) ^ b` for all `t > 0`, then the product volume on `V × W` satisfies the
same with exponent `a + b` for `x ↦ q x.1 + q' x.2`. -/
instance HasGaussianIntegral.prod {V W : Type*} [MeasureSpace V] [MeasureSpace W]
    {q : V → ℝ} {q' : W → ℝ} {a b : ℝ} [h : HasGaussianIntegral a q]
    [h' : HasGaussianIntegral b q'] :
    HasGaussianIntegral (a + b) fun x : V × W ↦ q x.1 + q' x.2 where
  integral_exp_eq {t} ht := by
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
    calc ∫ x : ι → V, exp (-t * ∑ i, q (x i))
        = ∫ x : ι → V, ∏ i, exp (-t * q (x i)) := by simp only [Finset.mul_sum, exp_sum]
      _ = ((π / t) ^ a) ^ Fintype.card ι := by
          rw [integral_fintype_prod_volume_eq_pow fun v : V ↦ exp (-t * q v), h.integral_exp_eq ht]
      _ = (π / t) ^ (a * Fintype.card ι) := by rw [rpow_mul (by positivity), rpow_natCast]

end TauCeti
