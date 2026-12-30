/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Dawson.Basic

/-!
# The complex error functions

This file defines the complex error functions as entire functions, with the integral from `0` to
`z` taken along the straight segment (DLMF §7.2):

* `TauCeti.Complex.erf z = (2/√π) ∫₀¹ z e^{−(sz)²} ds` (DLMF 7.2.1) and
  `TauCeti.Complex.erfc z = 1 − erf z` (DLMF 7.2.2);
* the Faddeeva function `TauCeti.faddeeva z = e^{−z²} erfc(−iz)` (DLMF 7.2.3).

The Fresnel integrals are in `TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Basic`.

## Main results

* `TauCeti.Complex.hasDerivAt_erf`, `TauCeti.Complex.deriv_erf`: `erf′ = (2/√π) e^{−z²}`, with
  value `0` at `0`; `erf`, `erfc` and `w` are entire.
* `TauCeti.Complex.erf_ofReal`: the complex `erf` restricts to `TauCeti.Real.erf`.
* `TauCeti.Complex.deriv_erf_ne_zero`: `erf′` never vanishes.
* `TauCeti.Complex.erf_I_mul`: `erf(iz) = (2i/√π) e^{z²} F(z)` for complex `z`, with Dawson's
  integral `F = TauCeti.dawson`.
* `TauCeti.dawson_eq_erf_I_mul`, `TauCeti.dawson_eq_faddeeva`: Dawson's integral through
  the error and Faddeeva functions (DLMF 7.5.1).
* `TauCeti.Complex.erf_I_mul_ofReal`: `erf (iy) = (2i/√π) y ∫₀¹ e^{(sy)²} ds` for real `y`.
* `TauCeti.Complex.norm_erf_le`: the growth bound `|erf z| ≤ (2/√π) |z| e^{|z|²}`.
* `TauCeti.Complex.erf_conj`, `TauCeti.faddeeva_neg_conj`: the conjugation symmetries.
* `TauCeti.Complex.erf_sqrt_pi_mul`: `2 ∫₀ʷ e^{−πt²} dt = erf(√π w)` along the segment.
* `TauCeti.Complex.integral_mul_erf_ofReal_mul`, `TauCeti.Real.integral_erf`: DLMF 7.7.9,
  `∫₀ᶻ erf t dt = z erf z + (e^{−z²} − 1)/√π`, along complex segments and on the real line.
* `TauCeti.faddeeva_neg`: the reflection formula DLMF 7.4.3.
* `Complex.hasDerivAt_faddeeva`: `w′(z) = −2 z w(z) + 2i/√π` (DLMF 7.10.2).
* `Real.faddeeva_ofReal_re`: `Re w(x) = e^{−x²}` for real `x`.
* `TauCeti.faddeeva_I_mul`, `TauCeti.faddeeva_I_mul_ofReal`: `w(iz) = e^{z²} erfc z` and
  its restriction to real `z`.
* Special values and symmetry identities: `erf` is odd, `w(0) = 1`, and `w(iy) = e^{y²} erfc y`
  for real `y`.

## Implementation notes

A segment integral `z ∫₀¹ f(sz) ds` of an entire function `f` is a primitive of `f`
(`Differentiable.hasDerivAt_integral_mul_comp_mul`). This gives the derivatives without
differentiating under the integral sign. Oddness and the conjugation symmetry come from
`TauCeti.intervalIntegral.integral_mul_comp_mul_neg` and
`TauCeti.intervalIntegral.integral_mul_comp_mul_conj`.

The definitions and proofs are adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), files `DLMF/ErrorFunctions/Basic/Functions.lean` and
`DLMF/Confluent/Basic/ErrorFunctions.lean`, and the erf–Dawson and Faddeeva relations from
`DLMF/ErrorFunctions/Relations.lean`.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §7.2, <https://dlmf.nist.gov/7.2>,
  §7.4, <https://dlmf.nist.gov/7.4>, §7.5, <https://dlmf.nist.gov/7.5>, §7.7,
  <https://dlmf.nist.gov/7.7>, and §7.10, <https://dlmf.nist.gov/7.10>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §11.1, p. 276.
-/

public section

noncomputable section

open Complex Set MeasureTheory

open scoped Real ComplexConjugate

namespace TauCeti

namespace Complex

/-- The error function `erf z = (2/√π) ∫₀¹ z e^{−(sz)²} ds`, the integral `(2/√π) ∫₀^z e^{−t²} dt`
along the straight segment from `0` to `z` (DLMF 7.2.1). -/
def erf (z : ℂ) : ℂ :=
  2 / (Real.sqrt π : ℂ) * ∫ s in (0 : ℝ)..1, z * cexp (-((s : ℂ) * z) ^ 2)

/-- The complementary error function `erfc z = 1 − erf z` (DLMF 7.2.2). -/
def erfc (z : ℂ) : ℂ :=
  1 - erf z

theorem erf_def (z : ℂ) :
    erf z = 2 / (Real.sqrt π : ℂ) * ∫ s in (0 : ℝ)..1, z * cexp (-((s : ℂ) * z) ^ 2) := (rfl)

theorem erfc_def (z : ℂ) : erfc z = 1 - erf z := (rfl)

/-- `erf′(z) = (2/√π) e^{−z²}`. -/
theorem hasDerivAt_erf (z : ℂ) :
    HasDerivAt erf (2 / (Real.sqrt π : ℂ) * cexp (-z ^ 2)) z :=
  (Differentiable.hasDerivAt_integral_mul_comp_mul (f := fun u : ℂ => cexp (-u ^ 2))
    (by fun_prop) z).const_mul _

/-- `erf` is entire. -/
@[fun_prop]
theorem differentiable_erf : Differentiable ℂ erf := fun z => (hasDerivAt_erf z).differentiableAt

/-- `erf′ = (2/√π) e^{−z²}`, as a function. -/
@[simp]
theorem deriv_erf : deriv erf = fun z => 2 / (Real.sqrt π : ℂ) * cexp (-z ^ 2) :=
  funext fun z => (hasDerivAt_erf z).deriv

/-- The derivative `erf′ z = (2/√π) e^{−z²}` never vanishes. -/
theorem deriv_erf_ne_zero (z : ℂ) : deriv erf z ≠ 0 := by
  rw [deriv_erf]
  exact mul_ne_zero
    (div_ne_zero two_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'))
    (Complex.exp_ne_zero _)

/-- `erfc′(z) = −(2/√π) e^{−z²}`. -/
theorem hasDerivAt_erfc (z : ℂ) :
    HasDerivAt erfc (-(2 / (Real.sqrt π : ℂ) * cexp (-z ^ 2))) z := by
  exact (hasDerivAt_erf z).const_sub 1

/-- `erfc` is entire. -/
@[fun_prop]
theorem differentiable_erfc : Differentiable ℂ erfc :=
  fun z => (hasDerivAt_erfc z).differentiableAt

/-- `erfc′ = −(2/√π) e^{−z²}`, as a function. -/
@[simp]
theorem deriv_erfc : deriv erfc = fun z => -(2 / (Real.sqrt π : ℂ) * cexp (-z ^ 2)) :=
  funext fun z => (hasDerivAt_erfc z).deriv

@[simp]
theorem erf_zero : erf 0 = 0 := by simp [erf_def]

@[simp]
theorem erfc_zero : erfc 0 = 1 := by simp [erfc_def]

/-- `erf` is odd. -/
@[simp]
theorem erf_neg (z : ℂ) : erf (-z) = -erf z := by
  rw [erf_def, erf_def,
    TauCeti.intervalIntegral.integral_mul_comp_mul_neg (f := fun u : ℂ => cexp (-u ^ 2)) (by simp)]
  ring

/-- `erfc(−z) = 2 − erfc z`. -/
@[simp]
theorem erfc_neg (z : ℂ) : erfc (-z) = 2 - erfc z := by
  rw [erfc_def, erfc_def, erf_neg]
  ring

/-- The complex error function restricts to Tau Ceti's real one. -/
theorem erf_ofReal (x : ℝ) : erf x = (TauCeti.Real.erf x : ℂ) := by
  have hpt (s : ℝ) :
      (x : ℂ) * cexp (-((s : ℂ) * x) ^ 2) = ((x * Real.exp (-(s * x) ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  simp_rw [erf_def, hpt]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, Real.erf_def]
  have h := intervalIntegral.smul_integral_comp_mul_right (fun t => Real.exp (-t ^ 2)) x
    (a := 0) (b := 1)
  simp only [smul_eq_mul, zero_mul, one_mul] at h
  rw [← h]
  push_cast
  ring

/-- The complementary error function restricts to Tau Ceti's real one. -/
theorem erfc_ofReal (x : ℝ) : erfc x = (TauCeti.Real.erfc x : ℂ) := by
  rw [erfc_def, erf_ofReal, Real.erfc_def, ofReal_sub, ofReal_one]

/-- **The error function at `iz` in terms of Dawson's integral** (DLMF 7.5.1):
`erf(iz) = (2i/√π) e^{z²} F(z)` for every complex `z`, with `F = TauCeti.dawson`. -/
theorem erf_I_mul (z : ℂ) :
    erf (I * z) = 2 * I / (Real.sqrt π : ℂ) * cexp (z ^ 2) * dawson z := by
  have hint (s : ℝ) : I * z * cexp (-((s : ℂ) * (I * z)) ^ 2) =
      I * (z * cexp (((s : ℂ) * z) ^ 2)) := by
    simp only [mul_pow, I_sq, neg_one_mul, mul_neg, neg_neg, mul_assoc]
  have hexp : cexp (z ^ 2) * cexp (-z ^ 2) = 1 := by simp [Complex.exp_neg]
  rw [erf_def, intervalIntegral.integral_congr fun s _ => hint s,
    intervalIntegral.integral_const_mul, dawson_def]
  linear_combination 2 * I / (Real.sqrt π : ℂ) *
    (∫ s in (0 : ℝ)..1, z * cexp (((s : ℂ) * z) ^ 2)) * hexp.symm

/-- On the imaginary axis, `erf (iy) = (2i/√π) y ∫₀¹ e^{(sy)²} ds`. -/
theorem erf_I_mul_ofReal (y : ℝ) :
    erf (I * y) =
      2 / (Real.sqrt π : ℂ) * I * ((y * ∫ s in (0 : ℝ)..1, Real.exp ((s * y) ^ 2) : ℝ) : ℂ) := by
  have hexp : cexp ((y : ℂ) ^ 2) * cexp (-((y : ℂ) ^ 2)) = 1 := by
    simp [Complex.exp_neg]
  rw [erf_I_mul, dawson_eq]
  have hint (s : ℝ) : cexp (((s : ℂ) * y) ^ 2) = (Real.exp ((s * y) ^ 2) : ℂ) := by
    rw [ofReal_exp, ofReal_pow, ofReal_mul]
  simp_rw [hint]
  rw [intervalIntegral.integral_ofReal]
  push_cast
  linear_combination 2 * I / (Real.sqrt π : ℂ) *
    ((y : ℂ) * ((∫ s in (0 : ℝ)..1, Real.exp ((s * y) ^ 2)) : ℝ)) * hexp

/-- `erf(conj z) = conj (erf z)`. -/
theorem erf_conj (z : ℂ) : erf (conj z) = conj (erf z) := by
  rw [erf_def, erf_def, TauCeti.intervalIntegral.integral_mul_comp_mul_conj
    (f := fun u : ℂ => cexp (-u ^ 2)) (fun u => by simp [← exp_conj]), map_mul]
  congr 1
  simp [map_div₀, conj_ofReal, map_ofNat]

/-- `erfc(conj z) = conj (erfc z)`. -/
theorem erfc_conj (z : ℂ) : erfc (conj z) = conj (erfc z) := by
  simp [erfc_def, erf_conj]

/-- `2 ∫₀¹ w e^{−π(sw)²} ds`, the integral `2 ∫₀ʷ e^{−πt²} dt` along the segment, is
`erf(√π w)`. -/
theorem erf_sqrt_pi_mul (w : ℂ) :
    2 * ∫ s in (0 : ℝ)..1, w * cexp (-π * ((s : ℂ) * w) ^ 2) = erf (Real.sqrt π * w) := by
  have hpi : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hsq : (Real.sqrt π : ℂ) ^ 2 = π := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hpt (s : ℝ) : (Real.sqrt π : ℂ) * w * cexp (-((s : ℂ) * ((Real.sqrt π : ℂ) * w)) ^ 2) =
      (Real.sqrt π : ℂ) * (w * cexp (-π * ((s : ℂ) * w) ^ 2)) := by
    -- Pull the factor `√π` out of the square, so that `hsq` turns `√π ^ 2` into `π`.
    have hfac : ((s : ℂ) * ((Real.sqrt π : ℂ) * w)) ^ 2 =
        (Real.sqrt π : ℂ) ^ 2 * ((s : ℂ) * w) ^ 2 := by ring
    rw [hfac, hsq]
    ring_nf
  rw [erf_def, funext hpt, intervalIntegral.integral_const_mul (Real.sqrt π : ℂ)
    (fun s : ℝ => w * cexp (-π * ((s : ℂ) * w) ^ 2)), ← mul_assoc, div_mul_cancel₀ _ hpi]

/-- The growth bound `|erf z| ≤ (2/√π) |z| e^{|z|²}`. -/
theorem norm_erf_le (z : ℂ) :
    ‖erf z‖ ≤ 2 / Real.sqrt π * (‖z‖ * Real.exp (‖z‖ ^ 2)) := by
  have hb : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖z * cexp (-((s : ℂ) * z) ^ 2)‖ ≤ ‖z‖ * Real.exp (‖z‖ ^ 2) := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_exp_le_exp_norm _).trans
      (Real.exp_le_exp.mpr ?_)) (norm_nonneg z)
    rw [norm_neg, norm_pow, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hs.1, mul_pow]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hs.1.le hs.2)
  rw [erf_def, norm_mul]
  refine mul_le_mul (le_of_eq ?_) ((intervalIntegral.norm_integral_le_of_norm_le_const hb).trans
    (by simp)) (norm_nonneg _) (by positivity)
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
  norm_num

end Complex

/-- The Faddeeva function `w(z) = e^{−z²} erfc(−iz)` (DLMF 7.2.3). -/
def faddeeva (z : ℂ) : ℂ :=
  cexp (-z ^ 2) * Complex.erfc (-I * z)

/-- `w(z) = e^{−z²} erfc(−iz)`. -/
theorem faddeeva_def (z : ℂ) : faddeeva z = cexp (-z ^ 2) * Complex.erfc (-I * z) := (rfl)

/-- The Faddeeva function is entire. -/
@[fun_prop]
theorem differentiable_faddeeva : Differentiable ℂ faddeeva := by
  rw [funext faddeeva_def]
  fun_prop

/-- `w′(z) = −2 z w(z) + 2i/√π` (DLMF 7.10.2). -/
theorem _root_.Complex.hasDerivAt_faddeeva (z : ℂ) :
    HasDerivAt faddeeva (-2 * z * faddeeva z + 2 * I / (√π : ℂ)) z := by
  have hexp : HasDerivAt (fun u : ℂ ↦ cexp (-u ^ 2)) (cexp (-z ^ 2) * (-(2 * z))) z := by
    simpa using (hasDerivAt_pow 2 z).fun_neg.cexp
  have herfc := (Complex.hasDerivAt_erfc (-I * z)).comp z ((hasDerivAt_id z).const_mul (-I))
  have hcancel : cexp (-z ^ 2) * cexp (-(-I * z) ^ 2) = 1 := by
    rw [← Complex.exp_add, mul_pow, neg_sq, I_sq, neg_one_mul, neg_neg, neg_add_cancel, exp_zero]
  rw [funext faddeeva_def]
  refine (hexp.mul herfc).congr_deriv ?_
  simp only [Function.comp_apply]
  linear_combination (2 * I / (√π : ℂ)) * hcancel

/-- `w(0) = 1`. -/
@[simp]
theorem faddeeva_zero : faddeeva 0 = 1 := by simp [faddeeva_def]

/-- `w(−z) = 2e^{−z²} − w(z)` (DLMF 7.4.3). -/
@[simp]
theorem faddeeva_neg (z : ℂ) : faddeeva (-z) = 2 * cexp (-z ^ 2) - faddeeva z := by
  rw [faddeeva_def, faddeeva_def, neg_sq, mul_neg, Complex.erfc_neg]
  ring

/-- `w(iz) = e^{z²} erfc z`. -/
theorem faddeeva_I_mul (z : ℂ) : faddeeva (I * z) = cexp (z ^ 2) * Complex.erfc z := by
  have h1 : -I * (I * z) = z := by linear_combination -z * I_sq
  rw [faddeeva_def, h1, mul_pow, I_sq, neg_one_mul, neg_neg]

/-- `w(iy) = e^{y²} erfc y` for real `y`, with `TauCeti.Real.erfc`. -/
theorem faddeeva_I_mul_ofReal (y : ℝ) :
    faddeeva (I * y) = (Real.exp (y ^ 2) : ℂ) * (TauCeti.Real.erfc y : ℂ) := by
  rw [faddeeva_I_mul, Complex.erfc_ofReal, ← ofReal_pow, ← ofReal_exp]

/-- `w(−conj z) = conj (w z)`. -/
theorem faddeeva_neg_conj (z : ℂ) : faddeeva (-conj z) = conj (faddeeva z) := by
  have h : -I * -conj z = conj (-I * z) := by simp [conj_I]
  rw [faddeeva_def, faddeeva_def, h, Complex.erfc_conj, map_mul, ← exp_conj]
  simp [map_neg, map_pow]

/-- On the real line the real part of the Faddeeva function is the Gaussian: `Re w(x) = e^{−x²}`. -/
@[simp]
theorem _root_.Real.faddeeva_ofReal_re (x : ℝ) : (faddeeva x).re = Real.exp (-x ^ 2) := by
  have h := faddeeva_neg_conj x
  rw [conj_ofReal, faddeeva_neg] at h
  have hre := congrArg re h
  rw [sub_re, conj_re, ← ofReal_pow, ← ofReal_neg, ← ofReal_exp, ← ofReal_ofNat, ← ofReal_mul,
    ofReal_re] at hre
  linarith

/-- **Dawson's integral through the error function** (DLMF 7.5.1):
`F(z) = −(i√π/2) e^{−z²} erf(iz)`. -/
theorem dawson_eq_erf_I_mul (z : ℂ) :
    dawson z = -I * (Real.sqrt π : ℂ) / 2 * (cexp (-z ^ 2) * Complex.erf (I * z)) := by
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hexp : cexp (-z ^ 2) * cexp (z ^ 2) = 1 := by
    simp [Complex.exp_neg]
  rw [Complex.erf_I_mul]
  field_simp
  linear_combination dawson z * (cexp (-z ^ 2) * cexp (z ^ 2)) * I_sq - dawson z * hexp

/-- **Dawson's integral through the Faddeeva function** (DLMF 7.5.1):
`F(z) = (i√π/2)(e^{−z²} − w(z))`. -/
theorem dawson_eq_faddeeva (z : ℂ) :
    dawson z = I * (Real.sqrt π : ℂ) / 2 * (cexp (-z ^ 2) - faddeeva z) := by
  rw [faddeeva_def, Complex.erfc_def, neg_mul, Complex.erf_neg, dawson_eq_erf_I_mul]
  ring

/-! ### The integral of the error function -/

/-- **DLMF 7.7.9 along complex segments**: `∫₀ᶻ erf t dt = z erf z + (e^{−z²} − 1)/√π` for every
complex `z`, with the integral along the segment from `0` to `z`, written `∫₀¹ z erf (sz) ds`. -/
theorem Complex.integral_mul_erf_ofReal_mul (z : ℂ) :
    ∫ s in (0 : ℝ)..1, z * Complex.erf (s * z) =
      z * Complex.erf z + (cexp (-z ^ 2) - 1) / √π := by
  have hd (w : ℂ) : HasDerivAt (fun w : ℂ ↦ w * Complex.erf w + (cexp (-w ^ 2) - 1) / √π)
      (Complex.erf w) w := by
    refine (((hasDerivAt_id w).mul (Complex.hasDerivAt_erf w)).add
      (((hasDerivAt_pow 2 w).fun_neg.cexp.sub_const 1).div_const (√π : ℂ))).congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  have h := intervalIntegral.integral_unitInterval_deriv_eq_sub (z₀ := 0) (z₁ := z)
    (Complex.differentiable_erf.continuous.comp (by fun_prop)).continuousOn fun s _ ↦ hd _
  simpa [intervalIntegral.integral_const_mul] using h

/-- **DLMF 7.7.9**: `∫₀ˣ erf t dt = x erf x + (e^{−x²} − 1)/√π` for real `x`. -/
theorem Real.integral_erf (x : ℝ) :
    ∫ t in (0 : ℝ)..x, Real.erf t = x * Real.erf x + (Real.exp (-x ^ 2) - 1) / √π := by
  have h := Complex.integral_mul_erf_ofReal_mul x
  simp only [← ofReal_mul, Complex.erf_ofReal, intervalIntegral.integral_ofReal] at h
  rw [intervalIntegral.integral_const_mul,
    ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_right, zero_mul, one_mul] at h
  exact_mod_cast h

end TauCeti
