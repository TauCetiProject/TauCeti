/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MaassForms.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.RingTheory.RootsOfUnity.Complex.Exp

/-!
# Fourier modes at a cusp and the mode equation

Let `f : ℍ → ℂ`, let `N` be a level and `σ ∈ SL₂(ℤ)`, and let `w = cuspWidthGamma0 N σ` be the
width of the cusp `σ ∞` of `Γ₀(N)`. In the coordinate of that cusp put `g (z) = f (σ z)`. For a
real frequency `ν` and a height `y`, the **Fourier mode**

`g_ν(y) = w⁻¹ ∫₀^w g(x + iy) e(-νx/w) dx`, `e(t) = exp(2πit)`,

is `TauCeti.MaassForms.fourierModeAt N σ f ν y`. Suppose `f` transforms under the generator
`σ T^w σ⁻¹ ∈ Γ₀(N)` of the stabilizer of `σ ∞` by the multiplier `e(ν₀)`, as an automorphic function
with nebentypus `χ` does for `e(ν₀) = cuspMultiplier χ σ`. Then `x ↦ g(x + iy) e(-ν₀x/w)` has period
`w`, the frequencies that occur are `ν₀ + ℤ`, and

* the **Fourier expansion** `g(x + iy) = ∑_{n ∈ ℤ} g_{ν₀ + n}(y) e((ν₀ + n)x/w)` holds at every
  point of `ℍ` when `f` is `C²` (`TauCeti.MaassForms.hasSum_fourierModeAt`), since the twisted
  horizontal slice is then a `C²` function on the circle `ℝ / wℤ`;
* if moreover `Δ f = λ f` for the hyperbolic Laplacian `Δ = -y² (∂ₓ² + ∂ᵧ²)`, then every mode
  solves the **mode equation** `-y² g_ν'' + (2πν/w)² y² g_ν = λ g_ν` on `y > 0`
  (`TauCeti.MaassForms.deriv_deriv_fourierModeAt`). Indeed `Δ` commutes with `σ`, so `g` is again
  an eigenfunction; differentiating under the integral gives the `∂ᵧ²` term, and two integrations
  by parts over a period, whose boundary terms cancel by the periodicity of the twisted slice,
  turn the `∂ₓ²` term into `-(2πν/w)² g_ν`.

If `f` is measurable, automorphic and square-integrable on `Γ₀(N) \ ℍ`, then every mode is
square-integrable at infinity: `∫_w^∞ |g_ν(y)|² y⁻² dy < ∞`. Indeed the translates of the cusp strip
`σ {x + iy | 0 ≤ x < w, y > w}` by the effective group `PΓ₀(N)`, the image of `Γ₀(N)` in
`PSL(2, ℝ)`, are pairwise disjoint, so the integral of `|f|² dx dy / y²` over the strip is at most
the integral over a fundamental domain, and `|g_ν(y)|² ≤ w⁻¹ ∫₀^w |g(x + iy)|² dx` by the
Cauchy–Schwarz inequality.

At the cusp `∞` the frequencies of an automorphic function are the integers. The reflection
`z ↦ -conj z` exchanges the modes of frequency `n` and `-n`, and the mode of `z ↦ f (d z)` of
frequency `n` at height `y` is the mode of `f` of frequency `n / d` at height `d y` for `d ∣ n`, and
`0` otherwise.

The zeroth mode is the constant term (`TauCeti.MaassForms.fourierModeAt_eq_constantTerm`). For a
nonzero frequency the substitution `g_ν(y) = √y h(2π|ν|y/w)` turns the mode equation into the
modified Bessel equation of order `√(1/4 - λ)`; this is the route by which the `K`-Bessel
functions enter the Fourier–Whittaker expansion of a Maass form.

## Main definitions

* `TauCeti.MaassForms.fourierModeAt`: the Fourier mode `g_ν(y)` of `f` at the cusp `σ ∞`.

## Main results

* `TauCeti.MaassForms.hasSum_fourierModeAt`: the Fourier expansion at the cusp `σ ∞`.
* `TauCeti.MaassForms.contDiffOn_fourierModeAt`: the modes of a `Cⁿ` function are `Cⁿ` in `y > 0`.
* `TauCeti.MaassForms.deriv_deriv_fourierModeAt`: the mode equation
  `g_ν'' = ((2πν/w)² - λ/y²) g_ν`.
* `TauCeti.MaassForms.IsMaassForm.hasSum_fourierModeAt` and
  `TauCeti.MaassForms.IsMaassForm.deriv_deriv_fourierModeAt`: the same for a Maass form, at the
  frequencies `ν` with `e(ν) = cuspMultiplier χ σ`.
* `TauCeti.MaassForms.IsAutomorphic.fourierModeAt_one_reflection`,
  `TauCeti.MaassForms.IsAutomorphic.fourierModeAt_one_comp_scaleGL_smul`: the modes at `∞` of the
  reflection and of a dilate.
* `TauCeti.MaassForms.norm_fourierModeAt_le`: a mode is at most any bound for `|f|` on the
  horizontal line of its height.
* `MeasureTheory.AEStronglyMeasurable.fourierModeAt`: the modes of an almost everywhere strongly
  measurable function are almost everywhere strongly measurable in `y > 0`.
* `TauCeti.MaassForms.eNorm_fourierModeAt_sq_le`: the square of a mode is at most the mean of `|f|²`
  over a period.
* `TauCeti.MaassForms.IsSquareIntegrable.integrableOn_norm_sq_fourierModeAt_div_sq`: every mode of a
  measurable square-integrable automorphic function is square-integrable at infinity against
  `dy / y²`.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Graduate Studies in Mathematics
  **53**, AMS, 2002, Chapter 1 and §3.4 (the Fourier expansion of an eigenfunction of `Δ` at a
  cusp, mode by mode).
* W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*, Ann. of
  Math. **184** (2016), §5 (the spectral expansion of a Maass form in the modes at a cusp).
-/

public noncomputable section

open Complex UpperHalfPlane CongruenceSubgroup MeasureTheory Set Filter Topology InnerProductSpace
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Real Laplacian ENNReal

namespace TauCeti.MaassForms

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {σ : SL(2, ℤ)} {f g : ℍ → ℂ} {ν y : ℝ}

/-! ### The modes -/

variable (N) in
/-- **The Fourier mode** `g_ν(y) = w⁻¹ ∫₀^w f(σ(x + iy)) e(-νx/w) dx` of `f` at the cusp `σ ∞`, of
real frequency `ν` and at height `y`, where `w = cuspWidthGamma0 N σ` is the width of the cusp and
`e(t) = exp(2πit)`. The frequencies relevant to a function with multiplier `e(ν₀)` at the cusp are
`ν ∈ ν₀ + ℤ` (`TauCeti.MaassForms.hasSum_fourierModeAt`). -/
def fourierModeAt (σ : SL(2, ℤ)) (f : ℍ → ℂ) (ν y : ℝ) : ℂ :=
  (cuspWidthGamma0 N σ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..cuspWidthGamma0 N σ,
    cexp (-(2 * π * I * ν * x / cuspWidthGamma0 N σ)) * f (σ • pt x y)

variable (N) in
theorem fourierModeAt_def (σ : SL(2, ℤ)) (f : ℍ → ℂ) (ν y : ℝ) :
    fourierModeAt N σ f ν y = (cuspWidthGamma0 N σ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..cuspWidthGamma0 N σ,
      cexp (-(2 * π * I * ν * x / cuspWidthGamma0 N σ)) * f (σ • pt x y) := (rfl)

/-- The zeroth mode is the constant term. -/
@[simp]
theorem fourierModeAt_eq_constantTerm : fourierModeAt N σ f 0 = constantTerm N σ f := by
  ext y
  rw [fourierModeAt_def, constantTerm_def]
  simp

/-- At the cusp `∞`, of width one, the mode is `∫₀¹ f(x + iy) e(-νx) dx`. -/
theorem fourierModeAt_one [NeZero N] (f : ℍ → ℂ) (ν y : ℝ) :
    fourierModeAt N 1 f ν y = ∫ x in (0 : ℝ)..1, cexp (-(2 * π * I * ν * x)) * f (pt x y) := by
  simp [fourierModeAt_def, cuspWidthGamma0_one]

@[simp]
theorem fourierModeAt_zero : fourierModeAt N σ 0 ν y = 0 := by
  simp [fourierModeAt_def]

theorem fourierModeAt_const_smul (c : ℂ) :
    fourierModeAt N σ (c • f) ν y = c * fourierModeAt N σ f ν y := by
  simp only [fourierModeAt_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    intervalIntegral.integral_const_mul]

theorem fourierModeAt_add (hf : Continuous f) (hg : Continuous g) :
    fourierModeAt N σ (f + g) ν y = fourierModeAt N σ f ν y + fourierModeAt N σ g ν y := by
  have hc : Continuous fun x : ℝ ↦ cexp (-(2 * π * I * ν * x / cuspWidthGamma0 N σ)) := by
    fun_prop
  rw [fourierModeAt_def, fourierModeAt_def, fourierModeAt_def, ← mul_add]
  congr 1
  simp only [Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add
    ((intervalIntegrable_smul_pt hf σ y _ _).continuousOn_mul hc.continuousOn)
    ((intervalIntegrable_smul_pt hg σ y _ _).continuousOn_mul hc.continuousOn)

/-- A Fourier mode is at most any bound for `|f|` on the horizontal line of its height. -/
theorem norm_fourierModeAt_le {C : ℝ} (h : ∀ x : ℝ, ‖f (σ • pt x y)‖ ≤ C) :
    ‖fourierModeAt N σ f ν y‖ ≤ C := by
  rcases (cuspWidthGamma0 N σ).eq_zero_or_pos with hw | hw
  · simpa [fourierModeAt_def, hw] using (norm_nonneg _).trans (h 0)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0)
    (b := (cuspWidthGamma0 N σ : ℝ)) (C := C)
    (f := fun x : ℝ ↦ cexp (-(2 * π * I * ν * x / cuspWidthGamma0 N σ)) * f (σ • pt x y))
    fun x _ ↦ by
      rw [norm_mul, show -(2 * π * I * ν * x / cuspWidthGamma0 N σ) =
        ((-(2 * π * ν * x / cuspWidthGamma0 N σ) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, one_mul]
      exact h x
  rw [fourierModeAt_def, norm_mul, norm_inv, norm_natCast, inv_mul_le_iff₀ (Nat.cast_pos.mpr hw)]
  simpa [mul_comm C] using hint

/-! ### Reflection and dilation at the cusp `∞` -/

/-- **The reflection reverses the modes at `∞`**: for `f` automorphic of any level and an integer
`n`, the mode of `z ↦ f (-conj z)` of frequency `n` is the mode of `f` of frequency `-n`, at every
height `y > 0`. -/
theorem IsAutomorphic.fourierModeAt_one_reflection {M : ℕ} [NeZero M] (hf : IsAutomorphic N χ f)
    (n : ℤ) (hy : 0 < y) :
    fourierModeAt M 1 (MaassForms.reflection f) n y = fourierModeAt M 1 f (-n) y := by
  set k : ℝ → ℂ := fun x ↦ cexp (2 * π * I * n * x) * f (pt x y)
  have hk : Function.Periodic k 1 := by
    refine Function.Periodic.mul (fun x ↦ ?_) (hf.periodic_pt y)
    rw [show 2 * π * I * n * ((x + 1 : ℝ) : ℂ) = 2 * π * I * (n * x + n) by push_cast; ring,
      exp_two_pi_mul_I_mul_add_intCast, ← mul_assoc]
  have hJ (x : ℝ) : J • pt x y = pt (-x) y := by
    ext1
    rw [coe_J_smul, coe_pt x hy, coe_pt (-x) hy]
    simp [add_comm]
  rw [fourierModeAt_one, fourierModeAt_one]
  calc ∫ x in (0 : ℝ)..1, cexp (-(2 * π * I * (n : ℝ) * x)) * MaassForms.reflection f (pt x y)
      = ∫ x in (0 : ℝ)..1, k (-x) :=
        intervalIntegral.integral_congr fun x _ ↦ by simp [k, hJ]
    _ = ∫ x in (0 : ℝ)..1, k x := hk.intervalIntegral_comp_neg
    _ = _ := intervalIntegral.integral_congr fun x _ ↦ by simp [k]

/-- The mode at `∞` of a dilate `z ↦ f (d z)` at height `y`, after the substitution `x ↦ d x` and
the subdivision of `[0, d]` into `d` periods. -/
private theorem IsAutomorphic.fourierModeAt_one_comp_scaleGL_smul_eq_geom_sum {M : ℕ} [NeZero M]
    (hf : IsAutomorphic N χ f) (d : ℕ) [NeZero d] (n : ℤ) (hy : 0 < y) :
    fourierModeAt M 1 (fun z ↦ f (scaleGL d • z)) n y =
      (d : ℂ)⁻¹ * ((∑ j ∈ Finset.range d, cexp (-(2 * π * I * n / d)) ^ j) *
        ∫ x in (0 : ℝ)..1, cexp (-(2 * π * I * n * x / d)) * f (pt x (d * y))) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hdy : 0 < d * y := mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) hy
  set k : ℝ → ℂ := fun x ↦ cexp (-(2 * π * I * n * x / d)) * f (pt x (d * y))
  have hper (x : ℝ) : f (pt (x + 1) (d * y)) = f (pt x (d * y)) := hf.periodic_pt (d * y) x
  have hk (x : ℝ) : k (x + 1) = cexp (-(2 * π * I * n / d)) • k x := by
    simp only [k, hper x, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hpt (x : ℝ) : scaleGL d • pt x y = pt (d * x) (d * y) := by
    ext1
    rw [coe_scaleGL_smul, coe_pt x hy, coe_pt _ hdy]
    push_cast
    ring
  have h := intervalIntegral.integral_add_nsmul_eq_geom_sum_smul hk 0 d
  rw [zero_add, zero_add, nsmul_one, smul_eq_mul] at h
  have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) k hd
  rw [mul_zero, mul_one, real_smul, ofReal_inv, ofReal_natCast] at h2
  rw [fourierModeAt_one, ← h, ← h2]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [k, hpt]
  congr 2
  push_cast
  field_simp

/-- **The modes at `∞` of a dilate**: for `f` automorphic of any level, an integer `n` and `y > 0`,
the mode of `z ↦ f (d z)` of frequency `n` at height `y` is the mode of `f` of frequency `n / d` at
height `d y` if `d ∣ n`, and `0` otherwise. -/
theorem IsAutomorphic.fourierModeAt_one_comp_scaleGL_smul {M : ℕ} [NeZero M]
    (hf : IsAutomorphic N χ f) (d : ℕ) [NeZero d] (n : ℤ) (hy : 0 < y) :
    fourierModeAt M 1 (fun z ↦ f (scaleGL d • z)) n y =
      if (d : ℤ) ∣ n then fourierModeAt M 1 f (n / d : ℤ) (d * y) else 0 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  -- the sum over the `d` periods is a complete character sum modulo `d`
  have hsum : ∑ j ∈ Finset.range d, cexp (-(2 * π * I * n / d)) ^ j =
      if (d : ℤ) ∣ n then (d : ℂ) else 0 := by
    have h := sum_range_exp_two_pi_I_mul_div d (-n)
    simp only [dvd_neg] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [hf.fourierModeAt_one_comp_scaleGL_smul_eq_geom_sum d n hy, hsum]
  split_ifs with hdn
  · obtain ⟨m, rfl⟩ := hdn
    rw [Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (NeZero.ne d)),
      inv_mul_cancel_left₀ hd, fourierModeAt_one]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 2
    push_cast
    field_simp
  · rw [zero_mul, mul_zero]

/-! ### Square-integrability in the cusp -/

/-- The Fourier modes of an almost everywhere strongly measurable function are almost everywhere
strongly measurable functions of the height `y > 0`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.fourierModeAt (hf : AEStronglyMeasurable f)
    (σ : SL(2, ℤ)) (ν : ℝ) :
    AEStronglyMeasurable (MaassForms.fourierModeAt N σ f ν) (volume.restrict (Ioi 0)) := by
  have hσ : AEStronglyMeasurable fun z : ℍ ↦ f (σ • z) :=
    hf.comp_measurePreserving (measurePreserving_smul σ volume)
  -- in the coordinates `(x, y)`, `f ∘ σ` is measurable on `ℝ × (0, ∞)`
  have hplane := aestronglyMeasurable_comp_ofComplex hσ
  rw [← reProdIm_univ_Ioi_zero] at hplane
  have hprod := hplane.comp_measurePreserving
    (measurePreserving_measurableEquivRealProd_reProdIm .univ measurableSet_Ioi).symm
  rw [Measure.restrict_univ] at hprod
  -- the mode is the integral over a period in `x`
  have hint := ((by fun_prop : Continuous fun q : ℝ × ℝ ↦
    cexp (-(2 * π * I * ν * q.2 / cuspWidthGamma0 N σ))).aestronglyMeasurable.mul
      (hprod.prod_swap.mono_ac (Measure.AbsolutelyContinuous.rfl.prod
        (Measure.restrict_le_self (s := Ioc 0 (cuspWidthGamma0 N σ : ℝ))).absolutelyContinuous))
    ).integral_prod_right'
  refine (hint.const_mul (cuspWidthGamma0 N σ : ℂ)⁻¹).congr (.of_forall fun y ↦ ?_)
  simp only [fourierModeAt_def, intervalIntegral.integral_of_le (Nat.cast_nonneg _), Pi.mul_apply,
    Function.comp_apply, Prod.swap_prod_mk, measurableEquivRealProd_symm_apply, pt_def,
    mk_eq_add_mul_I]

/-- **The square of a mode is at most the mean of `|f|²` over a period**:
`|g_ν(y)|² ≤ w⁻¹ ∫₀^w |f(σ(x + iy))|² dx`, where `w` is the width of the cusp. -/
theorem eNorm_fourierModeAt_sq_le (σ : SL(2, ℤ)) (f : ℍ → ℂ) (ν y : ℝ) :
    ‖fourierModeAt N σ f ν y‖ₑ ^ 2 ≤ (cuspWidthGamma0 N σ : ℝ≥0∞)⁻¹ *
      ∫⁻ x in Ico (0 : ℝ) (cuspWidthGamma0 N σ), ‖f (σ • pt x y)‖ₑ ^ 2 := by
  rcases (cuspWidthGamma0 N σ).eq_zero_or_pos with hw | hw
  · simp [fourierModeAt_def, hw]
  have hw0 : (cuspWidthGamma0 N σ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hw.ne'
  have hinv : ‖(cuspWidthGamma0 N σ : ℂ)⁻¹‖ₑ = (cuspWidthGamma0 N σ : ℝ≥0∞)⁻¹ := by
    rw [eNorm_inv (Nat.cast_ne_zero.mpr hw.ne'), ← ofReal_norm, norm_natCast,
      ENNReal.ofReal_natCast]
  have hexp (x : ℝ) : ‖cexp (-(2 * π * I * ν * x / cuspWidthGamma0 N σ)) * f (σ • pt x y)‖ₑ =
      ‖f (σ • pt x y)‖ₑ := by
    rw [eNorm_mul, show -(2 * π * I * ν * x / cuspWidthGamma0 N σ) =
      ((-(2 * π * ν * x / cuspWidthGamma0 N σ) : ℝ) : ℂ) * I by push_cast; ring,
      eNorm_exp_ofReal_mul_I, one_mul]
  -- the Cauchy–Schwarz inequality over the period
  have hcs := MeasureTheory.eNorm_integral_sq_le_of_ae_compl_eq_zero (S := univ)
    (μ := volume.restrict (Ioc (0 : ℝ) (cuspWidthGamma0 N σ)))
    (g := fun x : ℝ ↦ cexp (-(2 * π * I * ν * x / cuspWidthGamma0 N σ)) * f (σ • pt x y)) (by simp)
  simp only [hexp, Measure.restrict_univ, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.ofReal_natCast] at hcs
  rw [fourierModeAt_def, intervalIntegral.integral_of_le (Nat.cast_nonneg _), eNorm_mul, mul_pow,
    hinv, restrict_Ico_eq_restrict_Ioc]
  refine (mul_le_mul_right hcs _).trans_eq ?_
  rw [sq, mul_assoc, ENNReal.inv_mul_cancel_left hw0 (ENNReal.natCast_ne_top _)]

/-- **The modes of a square-integrable automorphic function are square-integrable at infinity**: if
`f` is moreover almost everywhere strongly measurable, then `∫_w^∞ |g_ν(y)|² y⁻² dy < ∞` for every
real frequency `ν`, where `w` is the width of the cusp. -/
theorem IsSquareIntegrable.integrableOn_norm_sq_fourierModeAt_div_sq [NeZero N]
    (hf : IsSquareIntegrable N f) (hfa : IsAutomorphic N χ f) (hfm : AEStronglyMeasurable f)
    (σ : SL(2, ℤ)) (ν : ℝ) :
    IntegrableOn (fun y ↦ ‖fourierModeAt N σ f ν y‖ ^ 2 / y ^ 2)
      (Ioi (cuspWidthGamma0 N σ : ℝ)) := by
  have hw : (cuspWidthGamma0 N σ : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (cuspWidthGamma0_pos N σ).ne'
  have hm := (hfm.fourierModeAt (N := N) σ ν).mono_measure
    (Measure.restrict_mono (Ioi_subset_Ioi (Nat.cast_nonneg (cuspWidthGamma0 N σ))) le_rfl)
  refine ⟨(hm.norm.pow 2).div₀ (by fun_prop), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hw))
    (hf.lintegral_smul_pt_lt_top hfa σ))
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hw)]
  refine lintegral_mono fun y ↦ ?_
  rw [div_eq_inv_mul, eNorm_mul, eNorm_pow, eNorm_norm, ← ofReal_norm,
    Real.norm_of_nonneg (by positivity), mul_left_comm]
  gcongr
  exact eNorm_fourierModeAt_sq_le σ f ν y

/-! ### Calculus in the coordinates `x + iy` -/

/-- The mode of `G : ℂ → ℂ` along the horizontal line of height `y`, over a period `w`. -/
private def lineMode (G : ℂ → ℂ) (w ν y : ℝ) : ℂ :=
  (w : ℂ)⁻¹ * ∫ x in (0 : ℝ)..w, cexp (-(2 * π * I * ν * x / w)) * G (x + y * I)

private theorem contDiff_cexp_twist {n : WithTop ℕ∞} (ν w : ℝ) :
    ContDiff ℝ n fun x : ℝ ↦ cexp (-(2 * π * I * ν * x / w)) :=
  (((contDiff_const.mul ofRealCLM.contDiff).div_const _).neg).cexp

private theorem contDiff_ofReal_add_mul_I {n : WithTop ℕ∞} (y : ℝ) :
    ContDiff ℝ n fun x : ℝ ↦ (x : ℂ) + y * I :=
  ofRealCLM.contDiff.add contDiff_const

private theorem hasDerivAt_comp_ofReal_add {H : ℂ → ℂ} {x : ℝ}
    (hH : DifferentiableAt ℝ H (x + y * I)) :
    HasDerivAt (fun t : ℝ ↦ H (t + y * I)) (fderiv ℝ H (x + y * I) 1) x := by
  have hl : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + y * I) 1 x := by
    simpa using (ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
  exact hH.hasFDerivAt.comp_hasDerivAt x hl

private theorem hasDerivAt_comp_add_ofReal_mul_I {H : ℂ → ℂ} {x : ℝ}
    (hH : DifferentiableAt ℝ H (x + y * I)) :
    HasDerivAt (fun t : ℝ ↦ H (x + t * I)) (fderiv ℝ H (x + y * I) I) y := by
  have hl : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + t * I) I y := by
    simpa using ((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
  exact hH.hasFDerivAt.comp_hasDerivAt y hl

private theorem differentiableAt_of_contDiffOn {G : ℂ → ℂ} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hG : ContDiffOn ℝ n G upperHalfPlaneSet) (x : ℝ) (hy : 0 < y) :
    DifferentiableAt ℝ G (x + y * I) :=
  (hG.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds
    (add_mul_I_mem_upperHalfPlaneSet x hy))).differentiableAt hn

/-- The integrand `(t, x) ↦ e(-νx/w) G(x + it)` of the modes is `Cⁿ` on `t > 0`. -/
private theorem contDiffOn_cexp_mul_comp_add_mul_I {G : ℂ → ℂ} {n : WithTop ℕ∞}
    (hG : ContDiffOn ℝ n G upperHalfPlaneSet) (ν w : ℝ) :
    ContDiffOn ℝ n (fun q : ℝ × ℝ ↦ cexp (-(2 * π * I * ν * q.2 / w)) * G (q.2 + q.1 * I))
      {q | 0 < q.1} :=
  ((contDiff_cexp_twist ν w).comp contDiff_snd).contDiffOn.mul (hG.comp
    ((ofRealCLM.contDiff.comp contDiff_snd).add
      ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).contDiffOn
    fun q hq ↦ add_mul_I_mem_upperHalfPlaneSet q.2 hq)

/-- Differentiation in `y` under the integral over a horizontal segment. -/
private theorem hasDerivAt_integral_cexp_mul {H : ℂ → ℂ} (hH : ContDiffOn ℝ 1 H upperHalfPlaneSet)
    (ν w a b : ℝ) (hy : 0 < y) :
    HasDerivAt (fun y : ℝ ↦ ∫ x in a..b, cexp (-(2 * π * I * ν * x / w)) * H (x + y * I))
      (∫ x in a..b, cexp (-(2 * π * I * ν * x / w)) * fderiv ℝ H (x + y * I) I) y := by
  set U : Set (ℝ × ℝ) := {q | 0 < q.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  set Φ : ℝ × ℝ → ℂ := fun q ↦ cexp (-(2 * π * I * ν * q.2 / w)) * H (q.2 + q.1 * I)
  have hΦ : ContDiffOn ℝ 1 Φ U := contDiffOn_cexp_mul_comp_add_mul_I hH ν w
  have hsub : {y} ×ˢ uIcc a b ⊆ U := fun q hq ↦ by
    simp only [mem_prod, mem_singleton_iff] at hq
    simpa [U, hq.1] using hy
  refine ((hasDerivAt_intervalIntegral_of_contDiffOn hU hΦ hsub).2).congr_deriv
    (intervalIntegral.integral_congr fun x _ ↦ ?_)
  -- the partial derivative of `Φ` in the first variable is the derivative along `I`
  have hq : (y, x) ∈ U := hy
  have h₁ : HasDerivAt (fun t ↦ Φ (t, x)) (fderiv ℝ Φ (y, x) (1, 0)) y :=
    HasFDerivAt.comp_hasDerivAt (l := Φ) y ((hΦ.differentiableOn one_ne_zero _ hq).differentiableAt
      (hU.mem_nhds hq)).hasFDerivAt (HasDerivAt.prodMk (hasDerivAt_id' y) (hasDerivAt_const y x))
  have h₂ : HasDerivAt (fun t ↦ Φ (t, x))
      (cexp (-(2 * π * I * ν * x / w)) * fderiv ℝ H (x + y * I) I) y :=
    (hasDerivAt_comp_add_ofReal_mul_I
      (differentiableAt_of_contDiffOn one_ne_zero hH x hy)).const_mul
      (cexp (-(2 * π * I * ν * x / w)))
  exact h₁.unique h₂

/-- The modes of a `Cⁿ` function are `Cⁿ` in the height. -/
private theorem contDiffOn_lineMode {G : ℂ → ℂ} {n : ℕ∞}
    (hG : ContDiffOn ℝ n G upperHalfPlaneSet) (w ν : ℝ) :
    ContDiffOn ℝ n (lineMode G w ν) (Ioi 0) :=
  contDiffOn_const.mul (ContDiffOn.parametric_intervalIntegral (μ := volume) isOpen_Ioi
    ((contDiffOn_cexp_mul_comp_add_mul_I hG ν w).mono fun _ hq ↦ hq.1))

/-- The `x`-derivative of a slice with multiplier `e(ν)` over the period `w` has the same
multiplier. -/
private theorem fderiv_ofReal_add_width_add_mul_I {G : ℂ → ℂ}
    (hG : ContDiffOn ℝ 2 G upperHalfPlaneSet) {w : ℝ} (hy : 0 < y)
    (hper : ∀ x : ℝ, G (((x + w : ℝ) : ℂ) + y * I) = cexp (2 * π * I * ν) * G (x + y * I))
    (x : ℝ) :
    fderiv ℝ G (((x + w : ℝ) : ℂ) + y * I) 1 = cexp (2 * π * I * ν) * fderiv ℝ G (x + y * I) 1 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ G (((t + w : ℝ) : ℂ) + y * I))
      (fderiv ℝ G (((x + w : ℝ) : ℂ) + y * I) 1) x :=
    (hasDerivAt_comp_ofReal_add
      (differentiableAt_of_contDiffOn two_ne_zero hG (x + w) hy)).comp_add_const x w
  have h2 : HasDerivAt (fun t : ℝ ↦ G (((t + w : ℝ) : ℂ) + y * I))
      (cexp (2 * π * I * ν) * fderiv ℝ G (x + y * I) 1) x := by
    simp only [hper]
    exact (hasDerivAt_comp_ofReal_add
      (differentiableAt_of_contDiffOn two_ne_zero hG x hy)).const_mul _
  exact h1.unique h2

/-- Integrating the second `x`-derivative against `e(-νx/w)` over a period of the twisted slice
(`TauCeti.integral_cexp_mul_eq_neg_sq_mul_integral_of_hasDerivAt`). -/
private theorem integral_cexp_mul_fderiv_fderiv_one {G : ℂ → ℂ}
    (hG : ContDiffOn ℝ 2 G upperHalfPlaneSet) {w : ℝ} (hy : 0 < y)
    (hper : ∀ x : ℝ, G (((x + w : ℝ) : ℂ) + y * I) = cexp (2 * π * I * ν) * G (x + y * I)) :
    ∫ x in (0 : ℝ)..w, cexp (-(2 * π * I * ν * x / w)) *
        fderiv ℝ (fun q ↦ fderiv ℝ G q 1) (x + y * I) 1 =
      -(2 * π * ν / w) ^ 2 *
        ∫ x in (0 : ℝ)..w, cexp (-(2 * π * I * ν * x / w)) * G (x + y * I) := by
  have hper0 := hper 0
  have hper'0 := fderiv_ofReal_add_width_add_mul_I hG hy hper 0
  simp only [zero_add] at hper0 hper'0
  exact integral_cexp_mul_eq_neg_sq_mul_integral_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_comp_ofReal_add (differentiableAt_of_contDiffOn two_ne_zero hG x hy))
    (fun x _ ↦ hasDerivAt_comp_ofReal_add
      (differentiableAt_of_contDiffOn one_ne_zero
        (hG.fderiv_apply_of_isOpen isOpen_upperHalfPlaneSet (m := 1) (by norm_num) 1) x hy))
    (((hG.continuousOn_fderiv_fderiv_apply isOpen_upperHalfPlaneSet
      1).comp_ofReal_add_mul_I_upperHalfPlane hy).intervalIntegrable _ _)
    hper0 hper'0

/-- **The Fourier expansion of a twisted-periodic `C²` function along a horizontal line**
(`TauCeti.hasSum_integral_cexp_mul_mul_cexp_of_contDiff`). -/
private theorem hasSum_lineMode {G : ℂ → ℂ} (hG : ContDiffOn ℝ 2 G upperHalfPlaneSet) {w : ℝ}
    (hw : 0 < w) (hy : 0 < y)
    (hper : ∀ x : ℝ, G (((x + w : ℝ) : ℂ) + y * I) = cexp (2 * π * I * ν) * G (x + y * I))
    (x : ℝ) :
    HasSum (fun n : ℤ ↦ lineMode G w (ν + n) y * cexp (2 * π * I * (ν + n) * x / w))
      (G (x + y * I)) := by
  have : Fact (0 < w) := ⟨hw⟩
  simpa only [lineMode, ofReal_add, ofReal_intCast] using
    hasSum_integral_cexp_mul_mul_cexp_of_contDiff (φ := fun t : ℝ ↦ G (t + y * I))
      (hG.comp_contDiff (contDiff_ofReal_add_mul_I y) fun t ↦
        add_mul_I_mem_upperHalfPlaneSet t hy) hper x

/-- **The mode equation along horizontal lines**, for `G` with `-y² Δ G = λ G` on the line of
height `y`. -/
private theorem deriv_deriv_lineMode {G : ℂ → ℂ} (hG : ContDiffOn ℝ 2 G upperHalfPlaneSet)
    {w : ℝ} (hy : 0 < y)
    (hper : ∀ x : ℝ, G (((x + w : ℝ) : ℂ) + y * I) = cexp (2 * π * I * ν) * G (x + y * I))
    {lam : ℂ} (hΔ : ∀ x : ℝ, -((y : ℂ) ^ 2) * Δ G (x + y * I) = lam * G (x + y * I)) :
    deriv (deriv (lineMode G w ν)) y = ((2 * π * ν / w) ^ 2 - lam / y ^ 2) * lineMode G w ν y := by
  set E : ℝ → ℂ := fun x ↦ cexp (-(2 * π * I * ν * x / w))
  have hm1 : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (lineMode G w ν)
      ((w : ℂ)⁻¹ * ∫ x in (0 : ℝ)..w, E x * fderiv ℝ G (x + t * I) I) t := fun t ht ↦
    (hasDerivAt_integral_cexp_mul (hG.of_le (by norm_num)) ν w 0 w ht).const_mul _
  have hm2 : HasDerivAt (fun t : ℝ ↦ (w : ℂ)⁻¹ * ∫ x in (0 : ℝ)..w, E x * fderiv ℝ G (x + t * I) I)
      ((w : ℂ)⁻¹ * ∫ x in (0 : ℝ)..w, E x * fderiv ℝ (fun q ↦ fderiv ℝ G q I) (x + y * I) I) y :=
    (hasDerivAt_integral_cexp_mul
      (hG.fderiv_apply_of_isOpen isOpen_upperHalfPlaneSet (m := 1) (by norm_num) I) ν w 0 w
      hy).const_mul _
  have hderiv : deriv (lineMode G w ν) =ᶠ[𝓝 y]
      fun t : ℝ ↦ (w : ℂ)⁻¹ * ∫ x in (0 : ℝ)..w, E x * fderiv ℝ G (x + t * I) I := by
    filter_upwards [Ioi_mem_nhds hy] with t ht using (hm1 t ht).deriv
  rw [hderiv.deriv_eq, hm2.deriv]
  -- the eigenvalue equation trades `∂ᵧ²` for `-λ/y²` and `-∂ₓ²`
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hpt (x : ℝ) : E x * fderiv ℝ (fun q ↦ fderiv ℝ G q I) (x + y * I) I =
      -(lam / y ^ 2) * (E x * G (x + y * I)) -
        E x * fderiv ℝ (fun q ↦ fderiv ℝ G q 1) (x + y * I) 1 := by
    have h := hΔ x
    have hd : DifferentiableAt ℝ (fderiv ℝ G) (x + y * I) :=
      ((hG.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds
        (add_mul_I_mem_upperHalfPlaneSet x hy))).fderiv_right
        (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hd] at h
    field_simp
    linear_combination -(E x) * h
  have hcE : Continuous E := by fun_prop
  have hint₁ : IntervalIntegrable (fun x ↦ E x * G (x + y * I)) volume 0 w :=
    (hcE.mul (hG.continuousOn.comp_ofReal_add_mul_I_upperHalfPlane hy)).intervalIntegrable _ _
  have hint₂ : IntervalIntegrable
      (fun x ↦ E x * fderiv ℝ (fun q ↦ fderiv ℝ G q 1) (x + y * I) 1) volume 0 w :=
    (hcE.mul ((hG.continuousOn_fderiv_fderiv_apply isOpen_upperHalfPlaneSet
      1).comp_ofReal_add_mul_I_upperHalfPlane hy)).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr (μ := volume) fun x _ ↦ hpt x,
    intervalIntegral.integral_sub (hint₁.const_mul _) hint₂, intervalIntegral.integral_const_mul,
    integral_cexp_mul_fderiv_fderiv_one hG hy hper, lineMode]
  ring

/-! ### The expansion and the mode equation at a cusp -/

/-- The function `f` read in the coordinates `x + iy` of the cusp `σ ∞`, as a function on `ℂ`. -/
private def cuspCoord (σ : SL(2, ℤ)) (f : ℍ → ℂ) (p : ℂ) : ℂ :=
  f (σ • pt p.re p.im)

private theorem cuspCoord_ofReal_add (σ : SL(2, ℤ)) (f : ℍ → ℂ) (x y : ℝ) :
    cuspCoord σ f (x + y * I) = f (σ • pt x y) := by
  simp [cuspCoord]

private theorem fourierModeAt_eq_lineMode (σ : SL(2, ℤ)) (f : ℍ → ℂ) :
    fourierModeAt N σ f ν = lineMode (cuspCoord σ f) (cuspWidthGamma0 N σ) ν := by
  ext y
  simp [fourierModeAt_def, lineMode, cuspCoord_ofReal_add]

/-- On `ℍ` the coordinate function of the cusp `σ ∞` is `τ ↦ f (σ τ)` read through `ofComplex`. -/
private theorem cuspCoord_eqOn (σ : SL(2, ℤ)) (f : ℍ → ℂ) :
    EqOn (cuspCoord σ f) ((fun τ ↦ f (σ • τ)) ∘ ofComplex) upperHalfPlaneSet := by
  intro p hp
  have h : pt p.re p.im = ofComplex p := by
    ext1
    rw [coe_pt _ hp, ofComplex_apply_of_im_pos hp, coe_mk, Complex.re_add_im]
  simp [cuspCoord, h]

private theorem contDiffOn_cuspCoord {n : WithTop ℕ∞}
    (hf : ∀ z : ℍ, ContDiffAt ℝ n (f ∘ ofComplex) z) (σ : SL(2, ℤ)) :
    ContDiffOn ℝ n (cuspCoord σ f) upperHalfPlaneSet := by
  refine ContDiffOn.congr (fun p hp ↦ ?_) (cuspCoord_eqOn σ f)
  have h := contDiffAt_comp_psl_smul (QuotientGroup.mk (Matrix.SpecialLinearGroup.map
    (Int.castRingHom ℝ) σ)) (f := f) (z := ⟨p, hp⟩) (hf _)
  refine (h.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards with q
  simp [pslMk_smul]

/-- The quasi-periodicity of `f` under the generator of the stabilizer of `σ ∞`, read along a
horizontal line in the coordinate of the cusp. -/
private theorem cuspCoord_add_width
    (hζ : ∀ z, f ((cuspGeneratorGamma0 N σ : SL(2, ℤ)) • z) = cexp (2 * π * I * ν) * f z)
    (hy : 0 < y) (x : ℝ) :
    cuspCoord σ f (((x + cuspWidthGamma0 N σ : ℝ) : ℂ) + y * I) =
      cexp (2 * π * I * ν) * cuspCoord σ f (x + y * I) := by
  rw [cuspCoord_ofReal_add, cuspCoord_ofReal_add, pt_add x _ hy, ← cuspGeneratorGamma0_smul_smul,
    hζ]

/-- **The Fourier expansion at the cusp `σ ∞`.** Let `f` be `C²` and transform under the
generator `σ T^w σ⁻¹` of the stabilizer of `σ ∞` by the multiplier `e(ν)`, where
`w = cuspWidthGamma0 N σ` and `N` is positive. Then for `y > 0` and every real `x`,
`f(σ(x + iy)) = ∑_{n ∈ ℤ} g_{ν + n}(y) e((ν + n)x/w)` in terms of the Fourier modes
`g_μ = fourierModeAt N σ f μ`. -/
theorem hasSum_fourierModeAt [NeZero N] (hf : ∀ z : ℍ, ContDiffAt ℝ 2 (f ∘ ofComplex) z)
    (hζ : ∀ z, f ((cuspGeneratorGamma0 N σ : SL(2, ℤ)) • z) = cexp (2 * π * I * ν) * f z)
    (x : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℤ ↦ fourierModeAt N σ f (ν + n) y *
      cexp (2 * π * I * (ν + n) * x / cuspWidthGamma0 N σ)) (f (σ • pt x y)) := by
  have h := hasSum_lineMode (contDiffOn_cuspCoord hf σ)
    (Nat.cast_pos.mpr (cuspWidthGamma0_pos N σ)) hy (cuspCoord_add_width hζ hy) x
  simpa only [fourierModeAt_eq_lineMode, ofReal_natCast, cuspCoord_ofReal_add] using h

/-- The Fourier modes of a `Cⁿ` function are `Cⁿ` functions of the height `y > 0`. -/
theorem contDiffOn_fourierModeAt {n : ℕ∞} (hf : ∀ z : ℍ, ContDiffAt ℝ n (f ∘ ofComplex) z)
    (σ : SL(2, ℤ)) (ν : ℝ) : ContDiffOn ℝ n (fourierModeAt N σ f ν) (Ioi 0) := by
  rw [fourierModeAt_eq_lineMode]
  exact contDiffOn_lineMode (contDiffOn_cuspCoord hf σ) _ _

/-- **The mode equation.** Let `f` be `C²`, transform under the generator `σ T^w σ⁻¹` of the
stabilizer of `σ ∞` by the multiplier `e(ν)`, where `w = cuspWidthGamma0 N σ`, and satisfy
`Δ f = λ f` for the hyperbolic Laplacian `Δ = -y² (∂ₓ² + ∂ᵧ²)`. Then for `y > 0` the Fourier mode
`g_ν = fourierModeAt N σ f ν` satisfies `g_ν'' = ((2πν/w)² - λ/y²) g_ν`, that is,
`-y² g_ν'' + (2πν/w)² y² g_ν = λ g_ν`. -/
theorem deriv_deriv_fourierModeAt (hf : ∀ z : ℍ, ContDiffAt ℝ 2 (f ∘ ofComplex) z)
    (hζ : ∀ z, f ((cuspGeneratorGamma0 N σ : SL(2, ℤ)) • z) = cexp (2 * π * I * ν) * f z)
    {lam : ℂ} (hΔ : ∀ z, hyperbolicLaplacian f z = lam * f z) (hy : 0 < y) :
    deriv (deriv (fourierModeAt N σ f ν)) y =
      ((2 * π * ν / cuspWidthGamma0 N σ) ^ 2 - lam / y ^ 2) * fourierModeAt N σ f ν y := by
  -- `Δ` commutes with `σ`, so the coordinate function is again an eigenfunction
  have hΔG (x : ℝ) : -((y : ℂ) ^ 2) * Δ (cuspCoord σ f) (x + y * I) =
      lam * cuspCoord σ f (x + y * I) := by
    have h := hyperbolicLaplacian_comp_smul (g := (σ : GL (Fin 2) ℝ)) (z := pt x y) (hf _)
    rw [hyperbolicLaplacian_apply, coe_pt x hy, im_pt x hy, hΔ] at h
    rw [cuspCoord_ofReal_add, (laplacian_congr_nhds ((cuspCoord_eqOn σ f).eventuallyEq_of_mem
      (isOpen_upperHalfPlaneSet.mem_nhds (add_mul_I_mem_upperHalfPlaneSet x hy)))).self_of_nhds]
    -- `h` is stated for the action of `σ` through `GL(2, ℝ)`; `sl_moeb` rewrites the action of
    -- `σ ∈ SL(2, ℤ)` in the goal into that form
    simpa only [ModularGroup.sl_moeb] using h
  have h := deriv_deriv_lineMode (contDiffOn_cuspCoord hf σ) hy (cuspCoord_add_width hζ hy) hΔG
  simpa only [fourierModeAt_eq_lineMode, ofReal_natCast] using h

/-! ### Maass forms -/

/-- **The Fourier expansion of a Maass form at the cusp `σ ∞`**, at the frequencies `ν + ℤ` for
`e(ν) = cuspMultiplier χ σ`. -/
theorem IsMaassForm.hasSum_fourierModeAt [NeZero N] {lam : ℝ} (hf : IsMaassForm N χ lam f)
    (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) (x : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℤ ↦ fourierModeAt N σ f (ν + n) y *
      cexp (2 * π * I * (ν + n) * x / cuspWidthGamma0 N σ)) (f (σ • pt x y)) :=
  MaassForms.hasSum_fourierModeAt (fun z ↦ hf.isSmooth.contDiffAt 2 z)
    (fun z ↦ by rw [hν, hf.isAutomorphic.apply_cuspGeneratorGamma0_smul]) x hy

/-- **The mode equation for a Maass form** of eigenvalue `λ`, at a frequency `ν` with
`e(ν) = cuspMultiplier χ σ`: `-y² g_ν'' + (2πν/w)² y² g_ν = λ g_ν`. -/
theorem IsMaassForm.deriv_deriv_fourierModeAt {lam : ℝ} (hf : IsMaassForm N χ lam f)
    (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) (hy : 0 < y) :
    deriv (deriv (fourierModeAt N σ f ν)) y =
      ((2 * π * ν / cuspWidthGamma0 N σ) ^ 2 - lam / y ^ 2) * fourierModeAt N σ f ν y :=
  MaassForms.deriv_deriv_fourierModeAt (fun z ↦ hf.isSmooth.contDiffAt 2 z)
    (fun z ↦ by rw [hν, hf.isAutomorphic.apply_cuspGeneratorGamma0_smul])
    hf.hyperbolicLaplacian_eq hy

end TauCeti.MaassForms
