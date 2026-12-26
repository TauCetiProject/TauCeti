/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Sobolev.BesselPotential.SecondOrder
import TauCeti.Analysis.Fourier.RieszDerivative.L2
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comp
import TauCeti.Analysis.Sobolev.BesselPotential.Indicator
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Gaussians and indicators in `H²`

Checks of the four descriptions of `H²` (`MeasureTheory.Lp.memSobolev_two_tfae`).

* The Gaussian `u(x) = exp(-π ‖x‖²)` satisfies all of them, and its Laplacian is
  `(4π² ‖x‖² - 2π dim E) u`.
* The indicator of `[-1, 1]` satisfies none of them.
* On the line the Gaussian fixes the constant `4π²` in `‖Δu‖₂ = 4π² ‖ ‖ξ‖² 𝓕 u ‖₂`: one has
  `‖u‖² = 1 / √2`, `‖Δu‖² = 3π² / √2` and `‖ ‖ξ‖² 𝓕 u ‖² = 3 / (16π² √2)`. For a Laplacian with
  Fourier multiplier `-‖ξ‖²` the last two numbers would be equal.
-/

public section

namespace TauCeti.Examples.SecondOrder

open Filter Laplacian MeasureTheory Set TemperedDistribution TopologicalSpace
open scoped ENNReal FourierTransform Real SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Laplacian of `u(x) = exp(-π ‖x‖²)` is `(4π² ‖x‖² - 2π dim E) u(x)`. -/
theorem laplacian_gaussian_pi (x : E) :
    (Δ (SchwartzMap.gaussian (V := E) (b := (π : ℂ)) Real.pi_pos : 𝓢(E, ℂ))) x =
      (4 * π ^ 2 * ‖x‖ ^ 2 - 2 * π * Module.finrank ℝ E) *
        SchwartzMap.gaussian (V := E) (b := (π : ℂ)) Real.pi_pos x := by
  have hd (z : ℂ) : HasDerivAt (fun z : ℂ ↦ Complex.exp (-π * z))
      (-π * Complex.exp (-π * z)) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul (-π : ℂ)).cexp
  have h₁ : deriv (fun z : ℂ ↦ Complex.exp (-π * z)) = fun z ↦ -π * Complex.exp (-π * z) :=
    funext fun z ↦ (hd z).deriv
  have h₂ (z : ℂ) : deriv (fun z : ℂ ↦ -π * Complex.exp (-π * z)) z =
      -π * (-π * Complex.exp (-π * z)) := ((hd z).const_mul _).deriv
  have hfun : ⇑(SchwartzMap.gaussian (V := E) (b := (π : ℂ)) Real.pi_pos) =
      fun y : E ↦ (fun z : ℂ ↦ Complex.exp (-π * z)) ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    ext y
    simp [SchwartzMap.gaussian_apply]
  have h := ContDiffAt.laplacian_comp_ofReal_norm_sq (x := x)
    (g := fun z : ℂ ↦ Complex.exp (-π * z)) (by fun_prop)
  rw [SchwartzMap.laplacian_apply, hfun, h, h₁, h₂]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- **The Gaussian satisfies the four descriptions of `H²`.** -/
example (u : Lp ℂ 2 (volume : Measure E))
    (hu : u = (SchwartzMap.gaussian (V := E) (b := (π : ℂ)) Real.pi_pos).toLp 2 volume) :
    MemSobolev 2 2 (u : 𝓢'(E, ℂ)) ∧
    ((∃ v : Wkp (volume : Measure E) ⊤ 2 2,
        (Wkp.value 2 v : E → ℝ) =ᵐ[volume] fun x ↦ (u x).re) ∧
      ∃ w : Wkp (volume : Measure E) ⊤ 2 2,
        (Wkp.value 2 w : E → ℝ) =ᵐ[volume] fun x ↦ (u x).im) ∧
    MemLp (fun ξ ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) • (𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume ∧
    ∃ h : Lp ℂ 2 (volume : Measure E), Δ (u : 𝓢'(E, ℂ)) = (h : 𝓢'(E, ℂ)) := by
  have h : MemSobolev 2 2 (u : 𝓢'(E, ℂ)) := by
    rw [hu, Lp.toTemperedDistribution_toLp_eq]
    exact SchwartzMap.memSobolev _
  have ht := Lp.memSobolev_two_tfae u
  exact ⟨h, (ht.out 1 2).1 h, (ht.out 1 3).1 h, (ht.out 1 4).1 h⟩

/-- **The indicator of `[-1, 1]` satisfies none of the four descriptions of `H²`.** In particular
its distributional second derivative, a difference of derivatives of Dirac masses, is not a
square-integrable function. -/
example (u : Lp ℂ 2 (volume : Measure ℝ)) (hu : u = Complex.ofRealCLM.compLp (indicatorConstLp 2
      (measurableSet_Icc (a := (-1 : ℝ)) (b := 1)).nullMeasurableSet
      measure_Icc_lt_top.ne (1 : ℝ))) :
    ¬ MemSobolev 2 2 (u : 𝓢'(ℝ, ℂ)) ∧
    ¬ ((∃ v : Wkp (volume : Measure ℝ) ⊤ 2 2,
        (Wkp.value 2 v : ℝ → ℝ) =ᵐ[volume] fun x ↦ (u x).re) ∧
      ∃ w : Wkp (volume : Measure ℝ) ⊤ 2 2,
        (Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume] fun x ↦ (u x).im) ∧
    ¬ MemLp (fun ξ ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) • (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) ξ) 2 volume ∧
    ¬ ∃ h : Lp ℂ 2 (volume : Measure ℝ), Δ (u : 𝓢'(ℝ, ℂ)) = (h : 𝓢'(ℝ, ℂ)) := by
  have h : ¬ MemSobolev 2 2 (u : 𝓢'(ℝ, ℂ)) := by
    rw [hu, memSobolev_indicator_Icc_iff (by norm_num)]
    norm_num
  have ht := Lp.memSobolev_two_tfae u
  exact ⟨h, mt (ht.out 1 2).2 h, mt (ht.out 1 3).2 h, mt (ht.out 1 4).2 h⟩

/-! ### The constant `4π²` -/

/-- On the line, `‖ ‖ξ‖² 𝓕 u ‖² = 3 / (16π² √2)` for `u(x) = exp(-π x²)`. -/
theorem toReal_eLpNorm_norm_sq_smul_fourier_gaussian_pi_sq :
    (eLpNorm (fun ξ : ℝ ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) • (𝓕 ((SchwartzMap.gaussian (V := ℝ) (b := (π : ℂ))
      Real.pi_pos).toLp 2 volume) : Lp ℂ 2 (volume : Measure ℝ)) ξ) 2 volume).toReal ^ 2 =
      3 / (16 * π ^ 2 * √2) := by
  have hae : (fun ξ : ℝ ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) • (𝓕 ((SchwartzMap.gaussian (V := ℝ) (b := (π : ℂ))
      Real.pi_pos).toLp 2 volume) : Lp ℂ 2 (volume : Measure ℝ)) ξ) =ᵐ[volume] fun ξ ↦
        ((‖ξ‖ ^ 2 : ℝ) : ℂ) • SchwartzMap.gaussian (V := ℝ) (b := (π : ℂ)) Real.pi_pos ξ := by
    rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.fourier_gaussian_pi]
    filter_upwards [SchwartzMap.coeFn_toLp (SchwartzMap.gaussian (V := ℝ) (b := (π : ℂ))
      Real.pi_pos) two_ne_zero volume] with ξ hξ
    rw [hξ]
  have hm : AEStronglyMeasurable (fun ξ : ℝ ↦
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • SchwartzMap.gaussian (V := ℝ) (b := (π : ℂ)) Real.pi_pos ξ) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  rw [eLpNorm_congr_ae hae, ← integral_norm_sq_eq_toReal_eLpNorm_sq hm]
  have hint (ξ : ℝ) : ‖((‖ξ‖ ^ 2 : ℝ) : ℂ) • SchwartzMap.gaussian (V := ℝ) (b := (π : ℂ))
      Real.pi_pos ξ‖ ^ 2 = ξ ^ (2 * 2) * Real.exp (-(2 * π) * ξ ^ 2) := by
    rw [norm_smul, mul_pow, SchwartzMap.norm_gaussian_apply_sq]
    simp [← pow_mul]
  simp_rw [hint]
  have h4 : (2 * 2).factorial = 24 := by decide
  rw [integral_pow_two_mul_mul_exp_neg_mul_sq, div_mul_cancel_right₀ Real.pi_ne_zero,
    Real.sqrt_inv, h4, Nat.factorial_two]
  push_cast
  field_simp
  norm_num

/-- **The `2π` witness.** On the line, `u(x) = exp(-π x²)` has `‖u‖² = 1 / √2` and
`‖Δu‖² = 3π² / √2`. -/
theorem norm_sq_and_norm_laplacian_sq_gaussian_pi {h : Lp ℂ 2 (volume : Measure ℝ)}
    (hh : Δ ((SchwartzMap.gaussian (V := ℝ) (b := (π : ℂ)) Real.pi_pos).toLp 2 volume : 𝓢'(ℝ, ℂ)) =
      (h : 𝓢'(ℝ, ℂ))) :
    ‖(SchwartzMap.gaussian (V := ℝ) (b := (π : ℂ)) Real.pi_pos).toLp 2 volume‖ ^ 2 = 1 / √2 ∧
      ‖h‖ ^ 2 = 3 * π ^ 2 / √2 := by
  constructor
  · rw [norm_toLp_gaussian_sq, Complex.ofReal_re, div_mul_cancel_right₀ Real.pi_ne_zero,
      Module.finrank_self, Nat.cast_one, ← Real.sqrt_eq_rpow, Real.sqrt_inv, one_div]
  · rw [Lp.norm_laplacian_eq hh, mul_pow, toReal_eLpNorm_norm_sq_smul_fourier_gaussian_pi_sq]
    field_simp
    ring

end TauCeti.Examples.SecondOrder
