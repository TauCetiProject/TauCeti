/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Mellin–Barnes integrals with the kernel `Γ(s + b) π / sin(πs)`

On a vertical line `s = c + iy` that avoids the poles of both factors, `Γ(s + b)` decays like
`e^{-π|y|/2}` and `1 / sin(πs)` like `e^{-π|y|}`, up to a power of `1 + |y|`. The kernel
`Γ(s + b) π / sin(πs)` is therefore integrable against `e^{σy}` for `|σ| < 3π/2`, and the integral

`∫ Γ(s + b) π e^{-sw} / sin(πs) dy`,   `s = c + iy`,

converges absolutely and is holomorphic in `w` on the strip `|Im w| < 3π/2`. With `z = e^w` this is
a Mellin–Barnes integral in `z^{-s}` on the sector `|ph z| < 3π/2`.

## Main results

* `Complex.integrable_Gamma_add_mul_div_sin_mul_exp`: integrability of the kernel times `e^{σy}`.
* `Complex.integrable_Gamma_add_mul_cexp_div_sin`: absolute convergence of the integral.
* `Complex.differentiableOn_integral_Gamma_add_mul_cexp_div_sin`: its holomorphy in `w`.
-/

public section

open MeasureTheory Set
open scoped Real

namespace Complex

variable {b : ℂ} {c : ℝ}

/-- On a vertical line `Re s = c` avoiding the poles of `Γ(s + b)` and `1 / sin(πs)`, the kernel
`Γ(s + b) π / sin(πs)` multiplied by `e^{σy}`, `y = Im s`, is integrable for `|σ| < 3π/2`. -/
theorem integrable_Gamma_add_mul_div_sin_mul_exp (hb : ∀ n : ℕ, c + b.re ≠ -n)
    (hc : Real.sin (π * c) ≠ 0) {σ : ℝ} (hσ : |σ| < 3 * π / 2) :
    Integrable fun y : ℝ ↦
      Gamma (c + y * I + b) * (π / sin (π * (c + y * I))) * (Real.exp (σ * y) : ℝ) := by
  have hw (y : ℝ) : (c : ℂ) + y * I + b = c + b + y * I := by ring
  have hwre (n : ℕ) : (c + b : ℂ).re ≠ -n := by simpa using hb n
  have hre (y : ℝ) : ((π : ℂ) * (c + y * I)).re = π * c := by simp
  have him (y : ℝ) : ((π : ℂ) * (c + y * I)).im = π * y := by simp
  have hne (y : ℝ) : sin (π * (c + y * I)) ≠ 0 := fun h ↦ by
    have := abs_sin_re_mul_cosh_im_le_norm_sin (π * (c + y * I))
    rw [h, norm_zero, hre] at this
    exact (mul_pos (abs_pos.2 hc) (Real.cosh_pos _)).not_ge this
  obtain ⟨C, hC, hΓ⟩ := TauCeti.exists_norm_Gamma_add_I_le hwre
  set p := (c + b : ℂ).re - 1 / 2
  refine ((TauCeti.integrable_one_add_abs_rpow_mul_exp_neg_mul_abs p
    (sub_pos.2 hσ)).const_mul (C * (π * (2 / |Real.sin (π * c)|)))).mono' ?_
    (.of_forall fun y ↦ ?_)
  · simp only [hw]
    exact (((continuous_Gamma_add_mul_I hwre).mul
      (continuous_const.div (by fun_prop) hne)).mul (by fun_prop)).aestronglyMeasurable
  · have hs := norm_inv_sin_le (z := π * (c + y * I)) (by rwa [hre])
    rw [hre, him, abs_mul, abs_of_pos Real.pi_pos] at hs
    have he : Real.exp (σ * y) ≤ Real.exp (|σ| * |y|) := by
      rw [← abs_mul]
      exact Real.exp_le_exp.2 (le_abs_self _)
    rw [hw, norm_mul, norm_mul, norm_div, norm_real, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg (by positivity), div_eq_mul_inv, ← norm_inv]
    calc _ ≤ C * (1 + |y|) ^ p * Real.exp (-(π / 2) * |y|) *
          (π * (2 / |Real.sin (π * c)| * Real.exp (-(π * |y|)))) * Real.exp (|σ| * |y|) := by
          gcongr
          exact hΓ y
      _ = C * (π * (2 / |Real.sin (π * c)|)) * ((1 + |y|) ^ p *
          (Real.exp (-(π / 2) * |y|) * Real.exp (-(π * |y|)) * Real.exp (|σ| * |y|))) := by ring
      _ = _ := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf

/-- The kernel is integrable against real powers of `e^y`, as the holomorphy criterion for
parametric integrals of complex powers requires. -/
private theorem integrable_Gamma_add_mul_div_sin_mul_exp_rpow (hb : ∀ n : ℕ, c + b.re ≠ -n)
    (hc : Real.sin (π * c) ≠ 0) {σ : ℝ} (hσ : |σ| < 3 * π / 2) :
    Integrable fun y : ℝ ↦
      Gamma (c + y * I + b) * (π / sin (π * (c + y * I))) * (Real.exp y ^ σ : ℝ) := by
  simpa only [← Real.exp_mul, mul_comm σ] using integrable_Gamma_add_mul_div_sin_mul_exp hb hc hσ

/-- The Mellin–Barnes integrand is `e^{-cw}` times the kernel times a complex power of `e^y`. -/
private theorem Gamma_add_mul_cexp_div_sin_eq (b : ℂ) (c : ℝ) (w : ℂ) (y : ℝ) :
    Gamma (c + y * I + b) * (π * cexp (-((c + y * I) * w))) / sin (π * (c + y * I)) =
      cexp (-(c * w)) * (Gamma (c + y * I + b) * (π / sin (π * (c + y * I))) *
        (Real.exp y : ℂ) ^ (-(I * w))) := by
  have he : -((c + y * I) * w) = -(c * w) + y * -(I * w) := by ring
  rw [he, Complex.exp_add, TauCeti.ofReal_exp_cpow]
  ring

/-- On a vertical line `Re s = c` avoiding the poles of `Γ(s + b)` and `1 / sin(πs)`, the
Mellin–Barnes integrand `Γ(s + b) π e^{-sw} / sin(πs)` is integrable for `|Im w| < 3π/2`. -/
theorem integrable_Gamma_add_mul_cexp_div_sin (hb : ∀ n : ℕ, c + b.re ≠ -n)
    (hc : Real.sin (π * c) ≠ 0) {w : ℂ} (hw : |w.im| < 3 * π / 2) :
    Integrable fun y : ℝ ↦
      Gamma (c + y * I + b) * (π * cexp (-((c + y * I) * w))) / sin (π * (c + y * I)) := by
  obtain ⟨θ, hwθ, hθ⟩ := exists_between hw
  have hθ0 : 0 < θ := (abs_nonneg _).trans_lt hwθ
  rw [← abs_of_pos hθ0] at hθ
  simp only [Gamma_add_mul_cexp_div_sin_eq]
  refine (TauCeti.integrable_mul_cpow_of_re_mem_Icc Real.exp_pos (neg_lt_self hθ0)
    (integrable_Gamma_add_mul_div_sin_mul_exp_rpow hb hc (by rwa [abs_neg]))
    (integrable_Gamma_add_mul_div_sin_mul_exp_rpow hb hc hθ) ?_).const_mul _
  simpa using abs_le.1 hwθ.le

/-- On a vertical line `Re s = c` avoiding the poles of `Γ(s + b)` and `1 / sin(πs)`, the
Mellin–Barnes integral of `Γ(s + b) π e^{-sw} / sin(πs)` is holomorphic in `w` on the strip
`|Im w| < 3π/2`. -/
theorem differentiableOn_integral_Gamma_add_mul_cexp_div_sin (hb : ∀ n : ℕ, c + b.re ≠ -n)
    (hc : Real.sin (π * c) ≠ 0) :
    DifferentiableOn ℂ (fun w ↦ ∫ y : ℝ,
      Gamma (c + y * I + b) * (π * cexp (-((c + y * I) * w))) / sin (π * (c + y * I)))
      {w | |w.im| < 3 * π / 2} := by
  intro v (hv : |v.im| < 3 * π / 2)
  -- holomorphy on a slightly smaller strip around `v`
  obtain ⟨θ, hvθ, hθ⟩ := exists_between hv
  rw [← abs_of_pos ((abs_nonneg _).trans_lt hvθ)] at hθ
  simp only [Gamma_add_mul_cexp_div_sin_eq, integral_const_mul]
  have h := TauCeti.differentiableOn_integral_mul_cpow_of_integrable Real.exp_pos
    (integrable_Gamma_add_mul_div_sin_mul_exp_rpow hb hc (by rwa [abs_neg]))
    (integrable_Gamma_add_mul_div_sin_mul_exp_rpow hb hc hθ)
  have hmem : -(I * v) ∈ re ⁻¹' Ioo (-θ) θ := by simpa using abs_lt.1 hvθ
  refine DifferentiableAt.differentiableWithinAt (.mul (by fun_prop) ?_)
  exact (h.differentiableAt ((isOpen_Ioo.preimage continuous_re).mem_nhds hmem)).comp v
    (f := fun v ↦ -(I * v)) (by fun_prop)

end Complex
