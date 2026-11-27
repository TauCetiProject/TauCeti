/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic

/-!
# Checks for Hardy spaces of the upper half-plane

The function `F(z) = 1 / (z + i)` is in `H²(ℂ₊)` (`memUpperHalfPlaneHardy_two_inv_add_I`). On the
line `Im z = y > 0`, `|F(x + iy)|² = 1 / (x² + (y + 1)²)` is `π / (y + 1)` times the Poisson
kernel `P((y + 1) i, x)`, so `∫ |F(x + iy)|² dx = π / (y + 1)`
(`eLpNorm_inv_add_I_add_mul_I`), and the supremum over `y > 0` is `‖F‖² = π`
(`upperHalfPlaneHardyNorm_two_inv_add_I_sq`).

The product of `F` with itself has boundary integral `∫ dx / (x + i)² = 0`
(`integral_inv_ofReal_add_I_sq`), as the product law for `H²(ℂ₊)` requires: `-1 / (x + i)` is a
primitive tending to `0` at both ends.
-/

public section

noncomputable section

namespace TauCeti.Examples.Hardy

open Complex Filter MeasureTheory Set Topology
open scoped Real ENNReal
open _root_.UpperHalfPlane (upperHalfPlaneSet)

/-- `z ↦ 1 / (z + i)` is holomorphic on the upper half-plane. -/
theorem differentiableOn_inv_add_I :
    DifferentiableOn ℂ (fun z : ℂ ↦ (z + I)⁻¹) upperHalfPlaneSet := by
  refine (differentiableOn_id.add_const I).inv fun z hz ↦ ?_
  intro h
  have := congrArg im h
  simp only [id, add_im, I_im, zero_im] at this
  have hz' : 0 < z.im := hz
  linarith

/-- On the line `Im z = y`, `|1 / (x + iy + i)|² = (π / (y + 1)) P((y + 1) i, x)`. -/
private theorem enorm_inv_add_I_rpow_two {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ‖((x : ℂ) + y * I + I)⁻¹‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (π / (y + 1) * upperHalfPlanePoissonKernel (x + ((y + 1 : ℝ) : ℂ) * I) 0) := by
  have hw : normSq ((x : ℂ) + y * I + I) = x ^ 2 + (y + 1) ^ 2 := by
    simp [normSq_apply]
    ring
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) two_pos.le, Real.rpow_two,
    norm_inv, inv_pow, Complex.sq_norm, hw, upperHalfPlanePoissonKernel_add_mul_I_eq]
  congr 1
  field_simp
  ring

/-- **The `L²` norm of `1 / (z + i)` on a horizontal line**: for `y > 0`,
`‖1 / (· + iy + i)‖_{L²(ℝ)} = √(π / (y + 1))`. -/
theorem eLpNorm_inv_add_I_add_mul_I {y : ℝ} (hy : 0 < y) :
    eLpNorm (fun x : ℝ ↦ ((x : ℂ) + y * I + I)⁻¹) 2 = ENNReal.ofReal √(π / (y + 1)) := by
  have hb : 0 < y + 1 := by linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (by fun_prop)]
  simp only [ENNReal.toReal_ofNat]
  simp_rw [enorm_inv_add_I_rpow_two hy]
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_upperHalfPlanePoissonKernel_add_mul_I (y + 1) 0).const_mul _)
      (Eventually.of_forall fun x ↦ mul_nonneg (div_pos Real.pi_pos hb).le
        (upperHalfPlanePoissonKernel_nonneg (z := x + ((y + 1 : ℝ) : ℂ) * I)
          (by simpa using hb.le) 0)),
    integral_const_mul, integral_upperHalfPlanePoissonKernel_add_mul_I hb, mul_one,
    ENNReal.ofReal_rpow_of_nonneg (div_pos Real.pi_pos hb).le (by norm_num),
    Real.sqrt_eq_rpow, one_div]

/-- **`‖1 / (z + i)‖_{H²} = √π`**. -/
theorem upperHalfPlaneHardyNorm_two_inv_add_I :
    upperHalfPlaneHardyNorm 2 (fun z : ℂ ↦ (z + I)⁻¹) = ENNReal.ofReal √π := by
  refine le_antisymm (upperHalfPlaneHardyNorm_le_iff.2 fun y hy ↦ ?_) ?_
  · rw [eLpNorm_inv_add_I_add_mul_I hy]
    gcongr
    exact div_le_self Real.pi_pos.le (by linarith)
  · have hc : ContinuousAt (fun y : ℝ ↦ ENNReal.ofReal √(π / (y + 1))) 0 :=
      ENNReal.continuous_ofReal.continuousAt.comp (f := fun y : ℝ ↦ √(π / (y + 1)))
        (by fun_prop (disch := norm_num))
    have hlim : Tendsto (fun y : ℝ ↦ ENNReal.ofReal √(π / (y + 1))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal √π)) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
    rw [← eLpNorm_inv_add_I_add_mul_I hy]
    exact eLpNorm_le_upperHalfPlaneHardyNorm (F := fun z : ℂ ↦ (z + I)⁻¹) 2 hy

/-- **`‖1 / (z + i)‖²_{H²} = π`**, the value in the roadmap's Check. -/
theorem upperHalfPlaneHardyNorm_two_inv_add_I_sq :
    upperHalfPlaneHardyNorm 2 (fun z : ℂ ↦ (z + I)⁻¹) ^ 2 = ENNReal.ofReal π := by
  rw [upperHalfPlaneHardyNorm_two_inv_add_I, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt Real.pi_pos.le]

/-- **`1 / (z + i)` is in `H²(ℂ₊)`**. -/
theorem memUpperHalfPlaneHardy_two_inv_add_I :
    MemUpperHalfPlaneHardy 2 (fun z : ℂ ↦ (z + I)⁻¹) :=
  (memUpperHalfPlaneHardy_iff _ _).2 ⟨differentiableOn_inv_add_I, by
    rw [upperHalfPlaneHardyNorm_two_inv_add_I]
    exact ENNReal.ofReal_lt_top⟩

/-- `x + i ≠ 0` for real `x`. -/
private theorem ofReal_add_I_ne_zero (x : ℝ) : (x : ℂ) + I ≠ 0 := fun h ↦ by
  simpa using congrArg im h

/-- **`∫ dx / (x + i)² = 0`**: the boundary integral of the square of `1 / (z + i) ∈ H²(ℂ₊)`
vanishes, as the product law requires. -/
theorem integral_inv_ofReal_add_I_sq : ∫ x : ℝ, (((x : ℂ) + I) ^ 2)⁻¹ = 0 := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ -((x : ℂ) + I)⁻¹) ((((x : ℂ) + I) ^ 2)⁻¹) x :=
    fun x ↦ by
    have h := ((hasDerivAt_id (x : ℂ)).add_const I).inv (ofReal_add_I_ne_zero x)
    convert (h.comp_ofReal (z := x)).neg using 1
    · ext; simp
    · simp [neg_div]
  have hnorm : ∀ x : ℝ, ‖(((x : ℂ) + I) ^ 2)⁻¹‖ = (1 + x ^ 2)⁻¹ := fun x ↦ by
    rw [norm_inv, norm_pow, Complex.sq_norm, normSq_apply]
    simp
    ring_nf
  have hint : Integrable fun x : ℝ ↦ (((x : ℂ) + I) ^ 2)⁻¹ := by
    refine integrable_inv_one_add_sq.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [hnorm]
  have hlim : ∀ l : Filter ℝ, Tendsto (fun x : ℝ ↦ |x|) l atTop →
      Tendsto (fun x : ℝ ↦ -((x : ℂ) + I)⁻¹) l (𝓝 0) := fun l hl ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_neg, norm_inv]
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun x ↦ ?_) hl)
    simpa using Complex.abs_re_le_norm ((x : ℂ) + I)
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint (hlim _ tendsto_abs_atBot_atTop)
    (hlim _ tendsto_abs_atTop_atTop)]
  simp

end TauCeti.Examples.Hardy
