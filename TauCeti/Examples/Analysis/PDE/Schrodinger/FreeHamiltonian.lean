/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.PDE.Schrodinger.FreeHamiltonian.FormDomain
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# A check for the form of the free Hamiltonian

For the Gaussian `u = exp (-π x²)` on the line and the mass `m = 1/2`, for which `H₀ = -d²/dx²`, the
form takes the value `‖H₀ ^ (1/2) u‖² = ‖u'‖² = π / √2`. The integral `∫ ξ² ‖𝓕 u ξ‖² dξ` without the
factor `4π²` would be `1 / (4π √2)`.
-/

public section

noncomputable section

open MeasureTheory Set TemperedDistribution
open scoped FourierTransform SchwartzMap

namespace TauCeti.Examples.FreeHamiltonian

/-- The Gaussian `exp (-π x²)` as a Schwartz function on the line. -/
def gaussian : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (b := Real.pi) (by simpa using Real.pi_pos)

private theorem fourier_gaussian : 𝓕 gaussian = gaussian := SchwartzMap.fourier_gaussian_pi

private theorem norm_gaussian_sq (x : ℝ) :
    ‖gaussian x‖ ^ 2 = Real.exp (-(2 * Real.pi) * |x| ^ (2 : ℝ)) := by
  rw [gaussian, SchwartzMap.norm_gaussian_apply_sq]
  simp

private theorem integral_sq_mul_gaussian :
    ∫ x : ℝ, 4 * Real.pi ^ 2 * |x| ^ (2 : ℝ) * Real.exp (-(2 * Real.pi) * |x| ^ (2 : ℝ)) =
      Real.pi / √2 := by
  have hΓ : Real.Gamma (((2 : ℝ) + 1) / 2) = √Real.pi / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hpow : (2 * Real.pi) ^ (-((2 : ℝ) + 1) / 2) = (2 * Real.pi * (√2 * √Real.pi))⁻¹ := by
    rw [show -((2 : ℝ) + 1) / 2 = -(1 + 1 / 2) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul zero_le_two]
  rw [integral_comp_abs (f := fun x : ℝ ↦
    4 * Real.pi ^ 2 * x ^ (2 : ℝ) * Real.exp (-(2 * Real.pi) * x ^ (2 : ℝ)))]
  simp_rw [mul_assoc (4 * Real.pi ^ 2)]
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num) (by positivity),
    hΓ, hpow]
  field_simp
  norm_num

/-- The Gaussian lies in the domain of the square root of the free Hamiltonian. -/
theorem gaussian_mem_domain : gaussian.toLp 2 volume ∈
    ((freeHamiltonian ℂ (1 / 2)).sqrtPosPart (isSelfAdjoint_freeHamiltonian (E := ℝ) _)).domain :=
  IsSelfAdjoint.domain_le_sqrtPosPart_domain _
    (LinearPMap.mem_domain_of_mem_graph (toLp_mem_graph_freeHamiltonian gaussian))

/-- For the Gaussian `u = exp (-π x²)` and `m = 1/2`, `‖H₀ ^ (1/2) u‖² = π / √2`. -/
theorem norm_sq_sqrtPosPart_gaussian :
    ‖(freeHamiltonian ℂ (1 / 2)).sqrtPosPart (isSelfAdjoint_freeHamiltonian (E := ℝ) _)
      ⟨gaussian.toLp 2 volume, gaussian_mem_domain⟩‖ ^ 2 = Real.pi / √2 := by
  have h : 𝓕 (gaussian.toLp 2 volume) = gaussian.toLp 2 volume := by
    rw [SchwartzMap.toLp_fourier_eq, fourier_gaussian]
  rw [norm_sq_sqrtPosPart_freeHamiltonian (by norm_num), ← integral_sq_mul_gaussian]
  refine integral_congr_ae ?_
  filter_upwards [gaussian.coeFn_toLp two_ne_zero volume] with x hx
  rw [h, hx, norm_gaussian_sq, Real.norm_eq_abs, Real.rpow_two]
  norm_num

end TauCeti.Examples.FreeHamiltonian
