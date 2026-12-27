/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-! # Moments of dyadically rescaled Schwartz kernels -/

@[expose] public section
noncomputable section

open scoped FourierTransform SchwartzMap
open MeasureTheory Real

namespace TauCeti.RieszCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Inverse Fourier kernel for the rescaled multiplier on a dyadic shell. -/
def dyadicPiece (α : ℝ) (k : 𝓢(E, ℂ)) (n : ℕ) : 𝓢(E, ℂ) :=
  (((2 : ℝ) ^ n) ^ (-α) : ℝ) •
    (𝓕⁻ (k.dilate (show (2 : ℝ) ^ n ≠ 0 from by positivity)))

/-- Scaling back a shell recovers its frequency multiplier. -/
theorem fourier_dyadicPiece (α : ℝ) (k : 𝓢(E, ℂ)) (n : ℕ) (ξ : E) :
    𝓕 (dyadicPiece α k n : E → ℂ) ξ = (((2 : ℝ) ^ n) ^ (-α) : ℝ) • k (((2 : ℝ) ^ n) • ξ) := by
  rw [← SchwartzMap.fourier_coe, dyadicPiece, FourierTransform.fourier_smul,
    FourierInvPair.fourier_fourierInv_eq, smul_apply, SchwartzMap.dilate_apply]

/-- Scaling law for the totalized integral, valid for all real orders. If the integrand
is not integrable the integral is zero by convention. For genuine finite moments see
`summable_moment_dyadicPiece`. -/
theorem integral_moment_dyadicPiece (α β : ℝ) (k : 𝓢(E, ℂ)) (n : ℕ) :
    (∫ x, ‖x‖ ^ β * ‖dyadicPiece α k n x‖) =
      ((2 : ℝ) ^ (β - α)) ^ n * ∫ x, ‖x‖ ^ β * ‖𝓕⁻ k x‖ := by
  have hd : 0 < (2 : ℝ) ^ n := by positivity
  simp only [dyadicPiece, smul_apply, norm_smul, Real.norm_of_nonneg
    (Real.rpow_nonneg hd.le (-α)), SchwartzMap.fourierInv_coe, SchwartzMap.coe_dilate]
  simp_rw [mul_left_comm (‖_‖ ^ β) (((2 : ℝ) ^ n) ^ (-α))]
  rw [integral_const_mul, integral_norm_rpow_mul_norm_fourierInv_comp_smul _ _ hd.ne',
    abs_of_pos hd, ← mul_assoc, ← Real.rpow_add hd,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (n : ℝ) * (-α + β) = (β - α) * (n : ℝ) by ring,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]

/-- For `0 ≤ β < α` every absolute β-moment is finite and their series converges.
The integrability assertion rules out a zero from totalization. -/
theorem summable_moment_dyadicPiece {α β : ℝ} (hβ : 0 ≤ β) (h : β < α) (k : 𝓢(E, ℂ)) :
    (∀ n, Integrable (fun x ↦ ‖x‖ ^ β * ‖dyadicPiece α k n x‖)) ∧
    Summable fun n ↦ ∫ x, ‖x‖ ^ β * ‖dyadicPiece α k n x‖ := by
  refine ⟨fun n ↦ (dyadicPiece α k n).integrable_norm_rpow_mul_norm hβ, ?_⟩
  simp_rw [integral_moment_dyadicPiece]
  exact (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr h))).mul_right _

end TauCeti.RieszCutoff
