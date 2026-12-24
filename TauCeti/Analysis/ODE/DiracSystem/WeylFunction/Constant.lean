/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.ODE.DiracSystem.Constant

/-!
# The Weyl function of a real constant potential

For a real constant potential `q = c` and `Im z > 0`, put `κ = √(c² - z²)` with the principal
square root, so `Re κ > 0`. The solution of the Dirac system with initial value `(z / (c + κ), 1)`
is that vector times `e^{-tκ}`, which is square-integrable on `(0, ∞)`. Hence the Weyl function is
`m(z) = z / (c + √(c² - z²))` (`TauCeti.diracWeylFunction_ofReal_const`).
-/

public section

open Complex MeasureTheory Set
open scoped Matrix

namespace TauCeti

variable {z : ℂ}

/-- For `κ ≠ 0` with `κ² = c² - z²` and `c + κ ≠ 0`, the solution of the Dirac system with potential
`c` and initial value `(z / (c + κ), 1)` is that vector times `e^{-sκ}`. -/
private theorem diracFundamentalMatrix_ofReal_const_mulVec {c : ℝ} {κ : ℂ} (hκ0 : κ ≠ 0)
    (hκ2 : κ ^ 2 = (c : ℂ) ^ 2 - z ^ 2) (hcκ : (c : ℂ) + κ ≠ 0) (s : ℝ) :
    diracFundamentalMatrix (fun _ ↦ (c : ℂ)) s z *ᵥ ![z / (c + κ), 1] =
      ![z / (c + κ) * exp (-(s * κ)), exp (-(s * κ))] := by
  have hzz : z / (c + κ) * z = c - κ := by
    rw [div_mul_eq_mul_div, div_eq_iff hcκ]
    linear_combination hκ2
  have hentry (M : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) :
      M *ᵥ ![w, 1] = ![M 0 0 * w + M 0 1, M 1 0 * w + M 1 1] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  have h0 : (cosh (s * κ) + sinh (s * κ) / κ * c) * (z / (c + κ)) + -(sinh (s * κ) / κ * z) =
      z / (c + κ) * (cosh (s * κ) - sinh (s * κ)) := by
    field_simp
    ring
  have h1 : sinh (s * κ) / κ * z * (z / (c + κ)) + (cosh (s * κ) - sinh (s * κ) / κ * c) =
      cosh (s * κ) - sinh (s * κ) := calc
    _ = sinh (s * κ) / κ * (z / (c + κ) * z) + (cosh (s * κ) - sinh (s * κ) / κ * c) := by ring
    _ = cosh (s * κ) - sinh (s * κ) := by
      rw [hzz]
      field_simp
      ring
  rw [hentry, diracFundamentalMatrix_ofReal_const_apply_zero_zero hκ0 hκ2,
    diracFundamentalMatrix_ofReal_const_apply_zero_one hκ0 hκ2,
    diracFundamentalMatrix_ofReal_const_apply_one_zero hκ0 hκ2,
    diracFundamentalMatrix_ofReal_const_apply_one_one hκ0 hκ2, h0, h1, cosh_sub_sinh]

/-- **The Weyl function of a real constant potential.** For a real constant potential
`q = c` and `Im z > 0`, `m(z) = z / (c + √(c² - z²))` with the principal square root. -/
theorem diracWeylFunction_ofReal_const (c : ℝ) (hz : 0 < z.im) :
    diracWeylFunction (fun _ ↦ (c : ℂ)) z = z / (c + Complex.sqrt ((c : ℂ) ^ 2 - z ^ 2)) := by
  set κ : ℂ := Complex.sqrt ((c : ℂ) ^ 2 - z ^ 2)
  have hκre : 0 < κ.re := (sqrt_re_pos_iff _).2 (ofReal_sq_sub_sq_mem_slitPlane c hz.ne')
  have hκ0 : κ ≠ 0 := fun h ↦ by simp [h] at hκre
  have hκ2 : κ ^ 2 = (c : ℂ) ^ 2 - z ^ 2 := sq_sqrt _
  -- `(c + κ) (c - κ) = z² ≠ 0`.
  have hcκ : (c : ℂ) + κ ≠ 0 := fun h ↦ by
    have hz2 : z ^ 2 = 0 := by linear_combination (c - κ) * h + hκ2
    exact hz.ne' (by simp [pow_eq_zero_iff two_ne_zero |>.1 hz2])
  refine ((integrableOn_norm_sq_diracFundamentalMatrix_mulVec_iff
    (locallyIntegrableOn_const _) hz).1 ?_).symm
  have h := (exp_neg_integrableOn_Ioi 0 (mul_pos two_pos hκre)).const_mul
    (‖z / (c + κ)‖ ^ 2 + 1)
  refine h.congr (.of_forall fun s ↦ ?_)
  dsimp only
  rw [diracFundamentalMatrix_ofReal_const_mulVec hκ0 hκ2 hcκ]
  have he : ‖exp (-(s * κ))‖ ^ 2 = Real.exp (-(2 * κ.re) * s) := by
    rw [norm_exp, ← Real.exp_natCast_mul, neg_re, re_ofReal_mul]
    congr 1
    push_cast
    ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, mul_pow, he]
  ring

end TauCeti
