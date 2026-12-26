/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.ODE.DiracSystem.Constant

/-!
# The Weyl function of a constant potential

For a constant potential `q = c` and `Im z > 0`, put `κ = √(|c|² - z²)` with the principal square
root, so `Re κ > 0`. The solution of the Dirac system with initial value
`((z + Im c) / (Re c + κ), 1)` is that vector times `e^{-tκ}`, which is square-integrable on
`(0, ∞)`. Hence the Weyl function is `m(z) = (z + Im c) / (Re c + √(|c|² - z²))`
(`TauCeti.diracWeylFunction_const`).
-/

public section

open Complex MeasureTheory Set
open scoped Matrix

namespace TauCeti

variable {c z : ℂ}

/-- For `κ ≠ 0` with `κ² = |c|² - z²` and `Re c + κ ≠ 0`, the solution of the Dirac system with
potential `c` and initial value `((z + Im c) / (Re c + κ), 1)` is that vector times `e^{-sκ}`. -/
private theorem diracFundamentalMatrix_const_mulVec {κ : ℂ} (hκ0 : κ ≠ 0)
    (hκ2 : κ ^ 2 = (‖c‖ : ℂ) ^ 2 - z ^ 2) (hcκ : (c.re : ℂ) + κ ≠ 0) (s : ℝ) :
    diracFundamentalMatrix (fun _ ↦ c) s z *ᵥ ![(z + c.im) / (c.re + κ), 1] =
      ![(z + c.im) / (c.re + κ) * exp (-(s * κ)), exp (-(s * κ))] := by
  have hw : (z + c.im) / (c.re + κ) * (c.re + κ) = z + c.im := div_mul_cancel₀ _ hcκ
  have hn : (‖c‖ : ℂ) ^ 2 - (c.re : ℂ) ^ 2 = (c.im : ℂ) ^ 2 := mod_cast sq_norm_sub_sq_re c
  have hw' : (z - c.im) * ((z + c.im) / (c.re + κ)) = c.re - κ := by
    rw [mul_div_assoc', div_eq_iff hcκ]
    linear_combination hκ2 + hn
  generalize (z + c.im) / (c.re + κ) = w at *
  have hS : sinh (s * κ) / κ * κ = sinh (s * κ) := div_mul_cancel₀ _ hκ0
  have hE := cosh_sub_sinh (s * κ)
  rw [Matrix.mulVec_fin_two, diracFundamentalMatrix_const c z hκ0 hκ2, diracCoeff_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue, zero_ne_one, one_ne_zero, ite_true, ite_false, smul_eq_mul]
  congr 1
  · linear_combination sinh (s * κ) / κ * hw - w * hS + w * hE
  · congr 1
    linear_combination sinh (s * κ) / κ * hw' - hS + hE

/-- **The Weyl function of a constant potential.** For a constant potential `q = c` and
`Im z > 0`, `m(z) = (z + Im c) / (Re c + √(|c|² - z²))` with the principal square root. -/
theorem diracWeylFunction_const (c : ℂ) (hz : 0 < z.im) :
    diracWeylFunction (fun _ ↦ c) z =
      (z + c.im) / (c.re + Complex.sqrt ((‖c‖ : ℂ) ^ 2 - z ^ 2)) := by
  set κ : ℂ := Complex.sqrt ((‖c‖ : ℂ) ^ 2 - z ^ 2)
  have hκre : 0 < κ.re :=
    (sqrt_re_pos_iff _).2 (ofReal_sq_sub_sq_mem_slitPlane_iff.2 (.inl hz.ne'))
  have hκ0 : κ ≠ 0 := fun h ↦ by simp [h] at hκre
  have hκ2 : κ ^ 2 = (‖c‖ : ℂ) ^ 2 - z ^ 2 := sq_sqrt _
  -- `(Re c + κ) (Re c - κ) = (z - Im c) (z + Im c) ≠ 0`.
  have hcκ : (c.re : ℂ) + κ ≠ 0 := fun h ↦ by
    have hn : (‖c‖ : ℂ) ^ 2 - (c.re : ℂ) ^ 2 = (c.im : ℂ) ^ 2 := mod_cast sq_norm_sub_sq_re c
    have h0 : (z - c.im) * (z + c.im) = 0 := by
      linear_combination (c.re - κ) * h + hκ2 + hn
    rcases mul_eq_zero.1 h0 with h | h <;> exact hz.ne' (by simpa using congrArg im h)
  refine ((integrableOn_norm_sq_diracFundamentalMatrix_mulVec_iff
    (locallyIntegrableOn_const _) hz).1 ?_).symm
  have h := (exp_neg_integrableOn_Ioi 0 (mul_pos two_pos hκre)).const_mul
    (‖(z + c.im) / (c.re + κ)‖ ^ 2 + 1)
  refine h.congr (.of_forall fun s ↦ ?_)
  dsimp only
  rw [diracFundamentalMatrix_const_mulVec hκ0 hκ2 hcκ]
  have he : ‖exp (-(s * κ))‖ ^ 2 = Real.exp (-(2 * κ.re) * s) := by
    rw [norm_exp, ← Real.exp_natCast_mul, neg_re, re_ofReal_mul]
    congr 1
    push_cast
    ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, mul_pow, he]
  ring

end TauCeti
