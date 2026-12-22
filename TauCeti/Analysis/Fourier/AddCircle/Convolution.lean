/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Fourier.Monomial

/-!
# Fourier coefficients of circle convolutions

Convolution of an integrable scalar kernel and an integrable Banach-valued function
multiplies their Fourier coefficients. This identifies integral convolution operators
with their Fourier multipliers, including for data without a pointwise Fourier series.

## References

* Y. Katznelson, *An Introduction to Harmonic Analysis*, third edition,
  Cambridge University Press (2004), Chapter I, §1.
-/

public section

open MeasureTheory ContinuousLinearMap
open TauCeti
open scoped Convolution

namespace AddCircle

variable {T : ℝ} [Fact (0 < T)] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Fourier coefficients turn convolution with an integrable scalar kernel into
scalar multiplication, for integrable Banach-valued data. -/
theorem fourierCoeff_convolution {k : AddCircle T → ℂ} {f : AddCircle T → E}
    (hk : Integrable k haarAddCircle) (hf : Integrable f haarAddCircle) (n : ℤ) :
    fourierCoeff (k ⋆[lsmul ℂ ℂ, haarAddCircle] f) n =
      fourierCoeff k n • fourierCoeff f n := by
  have heq : (fun x ↦ fourier (-n) x • (k ⋆[lsmul ℂ ℂ, haarAddCircle] f) x) =
      (fun x ↦ fourier (-n) x * k x) ⋆[lsmul ℂ ℂ, haarAddCircle]
        (fun x ↦ fourier (-n) x • f x) := by
    ext x
    rw [convolution_def, convolution_def, ← integral_smul]
    apply integral_congr_ae
    filter_upwards with t
    simp only [lsmul_apply, smul_smul]
    rw [mul_right_comm (fourier (-n) t) (k t), ← fourier_apply_add, add_sub_cancel]
  rw [fourierCoeff, heq, integral_convolution (lsmul ℂ ℂ)
    (by simpa only [smul_eq_mul] using hk.fourier_smul (-n)) (hf.fourier_smul (-n))]
  rfl

end AddCircle
