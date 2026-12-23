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

Convolution along a continuous complex bilinear map pairs the Fourier coefficients of
its two integrable complex Banach-valued inputs. For a scalar kernel, this identifies
integral convolution operators with their Fourier multipliers, including for data
without a pointwise Fourier series.

## References

* Y. Katznelson, *An Introduction to Harmonic Analysis*, third edition,
  Cambridge University Press (2004), Chapter I, §1.
-/

public section

open MeasureTheory ContinuousLinearMap AddCircle
open TauCeti
open scoped Convolution

namespace MeasureTheory.Integrable

variable {T : ℝ} [Fact (0 < T)] {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- Fourier coefficients turn convolution of integrable complex Banach-valued data
along a continuous complex bilinear map into the same pairing of their coefficients. -/
theorem fourierCoeff_convolution {B : E →L[ℂ] F →L[ℂ] G}
    {k : AddCircle T → E} {f : AddCircle T → F}
    (hk : Integrable k haarAddCircle) (hf : Integrable f haarAddCircle) (n : ℤ) :
    AddCircle.fourierCoeff (k ⋆[B, haarAddCircle] f) n =
      B (AddCircle.fourierCoeff k n) (AddCircle.fourierCoeff f n) := by
  have heq : (fun x ↦ AddCircle.fourier (-n) x • (k ⋆[B, haarAddCircle] f) x) =
      (fun x ↦ AddCircle.fourier (-n) x • k x) ⋆[B, haarAddCircle]
        (fun x ↦ AddCircle.fourier (-n) x • f x) := by
    ext x
    rw [convolution_def, convolution_def, ← MeasureTheory.integral_smul]
    apply integral_congr_ae
    filter_upwards with t
    simp only [B.map_smul₂, (B _).map_smul, smul_smul]
    rw [← fourier_apply_add, add_sub_cancel]
  rw [AddCircle.fourierCoeff, heq,
    integral_convolution B (hk.fourier_smul (-n)) (hf.fourier_smul (-n))]
  simp only [AddCircle.fourierCoeff]

end MeasureTheory.Integrable
