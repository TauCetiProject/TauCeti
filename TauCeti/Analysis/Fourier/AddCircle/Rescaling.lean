/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Changing the period of the circle

The rescaling `AddCircle.equivAddCircle T T'`, which sends the class of `t` to the class of
`t * (T⁻¹ * T')`, carries the Fourier modes of `AddCircle T'` to those of `AddCircle T` with the
same index and preserves the normalized Haar measures. Hence a trigonometric polynomial has the
same `Lᵖ` seminorm on circles of all positive periods, and estimates proved for `ℝ / ℤ` hold for
every period with the same constant.

## Main results

* `AddCircle.fourier_equivAddCircle`: the mode `fourier n` is invariant under rescaling.
* `AddCircle.measurePreserving_equivAddCircle`: rescaling preserves normalized Haar measure.
-/

public section

open MeasureTheory

namespace AddCircle

/-- The Fourier modes are invariant under a change of period: `fourier n` on `AddCircle T'` pulls
back along the rescaling `AddCircle T ≃+ AddCircle T'` to `fourier n` on `AddCircle T`. -/
theorem fourier_equivAddCircle {T T' : ℝ} (hT : T ≠ 0) (hT' : T' ≠ 0) (n : ℤ) (x : AddCircle T) :
    fourier n (equivAddCircle T T' hT hT' x) = fourier n x := by
  induction x using QuotientAddGroup.induction_on with | H t => ?_
  rw [equivAddCircle_apply_mk, fourier_coe_apply, fourier_coe_apply]
  congr 1
  have hT₁ : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT
  have hT₂ : (T' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT'
  push_cast
  field_simp

variable {T T' : ℝ} [hT : Fact (0 < T)] [hT' : Fact (0 < T')]

/-- Rescaling a circle to another positive period preserves the normalized Haar measures. -/
theorem measurePreserving_equivAddCircle :
    MeasurePreserving (equivAddCircle T T' hT.out.ne' hT'.out.ne')
      haarAddCircle haarAddCircle :=
  (equivAddCircle T T' hT.out.ne' hT'.out.ne').toAddMonoidHom.measurePreserving
    (continuous_equivAddCircle T T' hT.out.ne' hT'.out.ne')
    (equivAddCircle T T' hT.out.ne' hT'.out.ne').surjective (by simp only [measure_univ])

end AddCircle
