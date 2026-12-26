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

* `AddCircle.toCircle_equivAddCircle`: the canonical map to the unit circle is invariant under
  rescaling.
* `AddCircle.fourier_equivAddCircle`: the mode `fourier n` is invariant under rescaling.
* `AddCircle.measurePreserving_equivAddCircle`: rescaling preserves normalized Haar measure.
-/

public section

open MeasureTheory

namespace AddCircle

/-- The canonical map to the unit circle is invariant under a change of period. -/
@[simp]
theorem toCircle_equivAddCircle {T T' : ℝ} (hT : T ≠ 0) (hT' : T' ≠ 0) (x : AddCircle T) :
    toCircle (equivAddCircle T T' hT hT' x) = toCircle x := by
  induction x using QuotientAddGroup.induction_on with | H t => ?_
  rw [equivAddCircle_apply_mk, toCircle_apply_mk, toCircle_apply_mk]
  congr 1
  field_simp

/-- The canonical map to the unit circle is invariant under a change of period, at an integer
multiple. This is `AddCircle.fourier_equivAddCircle` in the form to which `simp` brings it. -/
@[simp]
theorem toCircle_zsmul_equivAddCircle {T T' : ℝ} (hT : T ≠ 0) (hT' : T' ≠ 0) (n : ℤ)
    (x : AddCircle T) :
    toCircle (n • equivAddCircle T T' hT hT' x) = toCircle (n • x) := by
  rw [← map_zsmul, toCircle_equivAddCircle]

/-- The Fourier modes are invariant under a change of period: `fourier n` on `AddCircle T'` pulls
back along the rescaling `AddCircle T ≃+ AddCircle T'` to `fourier n` on `AddCircle T`. This is not
a `simp` lemma, since `AddCircle.fourier_apply` rewrites its left-hand side; `simp` proves it with
`AddCircle.toCircle_zsmul_equivAddCircle`. -/
theorem fourier_equivAddCircle {T T' : ℝ} (hT : T ≠ 0) (hT' : T' ≠ 0) (n : ℤ) (x : AddCircle T) :
    fourier n (equivAddCircle T T' hT hT' x) = fourier n x := by
  simp

variable {T T' : ℝ} [hT : Fact (0 < T)] [hT' : Fact (0 < T')]

/-- Rescaling a circle to another positive period preserves the normalized Haar measures. -/
theorem measurePreserving_equivAddCircle :
    MeasurePreserving (equivAddCircle T T' hT.out.ne' hT'.out.ne')
      haarAddCircle haarAddCircle :=
  (equivAddCircle T T' hT.out.ne' hT'.out.ne').toAddMonoidHom.measurePreserving
    (continuous_equivAddCircle T T' hT.out.ne' hT'.out.ne')
    (equivAddCircle T T' hT.out.ne' hT'.out.ne').surjective (by simp only [measure_univ])

end AddCircle
