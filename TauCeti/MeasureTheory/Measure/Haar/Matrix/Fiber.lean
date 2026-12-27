/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.FiberMeasure
public import TauCeti.MeasureTheory.Measure.Haar.Matrix.Complex

/-!
# Fiber measures of orthogonal projections on complex matrices

Fixing the coordinates along one part of an orthonormal basis leaves the other coordinates
free. Their Lebesgue measure gives a lower bound on the fiber measure. For Gram constraints
with a hermitian involution `J` and a frame `E`, use `D = J * E` to prescribe the products
`Eᴴ * J * Y` of the new columns `Y` with the frame.

## Provenance

Adapted from `New.leFibreMeasure_conjTranspose_mul_mul` in [ShortProof], grh-lean
(https://github.com/lsernau/grh-lean, commit 72fead1),
`grh/src/Lib/DiscreteSeries/Haar/GramFibre.lean`. We take the orthonormal columns directly.
-/

@[expose] public section

open MeasureTheory Fintype TauCeti

namespace Matrix

/-- For complementary orthonormal frames `D` and `R`, varying the coordinates along `R` with
Lebesgue measure gives a measure below the fiber measure of `Y ↦ Dᴴ * Y` at `M`. -/
theorem isLeFiberMeasure_conjTranspose_mul {ι a b n : Type*} [Fintype ι] [Fintype a] [Fintype b]
    [Fintype n] [DecidableEq a] [DecidableEq b] {D : Matrix ι a ℂ} {R : Matrix ι b ℂ}
    (hD : Dᴴ * D = 1) (hR : Rᴴ * R = 1) (hDR : Dᴴ * R = 0)
    (hc : card a + card b = card ι) (M : Matrix a n ℂ) :
    IsLeFiberMeasure volume volume (fun Y : Matrix ι n ℂ ↦ Dᴴ * Y) M
      (volume.map fun X : Matrix b n ℂ ↦ D * M + R * X) := by
  refine (measurePreserving_mul_add_mul hD hR hDR hc).isLeFiberMeasure
    (by fun_prop) (Measure.finiteAt_nhds volume _) (fun t ↦ .of_forall fun X ↦ ?_)
    (.of_forall fun X ↦ Continuous.continuousAt (by fun_prop))
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hD, hDR]
  rw [Matrix.one_mul, Matrix.zero_mul, add_zero]

end Matrix
