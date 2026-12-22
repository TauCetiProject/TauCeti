/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.Function.Lp.CountBasis

/-!
# `L²` of a finite set with counting measure

For a finite type `ι` with counting measure, `L²(ι)` is the Euclidean space `𝕜^ι`: a class is
determined by its values, and `MeasureTheory.L2.countEuclideanEquiv` is the linear isometric
equivalence `f ↦ (f i)_i`. It sends the point masses `MeasureTheory.L2.countHilbertBasis` to the
standard basis vectors (`MeasureTheory.L2.countEuclideanEquiv_countHilbertBasis`).
-/

public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory.L2

variable {ι : Type*} (𝕜 : Type*) [RCLike 𝕜] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι]

variable (ι) in
/-- **`L²` of a finite set is Euclidean space.** For counting measure on a finite type `ι`, the
map `f ↦ (f i)_i` is a linear isometric equivalence from `L²(ι)` onto `EuclideanSpace 𝕜 ι`. -/
def countEuclideanEquiv : Lp 𝕜 2 (Measure.count : Measure ι) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι :=
  (countHilbertBasis 𝕜 ι).toOrthonormalBasis.repr

variable {𝕜}

@[simp]
theorem countEuclideanEquiv_apply (f : Lp 𝕜 2 (Measure.count : Measure ι)) (i : ι) :
    countEuclideanEquiv ι 𝕜 f i = f i := by
  rw [countEuclideanEquiv, OrthonormalBasis.repr_apply_apply, HilbertBasis.coe_toOrthonormalBasis,
    inner_countHilbertBasis_left]

@[simp]
theorem countEuclideanEquiv_symm_apply (v : EuclideanSpace 𝕜 ι) (i : ι) :
    (countEuclideanEquiv ι 𝕜).symm v i = v i := by
  rw [← countEuclideanEquiv_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The point mass at `i` is the `i`-th standard basis vector. -/
@[simp]
theorem countEuclideanEquiv_countHilbertBasis [DecidableEq ι] (i : ι) :
    countEuclideanEquiv ι 𝕜 (countHilbertBasis 𝕜 ι i) = EuclideanSpace.single i 1 := by
  rw [countEuclideanEquiv, ← HilbertBasis.coe_toOrthonormalBasis, OrthonormalBasis.repr_self]

end MeasureTheory.L2
