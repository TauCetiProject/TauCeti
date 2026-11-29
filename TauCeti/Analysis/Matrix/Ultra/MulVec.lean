/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Data.Matrix.Mul

/-!
# Matrix-vector estimates over ultrametric seminormed rings

`Matrix.norm_mulVec_apply_le_of_bound` bounds each entry of a matrix-vector product using
weighted entry bounds on the matrix and coordinate bounds on the vector.
-/

public section

namespace Matrix

/-- If each entry in row `i` has norm bounded by `r i` after weighting by its column
radius, then the matrix sends an `s`-bounded vector into the polydisc of radii `r`. -/
theorem norm_mulVec_apply_le_of_bound {ι κ R : Type*} [Fintype κ]
    [NonUnitalSeminormedRing R] [IsUltrametricDist R]
    {r : ι → ℝ} {s : κ → ℝ} (A : Matrix ι κ R)
    (hr : ∀ i, 0 ≤ r i) (hA : ∀ i j, ‖A i j‖ * s j ≤ r i)
    (x : κ → R) (hx : ∀ j, ‖x j‖ ≤ s j) (i : ι) :
    ‖(A *ᵥ x) i‖ ≤ r i := by
  rw [mulVec_apply_eq_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (hr i) fun j _ ↦ ?_
  exact (norm_mul_le _ _).trans <|
    (mul_le_mul_of_nonneg_left (hx j) (norm_nonneg _)).trans (hA i j)

end Matrix
