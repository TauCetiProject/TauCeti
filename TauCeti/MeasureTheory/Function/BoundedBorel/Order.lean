/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import TauCeti.Analysis.CStarAlgebra.Matrix.Order
public import TauCeti.MeasureTheory.Function.BoundedBorel.Basic

/-!
# Spectral order on bounded Borel symbols

This file characterizes the local C⋆-algebraic spectral order on `BoundedBorelFunction X` and on
matrices `CStarMatrix n n (BoundedBorelFunction X)` pointwise:

* `BoundedBorelFunction.spectralOrder_nonneg_iff_forall_nonneg`: a bounded Borel symbol is
  nonnegative in the spectral order if and only if it is pointwise nonnegative.
* `CStarMatrix.sum_star_mul_mul_apply`: evaluating a `CStarMatrix` quadratic form over
  `BoundedBorelFunction X` at a point `x` gives the scalar quadratic form of the pointwise matrix
  `fun i j => M i j x`.
* `CStarMatrix.nonneg_iff_forall_posSemidef`: a finite matrix of bounded Borel symbols is positive
  in the spectral order if and only if it is pointwise positive semidefinite.

The spectral order is introduced locally via `letI` inside theorem statements so no global
`PartialOrder` instance is placed on `BoundedBorelFunction X`.
-/

public section

open scoped ComplexOrder CStarAlgebra MatrixOrder

namespace TauCeti.BoundedBorelFunction

variable {X : Type*} [MeasurableSpace X]

/-- In the spectral order on `BoundedBorelFunction X`, a symbol is nonnegative if and only if it is
pointwise nonnegative. -/
theorem spectralOrder_nonneg_iff_forall_nonneg (f : BoundedBorelFunction X) :
    letI : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
    letI : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
    0 ≤ f ↔ ∀ x, 0 ≤ f x := by
  let _ : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
  refine ⟨fun hf x => ?_, fun hf => ?_⟩
  · obtain ⟨s, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hf
    rw [FunLike.coe_mul, Pi.mul_apply, coe_star, Pi.star_apply]
    exact star_mul_self_nonneg (s x)
  · rw [f.eq_ofRealFunction_re_of_nonneg hf]
    obtain ⟨s, hs⟩ := exists_star_mul_self_ofRealFunction _ _
      fun x => (Complex.nonneg_iff.mp (hf x)).1
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr ⟨s, hs⟩

end TauCeti.BoundedBorelFunction

namespace CStarMatrix

open TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- Evaluating a `CStarMatrix` quadratic form over `BoundedBorelFunction X` at a point `x` gives
the scalar quadratic form of the pointwise matrix `fun i j => M i j x`. -/
theorem sum_star_mul_mul_apply {n : Type*} [Fintype n]
    (M : CStarMatrix n n (BoundedBorelFunction X)) (v : n → BoundedBorelFunction X) (x : X) :
    (∑ i, ∑ j, star (v i) * M i j * v j) x =
      ∑ i, ∑ j, star (v i x) * M i j x * v j x := by
  simp only [_root_.sum_apply, _root_.mul_apply, BoundedBorelFunction.star_apply]

/-- In the spectral order on `CStarMatrix n n (BoundedBorelFunction X)`, a matrix of bounded Borel
symbols is positive if and only if it is pointwise positive semidefinite. -/
theorem nonneg_iff_forall_posSemidef {n : Type*} [Fintype n]
    (M : CStarMatrix n n (BoundedBorelFunction X)) :
    letI : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
    letI : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
    0 ≤ M ↔ ∀ x, (Matrix.of fun i j => M i j x).PosSemidef := by
  let _ : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
  refine ⟨fun hM x => ?_, fun hM => ?_⟩
  · refine nonneg_iff_posSemidef.mp <|
      nonneg_iff_forall_sum_nonneg.mpr fun w => ?_
    have hq := (BoundedBorelFunction.spectralOrder_nonneg_iff_forall_nonneg _).mp
      (nonneg_iff_forall_sum_nonneg.mp hM fun i => algebraMap ℂ _ (w i)) x
    rw [sum_star_mul_mul_apply] at hq
    simpa only [BoundedBorelFunction.algebraMap_apply, ofMatrix_apply, Matrix.of_apply] using hq
  · refine nonneg_iff_forall_sum_nonneg.mpr fun v => ?_
    rw [BoundedBorelFunction.spectralOrder_nonneg_iff_forall_nonneg]
    intro x
    have hx : 0 ≤ ofMatrix (Matrix.of fun i j => M i j x) :=
      nonneg_iff_posSemidef.mpr (hM x)
    rw [sum_star_mul_mul_apply]
    simpa only [ofMatrix_apply, Matrix.of_apply] using
      nonneg_iff_forall_sum_nonneg.mp hx fun i => v i x

end CStarMatrix
