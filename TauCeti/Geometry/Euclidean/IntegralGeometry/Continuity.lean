/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Body.HausdorffContinuous
public import TauCeti.Geometry.Euclidean.IntegralGeometry.IntrinsicVolume
import TauCeti.Analysis.Convex.Body.Measure
import TauCeti.Topology.Algebra.Polynomial.Basic

/-!
# Hausdorff continuity of the intrinsic volumes

Let `E` be a real inner product space of finite dimension `d`. The intrinsic volumes `V_j`, the
coefficients of the Steiner polynomial and the values of the Steiner polynomial are continuous on
the nonempty compact convex subsets of `E`, for the Hausdorff metric.

The Steiner polynomial of `K` interpolates the parallel volumes `vol (K + closedBall 0 i)` at the
nodes `i = 0, 1, …, d`. Each of these depends continuously on the convex body `K`
(`ConvexBody.continuous_measureReal_add_closedBall`), and every coefficient of the interpolating
polynomial is a linear combination of them with coefficients that do not depend on `K`. Steiner's
formula is not needed.

Continuity is the predicate `TauCeti.IsHausdorffContinuous`; its form for a convergent family of
convex bodies is `TauCeti.IsHausdorffContinuous.tendsto`.

## Main results

* `TauCeti.isHausdorffContinuous_coeff_steinerPolynomial`: every coefficient of the Steiner
  polynomial is continuous on convex bodies.
* `TauCeti.isHausdorffContinuous_eval_steinerPolynomial`: the value of the Steiner polynomial at a
  fixed real number is continuous on convex bodies.
* `TauCeti.isHausdorffContinuous_intrinsicVolume`: every intrinsic volume is continuous on convex
  bodies.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, the property list
  of the intrinsic volumes, p. 601.
* Continuity of the intrinsic volumes was previously formalized in the lean-MSSS project
  (`https://github.com/bjbraams/lean-MSSS`, file `MSSS/StochasticGeometry/IntegralGeometry.lean`,
  `isHausdorffContinuous_intrinsicVolume`). The proofs here are adapted from that file: the
  coefficients of the Steiner polynomial as fixed linear combinations of the continuous parallel
  volumes.
-/

public section

open MeasureTheory Module

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every coefficient of the Steiner polynomial of `K` depends continuously on the convex body `K`,
for the Hausdorff metric. The coefficients of index above the dimension are `0`. -/
theorem isHausdorffContinuous_coeff_steinerPolynomial (n : ℕ) :
    IsHausdorffContinuous fun K : Set E ↦ (steinerPolynomial K).coeff n := by
  simp only [steinerPolynomial_def, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul]
  exact isHausdorffContinuous_def.2 <| continuous_finsetSum _ fun i _ ↦
    (ConvexBody.continuous_measureReal_add_closedBall volume 0 i).mul_const _

/-- The value at a fixed real number `ε` of the Steiner polynomial of `K` depends continuously on
the convex body `K`, for the Hausdorff metric. -/
theorem isHausdorffContinuous_eval_steinerPolynomial (ε : ℝ) :
    IsHausdorffContinuous fun K : Set E ↦ (steinerPolynomial K).eval ε := by
  exact isHausdorffContinuous_def.2 <|
    (Polynomial.continuous_eval_of_continuous_coeff
      (f := fun K : ConvexBody E ↦ steinerPolynomial (K : Set E))
      (fun n _ ↦ (isHausdorffContinuous_coeff_steinerPolynomial n).continuous)
      fun K ↦ natDegree_steinerPolynomial_le (K : Set E)).comp
    (continuous_id.prodMk continuous_const)

/-- **The intrinsic volumes are continuous.** Every intrinsic volume `V_j` is continuous on the
nonempty compact convex sets, for the Hausdorff metric. For `j` above the dimension, `V_j` is
`0`. -/
theorem isHausdorffContinuous_intrinsicVolume (j : ℕ) :
    IsHausdorffContinuous (intrinsicVolume (E := E) j) := by
  rcases le_or_gt j (finrank ℝ E) with hj | hj
  · refine isHausdorffContinuous_def.2 ?_
    simp only [intrinsicVolume_def, ite_eq_left hj]
    exact (isHausdorffContinuous_coeff_steinerPolynomial _).continuous.div_const _
  · exact (isHausdorffContinuous_const 0).congr fun K _ _ _ ↦
      (intrinsicVolume_eq_zero_of_finrank_lt hj K).symm

end TauCeti
