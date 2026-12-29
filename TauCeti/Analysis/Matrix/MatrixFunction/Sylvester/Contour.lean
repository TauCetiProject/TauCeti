/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.MatrixFunction.Sylvester.Cycle
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Cycle
import TauCeti.LinearAlgebra.Matrix.Resolvent
import TauCeti.MeasureTheory.Integral.Circle.Integral
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.MetricSpace.Pseudo.Defs

/-!
# The contour solution of the Sylvester equation

Let `A` and `B` be complex square matrices of sizes `m` and `n`, and suppose that a circle
separates their spectra: the spectrum of `A` lies inside, that of `B` outside the closed disc. Then
the solution of the Sylvester equation `A X - X B = C` is the contour integral

`X = (2πi)⁻¹ ∮ (z I - A)⁻¹ C (z I - B)⁻¹ dz`

over the circle, taken entry by entry (`Matrix.sylvesterMap_circleIntegral`). The spectra are
disjoint, so it is the only solution (`Matrix.sylvesterMap_eq_iff_eq_circleIntegral`).

Since `A (z I - A)⁻¹ = z (z I - A)⁻¹ - I`, and likewise for `B`, applying `X ↦ A X - X B` to the
integrand gives `(z I - A)⁻¹ C - C (z I - B)⁻¹`. The integral of the resolvent of `A` is `2πi I`,
the Cauchy integral formula for the constant function `1`, and that of the resolvent of `B` is
`0`, since it is holomorphic on the closed disc.

The orientation of the separation matters: for scalars `a`, `b` the integral is `c / (a - b)` for
`a` inside and `b` outside, but `-c / (a - b)` with the roles exchanged, and `0` when both points
are outside.

## Main results

* `Matrix.sylvesterMap_circleIntegral`: the contour integral solves the Sylvester equation.
* `Matrix.sylvesterMap_eq_iff_eq_circleIntegral`: it is the only solution.

## References

* W. Hackbusch, *Hierarchical Matrices: Algorithms and Analysis*, Springer, 2015: Lemma 15.4 and
  (15.4), p. 372, for `A X + X B = C` (here with `B` replaced by `-B`).
-/

public section

open Complex Metric TauCeti.Contour
open scoped Matrix.Norms.L2Operator Real

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The contour solution of the Sylvester equation.** If the spectrum of `A` lies inside a circle
and that of `B` outside the closed disc, then `X = (2πi)⁻¹ ∮ (z I - A)⁻¹ C (z I - B)⁻¹ dz`, the
integral over the circle being taken entry by entry, solves `A X - X B = C`. -/
theorem sylvesterMap_circleIntegral (A : Matrix m m ℂ) (B : Matrix n n ℂ) (C : Matrix m n ℂ)
    {c : ℂ} {R : ℝ} (hA : spectrum ℂ A ⊆ ball c R)
    (hB : Disjoint (spectrum ℂ B) (closedBall c R)) :
    sylvesterMap A B ((2 * π * I)⁻¹ • of fun i j ↦ ∮ z in C(c, R),
      ((z • (1 : Matrix m m ℂ) - A)⁻¹ * C * (z • (1 : Matrix n n ℂ) - B)⁻¹) i j) = C := by
  rcases isEmpty_or_nonempty m with hm | hm
  · exact Subsingleton.elim _ _
  obtain ⟨μ, hμ⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A
  have hR := pos_of_mem_ball (hA hμ)
  -- The circle passes through neither spectrum.
  have hA' : ∀ z ∈ sphere c |R|, z ∉ spectrum ℂ A := fun z hz h ↦
    sphere_abs_disjoint_ball.notMem_of_mem_left hz (hA h)
  have hB' : ∀ z ∈ sphere c |R|, z ∉ spectrum ℂ B := fun z hz h ↦
    hB.notMem_of_mem_left h (sphere_abs_subset_closedBall hR.le hz)
  have hΓ : (circleCycle c R).IsIn (resolventSet ℂ A ∩ resolventSet ℂ B) := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle]
    exact fun z hz ↦ ⟨spectrum.notMem_iff.mp (hA' z hz), spectrum.notMem_iff.mp (hB' z hz)⟩
  have h := sylvesterMap_cycleIntegral A B C hΓ
    (fun _ hz ↦ Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (mem_ball.mp (hA hz)))
    (fun _ hz ↦ Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le
      (lt_of_not_ge fun he ↦ hB.notMem_of_mem_left hz (mem_closedBall.mpr he)))
  -- Evaluate the matrix-valued circle integral entry by entry.
  rw [Cycle.integral_circleCycle] at h
  refine Eq.trans ?_ h
  refine congrArg (fun X : Matrix m n ℂ ↦ sylvesterMap A B ((2 * π * I)⁻¹ • X)) ?_
  ext i j
  have hint : CircleIntegrable (fun z ↦ resolvent A z * C * resolvent B z) c R := by
    apply ContinuousOn.circleIntegrable'
    rw [← Cycle.trace_circleCycle]
    exact ((Cycle.continuousOn_resolvent (hΓ.mono Set.inter_subset_left)).matrix_mul
      continuousOn_const).matrix_mul (Cycle.continuousOn_resolvent (hΓ.mono Set.inter_subset_right))
  simpa only [resolvent_eq_nonsing_inv, LinearMap.coe_toContinuousLinearMap',
    entryLinearMap_apply, of_apply] using
    (LinearMap.toContinuousLinearMap
      (entryLinearMap ℂ ℂ i j : Matrix m n ℂ →ₗ[ℂ] ℂ)).circleIntegral_comp_comm hint

/-- If the spectrum of `A` lies inside a circle and that of `B` outside the closed disc, the contour
integral of `Matrix.sylvesterMap_circleIntegral` is the only solution of the Sylvester equation
`A X - X B = C`. -/
theorem sylvesterMap_eq_iff_eq_circleIntegral (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (C : Matrix m n ℂ) {c : ℂ} {R : ℝ} (hA : spectrum ℂ A ⊆ ball c R)
    (hB : Disjoint (spectrum ℂ B) (closedBall c R)) {X : Matrix m n ℂ} :
    sylvesterMap A B X = C ↔ X = (2 * π * I)⁻¹ • of fun i j ↦ ∮ z in C(c, R),
      ((z • (1 : Matrix m m ℂ) - A)⁻¹ * C * (z • (1 : Matrix n n ℂ) - B)⁻¹) i j := by
  have hinj := ((bijective_sylvesterMap_iff A B).2
    (hB.symm.mono_left (hA.trans ball_subset_closedBall))).injective
  rw [← hinj.eq_iff (a := X), sylvesterMap_circleIntegral A B C hA hB]

end Matrix
