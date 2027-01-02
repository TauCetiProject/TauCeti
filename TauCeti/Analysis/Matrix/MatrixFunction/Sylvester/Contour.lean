/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import TauCeti.Analysis.Matrix.MatrixFunction.Sylvester.Cycle
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Cycle
import TauCeti.LinearAlgebra.Matrix.Resolvent

/-!
# The contour solution of the Sylvester equation

Let `A` and `B` be complex square matrices of sizes `m` and `n`, and suppose that a circle
separates their spectra: the spectrum of `A` lies inside, that of `B` outside the closed disc. Then
the solution of the Sylvester equation `A X - X B = C` is the contour integral

`X = (2πi)⁻¹ ∮ (z I - A)⁻¹ C (z I - B)⁻¹ dz`

over the circle, taken entry by entry (`Matrix.sylvesterMap_circleIntegral`). The spectra are
disjoint, so it is the only solution (`Matrix.sylvesterMap_eq_iff_eq_circleIntegral`).

The circle formula is the case of `Matrix.sylvesterMap_eq_iff_eq_cycleIntegral` for
`circleCycle c R`, which has winding number `1` inside the disc and `0` outside the closed disc.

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
open scoped Real

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- If the spectrum of `A` lies inside a circle and that of `B` outside the closed disc,
then `X = (2πi)⁻¹ ∮ (z I - A)⁻¹ C (z I - B)⁻¹ dz`, taken entry by entry over the circle,
is the unique solution of `A X - X B = C`. -/
theorem sylvesterMap_eq_iff_eq_circleIntegral (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (C : Matrix m n ℂ) {c : ℂ} {R : ℝ} (hA : spectrum ℂ A ⊆ ball c R)
    (hB : Disjoint (spectrum ℂ B) (closedBall c R)) {X : Matrix m n ℂ} :
    sylvesterMap A B X = C ↔ X = (2 * π * I)⁻¹ • of fun i j ↦ ∮ z in C(c, R),
      ((z • (1 : Matrix m m ℂ) - A)⁻¹ * C * (z • (1 : Matrix n n ℂ) - B)⁻¹) i j := by
  rcases isEmpty_or_nonempty m with hm | hm
  · exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  obtain ⟨μ, hμ⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A
  have hR := pos_of_mem_ball (hA hμ)
  have ha : (circleCycle c R).IsIn (resolventSet ℂ A) := by
    rw [Cycle.isIn_circleCycle_iff hR.le]
    exact fun z hz ↦ spectrum.notMem_iff.mp fun h ↦
      (mem_ball.mp (hA h)).ne (mem_sphere.mp hz)
  have hb : (circleCycle c R).IsIn (resolventSet ℂ B) := by
    rw [Cycle.isIn_circleCycle_iff hR.le]
    exact fun z hz ↦ spectrum.notMem_iff.mp fun h ↦
      hB.notMem_of_mem_left h (sphere_subset_closedBall hz)
  have hw : ∀ z ∈ spectrum ℂ B, Cycle.windingNumber z (circleCycle c R) = 0 :=
    fun z hz ↦ Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le
      (lt_of_not_ge fun hle ↦ hB.notMem_of_mem_left hz (mem_closedBall.mpr hle))
  have hs := sylvesterMap_eq_iff_eq_cycleIntegral A B C ha hb (X := X) (k := 0)
    (fun z hz ↦ by
      rw [Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (hA hz), Int.cast_zero, zero_add])
    (by simpa only [Int.cast_zero] using hw)
  simpa only [Cycle.integral_circleCycle, resolvent_eq_nonsing_inv] using hs

/-- **The contour solution of the Sylvester equation.** If the spectrum of `A` lies inside a circle
and that of `B` outside the closed disc, then `X = (2πi)⁻¹ ∮ (z I - A)⁻¹ C (z I - B)⁻¹ dz`, the
integral over the circle being taken entry by entry, solves `A X - X B = C`. -/
theorem sylvesterMap_circleIntegral (A : Matrix m m ℂ) (B : Matrix n n ℂ) (C : Matrix m n ℂ)
    {c : ℂ} {R : ℝ} (hA : spectrum ℂ A ⊆ ball c R)
    (hB : Disjoint (spectrum ℂ B) (closedBall c R)) :
    sylvesterMap A B ((2 * π * I)⁻¹ • of fun i j ↦ ∮ z in C(c, R),
      ((z • (1 : Matrix m m ℂ) - A)⁻¹ * C * (z • (1 : Matrix n n ℂ) - B)⁻¹) i j) = C :=
  (sylvesterMap_eq_iff_eq_circleIntegral A B C hA hB).mpr rfl

end Matrix
