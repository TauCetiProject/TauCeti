/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Resolvent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import TauCeti.Analysis.Matrix.MatrixFunction.CircleIntegral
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

open Complex Metric
open scoped Real

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
/-- The Sylvester map commutes with entrywise circle integrals. -/
private theorem sylvesterMap_of_circleIntegral (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    {H : ℂ → Matrix m n ℂ} {c : ℂ} {R : ℝ} (hH : ContinuousOn H (sphere c |R|)) :
    sylvesterMap A B (of fun i j ↦ ∮ z in C(c, R), H z i j) =
      of fun i j ↦ ∮ z in C(c, R), sylvesterMap A B (H z) i j := by
  classical
  have h₁ := TauCeti.of_circleIntegral_mul_mul A (1 : Matrix n n ℂ)
    (TauCeti.circleIntegrable_apply hH)
  have h₂ := TauCeti.of_circleIntegral_mul_mul (1 : Matrix m m ℂ) B
    (TauCeti.circleIntegrable_apply hH)
  simp only [Matrix.mul_one] at h₁
  simp only [Matrix.one_mul] at h₂
  simp only [sylvesterMap_apply]
  rw [← h₁, ← h₂, ← TauCeti.of_circleIntegral_sub
    (TauCeti.circleIntegrable_apply (continuousOn_const.matrix_mul hH))
    (TauCeti.circleIntegrable_apply (hH.matrix_mul continuousOn_const))]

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
  set P : ℂ → Matrix m m ℂ := fun z ↦ (z • (1 : Matrix m m ℂ) - A)⁻¹
  set Q : ℂ → Matrix n n ℂ := fun z ↦ (z • (1 : Matrix n n ℂ) - B)⁻¹
  have hP : ContinuousOn P (sphere c |R|) := TauCeti.continuousOn_inv_smul_one_sub hA'
  have hQ : ContinuousOn Q (sphere c |R|) := TauCeti.continuousOn_inv_smul_one_sub hB'
  have hPC : ContinuousOn (fun z ↦ P z * C) (sphere c |R|) :=
    hP.matrix_mul continuousOn_const
  have hCQ : ContinuousOn (fun z ↦ C * Q z) (sphere c |R|) :=
    continuousOn_const.matrix_mul hQ
  have hH : ContinuousOn (fun z ↦ P z * C * Q z) (sphere c |R|) := hPC.matrix_mul hQ
  -- Apply the Sylvester map under the integral sign.
  have hmap : sylvesterMap A B (of fun i j ↦ ∮ z in C(c, R), (P z * C * Q z) i j) =
      of fun i j ↦ ∮ z in C(c, R), (P z * C - C * Q z) i j := by
    rw [sylvesterMap_of_circleIntegral A B hH]
    ext i j
    simp only [of_apply]
    refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
    rw [← abs_of_pos hR] at hz
    have h := sylvesterMap_resolvent_mul_mul_resolvent A B C
      (spectrum.notMem_iff.mp (hA' z hz)) (spectrum.notMem_iff.mp (hB' z hz))
    simpa only [P, Q, resolvent, ← Matrix.nonsing_inv_eq_ringInverse,
      Algebra.algebraMap_eq_smul_one] using congrFun₂ h i j
  -- The two integrals that remain are those of the resolvents of `A` and `B`.
  have hintA : (of fun i j ↦ ∮ z in C(c, R), (P z * C) i j) = (2 * π * I) • C := by
    have h := TauCeti.of_circleIntegral_mul_mul (1 : Matrix m m ℂ) C
      (TauCeti.circleIntegrable_apply hP)
    simpa only [Matrix.one_mul, TauCeti.of_circleIntegral_inv_smul_one_sub A hA, P,
      Matrix.smul_mul] using h
  have hintB : (of fun i j ↦ ∮ z in C(c, R), (C * Q z) i j) = 0 := by
    have h := TauCeti.of_circleIntegral_mul_mul C (1 : Matrix n n ℂ)
      (TauCeti.circleIntegrable_apply hQ)
    simpa only [Matrix.mul_one, TauCeti.of_circleIntegral_inv_smul_one_sub_eq_zero B hR.le hB, Q,
      Matrix.mul_zero] using h
  rw [map_smul, hmap, TauCeti.of_circleIntegral_sub (TauCeti.circleIntegrable_apply hPC)
    (TauCeti.circleIntegrable_apply hCQ), hintA, hintB, sub_zero,
    inv_smul_smul₀ two_pi_I_ne_zero]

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
