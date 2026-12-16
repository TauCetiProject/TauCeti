/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.LinearAlgebra.Matrix.SylvesterMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import TauCeti.Analysis.Matrix.MatrixFunction.CircleIntegral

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

/-- The Sylvester map sends `(z I - A)⁻¹ C (z I - B)⁻¹` to `(z I - A)⁻¹ C - C (z I - B)⁻¹`, for
`z` outside both spectra. -/
private theorem sylvesterMap_inv_mul_mul_inv (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (C : Matrix m n ℂ) {z : ℂ} (hA : z ∉ spectrum ℂ A) (hB : z ∉ spectrum ℂ B) :
    sylvesterMap A B ((z • (1 : Matrix m m ℂ) - A)⁻¹ * C * (z • (1 : Matrix n n ℂ) - B)⁻¹) =
      (z • (1 : Matrix m m ℂ) - A)⁻¹ * C - C * (z • (1 : Matrix n n ℂ) - B)⁻¹ := by
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det] at hA hB
  have hA' := mul_nonsing_inv _ hA
  have hB' := nonsing_inv_mul _ hB
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_iff_eq_add', eq_comm,
    ← eq_sub_iff_add_eq] at hA'
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_eq_iff_eq_add', eq_comm,
    ← eq_sub_iff_add_eq] at hB'
  rw [sylvesterMap_apply, Matrix.mul_assoc (_ * C), hB', ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hA']
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  abel

/-- The product of two matrix-valued functions that are continuous on a set is continuous there. -/
private theorem continuousOn_matrix_mul {X k l o : Type*} [TopologicalSpace X] [Fintype l]
    {F : X → Matrix k l ℂ} {G : X → Matrix l o ℂ} {s : Set X} (hF : ContinuousOn F s)
    (hG : ContinuousOn G s) : ContinuousOn (fun x ↦ F x * G x) s :=
  (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hF.prodMk hG)

/-- The entries of a matrix-valued function that is continuous on a circle are integrable on it. -/
private theorem circleIntegrable_apply {k l : Type*} {F : ℂ → Matrix k l ℂ} {c : ℂ} {R : ℝ}
    (hF : ContinuousOn F (sphere c |R|)) (i : k) (j : l) :
    CircleIntegrable (fun z ↦ F z i j) c R :=
  ((continuous_id.matrix_elem i j).comp_continuousOn hF).circleIntegrable'

omit [DecidableEq m] [DecidableEq n] in
/-- The Sylvester map commutes with entrywise circle integrals. -/
private theorem sylvesterMap_of_circleIntegral (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    {H : ℂ → Matrix m n ℂ} {c : ℂ} {R : ℝ} (hH : ContinuousOn H (sphere c |R|)) :
    sylvesterMap A B (of fun i j ↦ ∮ z in C(c, R), H z i j) =
      of fun i j ↦ ∮ z in C(c, R), sylvesterMap A B (H z) i j := by
  classical
  have h₁ := TauCeti.of_circleIntegral_mul_mul A (1 : Matrix n n ℂ) (circleIntegrable_apply hH)
  have h₂ := TauCeti.of_circleIntegral_mul_mul (1 : Matrix m m ℂ) B (circleIntegrable_apply hH)
  simp only [Matrix.mul_one] at h₁
  simp only [Matrix.one_mul] at h₂
  simp only [sylvesterMap_apply]
  rw [← h₁, ← h₂, ← TauCeti.of_circleIntegral_sub
    (circleIntegrable_apply (continuousOn_matrix_mul continuousOn_const hH))
    (circleIntegrable_apply (continuousOn_matrix_mul hH continuousOn_const))]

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
    (mem_ball.1 (hA h)).ne (abs_of_pos hR ▸ mem_sphere.1 hz)
  have hB' : ∀ z ∈ sphere c |R|, z ∉ spectrum ℂ B := fun z hz h ↦
    hB.notMem_of_mem_left h (sphere_subset_closedBall (abs_of_pos hR ▸ hz))
  set P : ℂ → Matrix m m ℂ := fun z ↦ (z • (1 : Matrix m m ℂ) - A)⁻¹
  set Q : ℂ → Matrix n n ℂ := fun z ↦ (z • (1 : Matrix n n ℂ) - B)⁻¹
  have hP : ContinuousOn P (sphere c |R|) := TauCeti.continuousOn_inv_smul_one_sub hA'
  have hQ : ContinuousOn Q (sphere c |R|) := TauCeti.continuousOn_inv_smul_one_sub hB'
  have hPC : ContinuousOn (fun z ↦ P z * C) (sphere c |R|) :=
    continuousOn_matrix_mul hP continuousOn_const
  have hCQ : ContinuousOn (fun z ↦ C * Q z) (sphere c |R|) :=
    continuousOn_matrix_mul continuousOn_const hQ
  have hH : ContinuousOn (fun z ↦ P z * C * Q z) (sphere c |R|) := continuousOn_matrix_mul hPC hQ
  -- Apply the Sylvester map under the integral sign.
  have hmap : sylvesterMap A B (of fun i j ↦ ∮ z in C(c, R), (P z * C * Q z) i j) =
      of fun i j ↦ ∮ z in C(c, R), (P z * C - C * Q z) i j := by
    rw [sylvesterMap_of_circleIntegral A B hH]
    ext i j
    simp only [of_apply]
    refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
    rw [← abs_of_pos hR] at hz
    exact congrFun₂ (sylvesterMap_inv_mul_mul_inv A B C (hA' z hz) (hB' z hz)) i j
  -- The two integrals that remain are those of the resolvents of `A` and `B`.
  have hintA : (of fun i j ↦ ∮ z in C(c, R), (P z * C) i j) = (2 * π * I) • C := by
    have h := TauCeti.of_circleIntegral_mul_mul (1 : Matrix m m ℂ) C
      (circleIntegrable_apply hP)
    simpa only [Matrix.one_mul, TauCeti.of_circleIntegral_inv_smul_one_sub A hA, P,
      Matrix.smul_mul] using h
  have hintB : (of fun i j ↦ ∮ z in C(c, R), (C * Q z) i j) = 0 := by
    have h := TauCeti.of_circleIntegral_mul_mul C (1 : Matrix n n ℂ)
      (circleIntegrable_apply hQ)
    simpa only [Matrix.mul_one, TauCeti.of_circleIntegral_inv_smul_one_sub_eq_zero B hR.le hB, Q,
      Matrix.mul_zero] using h
  rw [map_smul, hmap, TauCeti.of_circleIntegral_sub (circleIntegrable_apply hPC)
    (circleIntegrable_apply hCQ), hintA, hintB, sub_zero, inv_smul_smul₀ two_pi_I_ne_zero]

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
