/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.InnerProductSpace.Sylvester.Integral
import TauCeti.Analysis.Matrix.Exponential.EuclideanCLM
import TauCeti.Analysis.Matrix.SylvesterMap

/-!
# The half-line solution of the matrix Sylvester equation

If every eigenvalue of the complex square matrix `A` has positive real part and every eigenvalue
of `B` has negative real part, each entry of the matrix function `t ↦ exp (-t A) * C * exp (t B)`
is integrable on `(0, ∞)`, and the matrix of the integrals of the entries solves the Sylvester
equation `A X - X B = C`.

This is the operator statement `ContinuousLinearMap.sylvester_integral` for the operators of `A`,
`B` and `C` on Euclidean space: the operator of a product of matrices is the composition of their
operators, the operator of `exp M` is the exponential of the operator of `M`
(`Matrix.toEuclideanCLM_exp`), the entries of a matrix are continuous linear functionals of its
operator, so they commute with the integral, and the operator of `sylvesterMap A B X` is the
Sylvester operator applied to the operator of `X`
(`Matrix.toContinuousLinearMap_toLpLin_sylvesterMap`).

## Main results

* `Matrix.sylvesterMap_integral`: the entries of `exp (-t A) * C * exp (t B)` are integrable on
  `(0, ∞)`, and the matrix of their integrals solves `A X - X B = C`.

## References

* W. Hackbusch, *Hierarchical Matrices: Algorithms and Analysis*, Springer, 2015: Lemma 15.1,
  (15.3), and Remark 15.2, p. 370, for `A X + X B = C` (here with `B` replaced by `-B`).

The statement is adapted from B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>),
file `NASC/MatrixFunctions/FunctionalCalculusAndEquations.lean` (`sylvester_integral_spec`).
-/

public section

open MeasureTheory NormedSpace Set

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The half-line solution of the Sylvester equation.** If every eigenvalue of `A` has positive
real part and every eigenvalue of `B` has negative real part, then each entry of
`exp (-t A) * C * exp (t B)` is integrable on `(0, ∞)`, and the matrix `X` of the integrals of the
entries solves the Sylvester equation `A X - X B = C`. -/
theorem sylvesterMap_integral (A : Matrix m m ℂ) (B : Matrix n n ℂ) (C : Matrix m n ℂ)
    (hA : ∀ μ ∈ spectrum ℂ A, 0 < μ.re) (hB : ∀ μ ∈ spectrum ℂ B, μ.re < 0) :
    (∀ i j, IntegrableOn (fun t : ℝ ↦
      (exp (-(t : ℂ) • A) * C * exp ((t : ℂ) • B)) i j) (Ioi 0)) ∧
    sylvesterMap A B (Matrix.of fun i j ↦ ∫ t in Ioi (0 : ℝ),
      (exp (-(t : ℂ) • A) * C * exp ((t : ℂ) • B)) i j) = C := by
  -- The operator on Euclidean space of an `m × n` matrix.
  let Ψ : Matrix m n ℂ ≃ₗ[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m) :=
    (toLpLin 2 2).trans LinearMap.toContinuousLinearMap
  have hΨ (P : Matrix m m ℂ) (X : Matrix m n ℂ) (Q : Matrix n n ℂ) :
      Ψ (P * X * Q) = toEuclideanCLM (n := m) (𝕜 := ℂ) P ∘L Ψ X ∘L
        toEuclideanCLM (n := n) (𝕜 := ℂ) Q := by
    ext v i
    simp [Ψ, toEuclideanCLM_eq_toContinuousLinearMap_toLpLin, Matrix.mulVec_mulVec]
  -- The `(i, j)` entry of a matrix is a continuous linear functional of its operator.
  let ev (i : m) (j : n) : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m) →L[ℂ] ℂ :=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℂ _ (EuclideanSpace.single j 1))
  have hev (X : Matrix m n ℂ) (i : m) (j : n) : ev i j (Ψ X) = X i j := by
    simp [ev, Ψ]
  -- `Ψ` intertwines the matrix Sylvester map with the Sylvester operator.
  have hΨsyl (X : Matrix m n ℂ) : Ψ (sylvesterMap A B X) =
      (toEuclideanCLM (n := m) (𝕜 := ℂ) A).sylvester (toEuclideanCLM (n := n) (𝕜 := ℂ) B)
        (Ψ X) := by
    simp only [Ψ, LinearEquiv.trans_apply, toEuclideanCLM_eq_toContinuousLinearMap_toLpLin]
    exact toContinuousLinearMap_toLpLin_sylvesterMap 2 A B X
  obtain ⟨hint, hsyl⟩ := (toEuclideanCLM (n := m) (𝕜 := ℂ) A).sylvester_integral
    (toEuclideanCLM (n := n) (𝕜 := ℂ) B) (Ψ C) (c := 0)
    (by rwa [AlgEquiv.spectrum_eq]) (by rwa [AlgEquiv.spectrum_eq])
  -- The integrand is the operator of the matrix integrand.
  have hf (t : ℝ) : (exp (-(t : ℂ) • A) * C * exp ((t : ℂ) • B)) =
      Ψ.symm (exp (-(t : ℂ) • toEuclideanCLM (n := m) (𝕜 := ℂ) A) ∘L Ψ C ∘L
        exp ((t : ℂ) • toEuclideanCLM (n := n) (𝕜 := ℂ) B)) := by
    rw [Ψ.eq_symm_apply, hΨ, toEuclideanCLM_exp, toEuclideanCLM_exp, map_smul, map_smul]
  have hent (i : m) (j : n) : (fun t : ℝ ↦ (exp (-(t : ℂ) • A) * C * exp ((t : ℂ) • B)) i j) =
      fun t : ℝ ↦ ev i j (exp (-(t : ℂ) • toEuclideanCLM (n := m) (𝕜 := ℂ) A) ∘L Ψ C ∘L
        exp ((t : ℂ) • toEuclideanCLM (n := n) (𝕜 := ℂ) B)) := by
    funext t
    rw [hf, ← hev (Ψ.symm _) i j, Ψ.apply_symm_apply]
  refine ⟨fun i j ↦ hent i j ▸ (ev i j).integrable_comp hint, ?_⟩
  -- The matrix of entrywise integrals is the matrix of the operator integral.
  have hX : (Matrix.of fun i j ↦ ∫ t in Ioi (0 : ℝ),
      (exp (-(t : ℂ) • A) * C * exp ((t : ℂ) • B)) i j) = Ψ.symm (∫ t in Ioi (0 : ℝ),
        exp (-(t : ℂ) • toEuclideanCLM (n := m) (𝕜 := ℂ) A) ∘L Ψ C ∘L
          exp ((t : ℂ) • toEuclideanCLM (n := n) (𝕜 := ℂ) B)) := by
    ext i j
    rw [of_apply, hent, (ev i j).integral_comp_comm hint, ← hev (Ψ.symm _) i j,
      Ψ.apply_symm_apply]
  apply Ψ.injective
  rw [hX, hΨsyl, Ψ.apply_symm_apply, hsyl]

end Matrix
