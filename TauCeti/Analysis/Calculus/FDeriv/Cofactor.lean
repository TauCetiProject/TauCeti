/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.Analysis.Calculus.FDeriv.EuclideanMatrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient

/-!
# Cofactor rows of the Jacobian matrix and the Piola identity

For `u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`, this file defines the `i`-th
cofactor row `TauCeti.fderivCofactorRow u i x` of `TauCeti.derivMatrix u x` (column `i` of
`Matrix.adjugate`) and proves Laplace expansion along row `i` and the pointwise Piola identity
at every `C²` point.

## Main declarations

* `TauCeti.fderivCofactorRow`: the `i`-th cofactor row of `derivMatrix u x`.
* `TauCeti.det_fderiv_eq_inner_fderivCofactorRow_gradient`: Laplace expansion along row `i`.
* `TauCeti.fderiv_derivMatrix_symm`: symmetry of mixed partial derivatives of `derivMatrix u`.
* `TauCeti.sum_fderiv_fderivCofactorRow_eq_zero`: the pointwise Piola identity for any row `i`.
-/

public section

namespace TauCeti

open scoped Gradient Matrix RealInnerProductSpace

section CofactorRow

variable {n : ℕ}

/-- The `i`-th cofactor row of the Jacobian matrix of `u : ℝⁿ → ℝⁿ`:
its `j`-th entry is `(Matrix.of (derivMatrix u x)).adjugate j i`. -/
noncomputable def fderivCofactorRow
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n => (Matrix.of (derivMatrix u x)).adjugate j i

/-- Componentwise unfolding lemma for `TauCeti.fderivCofactorRow`. -/
@[simp]
theorem fderivCofactorRow_apply
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    fderivCofactorRow u i x j = (Matrix.of (derivMatrix u x)).adjugate j i := by
  rw [fderivCofactorRow, PiLp.toLp_apply]

/-- **Laplace expansion of the Jacobian determinant along row `i`.** For any map `u` and row `i`,
`(fderiv ℝ u x).det = ⟪fderivCofactorRow u i x, ∇ (fun y => u y i) x⟫`. -/
theorem det_fderiv_eq_inner_fderivCofactorRow_gradient
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ u x).det = ⟪fderivCofactorRow u i x, ∇ (fun y => u y i) x⟫ := by
  by_cases hu : DifferentiableAt ℝ u x
  · rw [← det_derivMatrix, Matrix.det_eq_sum_mul_adjugate_row _ i,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, fderivCofactorRow_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfd : fderiv ℝ (fun y => u y i) x =
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp (fderiv ℝ u x) :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x
        hu.hasFDerivAt).fderiv
    rw [gradient_apply_eq_fderiv_apply_single, hfd, ContinuousLinearMap.comp_apply,
      derivMatrix_apply, PiLp.proj_apply]
  · have hdm0 : Matrix.of (derivMatrix u x) = 0 := by
      ext r j; simp [derivMatrix_apply, fderiv_zero_of_not_differentiableAt hu]
    rcases n with _ | _ | m
    · exact Fin.elim0 i
    · have hnd : ¬ DifferentiableAt ℝ (fun y => u y i) x := fun hdiff => hu <| by
        have heq : u = fun y => (u y i) • EuclideanSpace.single i (1 : ℝ) := funext fun y => by
          ext k; have hki : k = i := Fin.ext (by omega); subst hki; simp
        exact heq ▸ hdiff.smul_const _
      rw [← det_derivMatrix, hdm0, Matrix.det_zero, gradient,
        fderiv_zero_of_not_differentiableAt hnd, map_zero, inner_zero_right]
    · have hrow0 : fderivCofactorRow u i x = 0 := by
        ext j; simp [fderivCofactorRow_apply, hdm0, Matrix.adjugate_fin_succ_eq_det_submatrix]
      rw [← det_derivMatrix, hdm0, Matrix.det_zero, hrow0, inner_zero_left]

/-- Mixed partial derivatives of `u` commute at any point where `u` is `C²`. -/
theorem fderiv_derivMatrix_symm
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (r j₁ j₂ : Fin n) :
    fderiv ℝ (fun y => derivMatrix u y r j₁) x (EuclideanSpace.single j₂ 1) =
      fderiv ℝ (fun y => derivMatrix u y r j₂) x (EuclideanSpace.single j₁ 1) := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hfd : ∀ (j : Fin n) (v : EuclideanSpace ℝ (Fin n)),
      fderiv ℝ (fun y => derivMatrix u y r j) x v =
        fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single j 1) r := fun j v => by
    simpa [Function.comp_def, derivMatrix_apply, fderiv_clm_apply_const_apply hdiff] using
      congrArg (· v) ((EuclideanSpace.proj r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).fderiv_comp_left
        (hdiff.clm_apply (differentiableAt_const (EuclideanSpace.single j (1 : ℝ)))))
  rw [hfd j₁, hfd j₂]
  exact congrArg (· r)
    (hu.isSymmSndFDerivAt (by norm_num) (EuclideanSpace.single j₂ 1) (EuclideanSpace.single j₁ 1))

/-- **The classical Piola identity.** At any point `x` where `u : ℝⁿ → ℝⁿ` is `C²`,
every cofactor row `fderivCofactorRow u i` is pointwise divergence-free:
`∑ j, ∂_j (fderivCofactorRow u i · j)(x) = 0`. -/
theorem sum_fderiv_fderivCofactorRow_eq_zero
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (i : Fin n) :
    ∑ j : Fin n,
        fderiv ℝ (fun y => fderivCofactorRow u i y j) x (EuclideanSpace.single j 1) = 0 := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hdiff : ∀ k l : Fin n,
      DifferentiableAt ℝ (fun y => (Matrix.of (derivMatrix u y))ᵀ k l) x := fun k l => by
    simpa [Function.comp_def, derivMatrix_apply] using
      (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).differentiableAt.comp x
        (hfd.clm_apply (differentiableAt_const (EuclideanSpace.single k (1 : ℝ))))
  have hcomm : ∀ j k l : Fin n,
      fderiv ℝ (fun y => (Matrix.of (derivMatrix u y))ᵀ k l) x (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y => (Matrix.of (derivMatrix u y))ᵀ j l) x (EuclideanSpace.single k 1) :=
    fun j k l => by
      simpa [Matrix.transpose_apply, Matrix.of_apply] using fderiv_derivMatrix_symm hu l k j
  have hpiola := Matrix.sum_fderiv_adjugate_eq_zero_of_comm
    (A := fun y => (Matrix.of (derivMatrix u y))ᵀ)
    (e := fun j : Fin n => EuclideanSpace.single j (1 : ℝ)) x hdiff hcomm i
  have heq_fn : ∀ j : Fin n, (fun y => fderivCofactorRow u i y j) =
      fun y => (Matrix.of (derivMatrix u y))ᵀ.adjugate i j := fun j => funext fun y => by
    rw [fderivCofactorRow_apply, ← Matrix.adjugate_transpose, Matrix.transpose_apply]
  simpa only [heq_fn] using hpiola

end CofactorRow

end TauCeti
