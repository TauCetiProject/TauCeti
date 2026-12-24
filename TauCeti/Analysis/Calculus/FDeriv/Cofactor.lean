/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Calculus.FDeriv.EuclideanMatrix
public import TauCeti.Analysis.Matrix.DesignCol

import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp

/-!
# Cofactor rows of the Jacobian matrix and the Piola identity

For `u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`, this file defines the `i`-th
cofactor row `TauCeti.fderivCofactorRow u i x` of `TauCeti.derivMatrix u x` (column `i` of
`Matrix.adjugate`). Laplace expansion along row `i` holds for every `u` and `x`, with no
hypotheses. Two results need regularity: the cofactor rows are `C^k` on an open set on which `u` is
`C^m` with `k + 1 ≤ m`, and the pointwise Piola identity at `x` asks for `u` differentiable in a
neighborhood of `x` and `fderiv ℝ u` differentiable at `x`.

The Piola identity says each cofactor row is divergence free, so the Jacobian determinant is in
divergence form, `det Du = div (uᵢ · cofᵢ Du)`. This is what makes integration by parts and
estimates for Jacobians possible.

## Main declarations

* `TauCeti.fderivCofactorRow`: the `i`-th cofactor row of `derivMatrix u x`.
* `ContDiffOn.fderivCofactorRow_of_isOpen`: if `u` is `C^m` on an open set and `k + 1 ≤ m`, then
  each cofactor row is `C^k` on that set.
* `TauCeti.det_fderiv_eq_inner_fderivCofactorRow_gradient`: Laplace expansion along row `i`.
* `TauCeti.sum_fderiv_fderivCofactorRow_eq_zero`: the pointwise Piola identity for any row `i`.
-/

public section

namespace TauCeti

open scoped Gradient Matrix RealInnerProductSpace Topology

section CofactorRow

variable {n : ℕ}

/-- The `i`-th cofactor row of the Jacobian matrix of `u : ℝⁿ → ℝⁿ`:
its `j`-th entry is `(Matrix.of (derivMatrix u x)).adjugate j i`. -/
noncomputable def fderivCofactorRow
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (Matrix.of (derivMatrix u x)).adjugate.designCol i

/-- Componentwise unfolding lemma for `TauCeti.fderivCofactorRow`. -/
@[simp]
theorem fderivCofactorRow_apply
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    fderivCofactorRow u i x j = (Matrix.of (derivMatrix u x)).adjugate j i :=
  Matrix.designCol_apply _ i j

/-- If `u : ℝⁿ → ℝⁿ` is `C^m` on an open set and `k + 1 ≤ m`, then each cofactor row
`fderivCofactorRow u i` is `C^k` on that set. -/
theorem _root_.ContDiffOn.fderivCofactorRow_of_isOpen {k m : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hu : ContDiffOn ℝ m u s) (hs : IsOpen s) (hkm : k + 1 ≤ m) (i : Fin n) :
    ContDiffOn ℝ k (fderivCofactorRow u i) s := by
  refine contDiffOn_euclidean.2 fun j => ?_
  simp only [fderivCofactorRow_apply]
  refine ContDiffOn.matrix_adjugate (fun p q => ?_) j i
  simp only [Matrix.of_apply, derivMatrix_apply]
  exact contDiffOn_euclidean.1 (hu.fderiv_apply_of_isOpen hs hkm _) p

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
    rw [gradient_apply_eq_fderiv_apply_single, hu.fderiv_piLp_apply, derivMatrix_apply]
  · have hdm0 : Matrix.of (derivMatrix u x) = 0 := by
      ext r j; simp [derivMatrix_apply, fderiv_zero_of_not_differentiableAt hu]
    have : Nonempty (Fin n) := ⟨i⟩
    rw [← det_derivMatrix, hdm0, Matrix.det_zero]
    rcases subsingleton_or_nontrivial (Fin n) with _ | _
    · have hnd : ¬ DifferentiableAt ℝ (fun y => u y i) x := fun hdiff =>
        hu <| differentiableAt_euclidean.mpr fun k => Subsingleton.elim k i ▸ hdiff
      rw [gradient_eq_zero_of_not_differentiableAt hnd, inner_zero_right]
    · have hrow0 : fderivCofactorRow u i x = 0 := by
        ext j; simp [fderivCofactorRow_apply, hdm0, Matrix.adjugate_zero]
      rw [hrow0, inner_zero_left]

/-- **The classical Piola identity.** At any point `x` where `u : ℝⁿ → ℝⁿ` is differentiable in a
neighborhood and `fderiv ℝ u` is differentiable at `x`, every cofactor row `fderivCofactorRow u i`
is pointwise divergence-free: `∑ j, ∂_j (fderivCofactorRow u i · j)(x) = 0`. -/
theorem sum_fderiv_fderivCofactorRow_eq_zero
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y)
    (hdu : DifferentiableAt ℝ (fderiv ℝ u) x) (i : Fin n) :
    ∑ j : Fin n,
        fderiv ℝ (fun y => fderivCofactorRow u i y j) x (EuclideanSpace.single j 1) = 0 := by
  have hdiff : ∀ k l : Fin n,
      DifferentiableAt ℝ (fun y => (Matrix.of (derivMatrix u y))ᵀ k l) x := fun k l => by
    simpa only [Matrix.transpose_apply, Matrix.of_apply, derivMatrix_apply] using
      differentiableAt_euclidean.mp
        (hdu.clm_apply (differentiableAt_const (EuclideanSpace.single k (1 : ℝ)))) l
  have hcomm : ∀ j k l : Fin n,
      fderiv ℝ (fun y => (Matrix.of (derivMatrix u y))ᵀ k l) x (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y => (Matrix.of (derivMatrix u y))ᵀ j l) x (EuclideanSpace.single k 1) :=
    fun j k l => by
      simpa [Matrix.transpose_apply, Matrix.of_apply] using fderiv_derivMatrix_symm hu hdu l k j
  have hpiola := Matrix.sum_fderiv_adjugate_eq_zero_of_comm
    (A := fun y => (Matrix.of (derivMatrix u y))ᵀ)
    (e := fun j : Fin n => EuclideanSpace.single j (1 : ℝ)) x hdiff hcomm i
  have heq_fn : ∀ j : Fin n, (fun y => fderivCofactorRow u i y j) =
      fun y => (Matrix.of (derivMatrix u y))ᵀ.adjugate i j := fun j => funext fun y => by
    rw [fderivCofactorRow_apply, ← Matrix.adjugate_transpose, Matrix.transpose_apply]
  simpa only [heq_fn] using hpiola

end CofactorRow

end TauCeti
