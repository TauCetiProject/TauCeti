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
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.DeterminantBound

/-!
# Cofactor rows of the Jacobian matrix and the Piola identity

For a map `u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))`, this file defines
the `i`-th cofactor row `TauCeti.fderivCofactorRow u i x` of its Jacobian matrix
`TauCeti.derivMatrix u x` (column `i` of `Matrix.adjugate`) and proves its basic calculus and
algebraic properties:

* Laplace expansion: `(fderiv ℝ u x).det = ⟪fderivCofactorRow u i x, ∇ (fun y => u y i) x⟫`.
* Regularity: `fderivCofactorRow u i` is `C^k` on any open set where `u` is `C^{k+1}`.
* The classical **Piola identity**: at every point where `u` is `C²`, every cofactor row is
  pointwise divergence-free,
  `∑ j, ∂_j (fderivCofactorRow u i · j)(x) = 0`.
* Pointwise norm bound:
  `‖fderivCofactorRow u i x‖ ≤ (n + 1) * n! * ‖fderiv ℝ u x‖ ^ n`.

## Main declarations

* `TauCeti.fderivCofactorRow`: the `i`-th cofactor row of `derivMatrix u x`.
* `TauCeti.det_fderiv_eq_inner_fderivCofactorRow_gradient`: Laplace expansion along row `i`.
* `TauCeti.contDiffOn_fderivCofactorRow`, `TauCeti.contDiff_fderivCofactorRow`: regularity.
* `TauCeti.sum_fderiv_fderivCofactorRow_eq_zero`: the pointwise Piola identity for any row `i`.
* `TauCeti.norm_fderivCofactorRow_le`: pointwise norm estimate via `Matrix.norm_adjugate_apply_le`.
-/

public section

namespace TauCeti

open Set
open scoped Gradient Matrix RealInnerProductSpace

section CofactorRow

variable {n : ℕ}

/-- The `i`-th cofactor row of the Jacobian matrix of `u : ℝ^{n+1} → ℝ^{n+1}`:
its `j`-th entry is `(Matrix.of (derivMatrix u x)).adjugate j i`. -/
noncomputable def fderivCofactorRow
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun j : Fin (n + 1) => (Matrix.of (derivMatrix u x)).adjugate j i

/-- Componentwise unfolding lemma for `TauCeti.fderivCofactorRow`. -/
@[simp]
theorem fderivCofactorRow_apply
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    fderivCofactorRow u i x j = (Matrix.of (derivMatrix u x)).adjugate j i := by
  rw [fderivCofactorRow, PiLp.toLp_apply]

/-- **Laplace expansion of the Jacobian determinant along row `i`.** For any map `u` and row `i`,
`(fderiv ℝ u x).det = ⟪fderivCofactorRow u i x, ∇ (fun y => u y i) x⟫`. -/
theorem det_fderiv_eq_inner_fderivCofactorRow_gradient
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (fderiv ℝ u x).det = ⟪fderivCofactorRow u i x, ∇ (fun y => u y i) x⟫ := by
  by_cases hu : DifferentiableAt ℝ u x
  · rw [← det_derivMatrix, Matrix.det_eq_sum_mul_adjugate_row _ i,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, fderivCofactorRow_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hgrad : ∇ (fun y => u y i) x j = derivMatrix u x i j := by
      rw [gradient_apply_eq_fderiv_apply_single, fderiv_euclideanSpace_comp_apply hu i,
        ContinuousLinearMap.comp_apply, derivMatrix_apply]
      rfl
    rw [hgrad, mul_comm]
  · have hfd0 : fderiv ℝ u x = 0 := fderiv_zero_of_not_differentiableAt hu
    have hdm0 : Matrix.of (derivMatrix u x) = 0 := by
      ext r j
      simp [Matrix.of_apply, derivMatrix_apply, hfd0]
    rw [← det_derivMatrix, hdm0, Matrix.det_zero]
    rcases n with _ | m
    · have hnd : ¬ DifferentiableAt ℝ (fun y => u y i) x := by
        intro hdiff
        have hu_eq : u = fun y => (u y i) • EuclideanSpace.single i (1 : ℝ) := funext fun y => by
          ext k
          have hki : k = i := Fin.ext (by omega)
          subst hki
          simp
        exact hu (hu_eq ▸ hdiff.smul_const _)
      have hg0 : ∇ (fun y => u y i) x = 0 := by
        rw [gradient, fderiv_zero_of_not_differentiableAt hnd, map_zero]
      simp [hg0]
    · have hadj0 : (0 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ).adjugate = 0 := by
        ext j k
        rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
        simp [Matrix.det_zero]
      have hrow0 : fderivCofactorRow u i x = 0 := by
        ext j
        rw [fderivCofactorRow_apply, hdm0, hadj0]
        simp
      simp [hrow0]

/-- Each entry of `derivMatrix u` is `C^k` on any open set where `u` is `C^{k+1}`. -/
theorem contDiffOn_derivMatrix_apply {m : ℕ} {k : ℕ∞}
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {s : Set (EuclideanSpace ℝ (Fin m))} (hs : IsOpen s) (hu : ContDiffOn ℝ (k + 1) u s)
    (i j : Fin m) :
    ContDiffOn ℝ k (fun x => derivMatrix u x i j) s := by
  have hfd : ContDiffOn ℝ k (fderiv ℝ u) s :=
    (hu.fderivWithin hs.uniqueDiffOn le_rfl).congr fun x hx => (fderivWithin_of_isOpen hs hx).symm
  have heq : (fun x => derivMatrix u x i j) =
      fun x => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m))
          (EuclideanSpace.single j (1 : ℝ))) (fderiv ℝ u x)) := funext fun x => by
    simp [derivMatrix_apply]
  rw [heq]
  exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp_contDiffOn
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace.single j (1 : ℝ))).contDiff.comp_contDiffOn hfd)

/-- The `i`-th cofactor row of a `C^{k+1}` map on an open set `s` is `C^k` on `s`. -/
theorem contDiffOn_fderivCofactorRow {k : ℕ∞}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : IsOpen s) (hu : ContDiffOn ℝ (k + 1) u s)
    (i : Fin (n + 1)) :
    ContDiffOn ℝ k (fderivCofactorRow u i) s := by
  rw [contDiffOn_piLp (p := 2)]
  intro j
  have hsub : (fun x => fderivCofactorRow u i x j) =
      fun x => (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) *
        ((Matrix.of (derivMatrix u x)).submatrix i.succAbove j.succAbove).det := funext fun x => by
    rw [fderivCofactorRow_apply, Matrix.adjugate_fin_succ_eq_det_submatrix]
  rw [hsub]
  refine contDiffOn_const.mul ?_
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply,
    Matrix.of_apply]
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
  exact contDiffOn_prod fun r _ =>
    contDiffOn_derivMatrix_apply hs hu (i.succAbove (σ r)) (j.succAbove r)

/-- The `i`-th cofactor row of a globally `C^{k+1}` map is `C^k`. -/
theorem contDiff_fderivCofactorRow {k : ℕ∞}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hu : ContDiff ℝ (k + 1) u) (i : Fin (n + 1)) :
    ContDiff ℝ k (fderivCofactorRow u i) :=
  contDiffOn_univ.mp (contDiffOn_fderivCofactorRow isOpen_univ hu.contDiffOn i)

/-- Mixed partial derivatives of `u` commute at any point where `u` is `C²`. -/
private theorem fderiv_derivMatrix_symm
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hu : ContDiffAt ℝ 2 u x)
    (r j₁ j₂ : Fin (n + 1)) :
    fderiv ℝ (fun y => derivMatrix u y r j₁) x (EuclideanSpace.single j₂ 1) =
      fderiv ℝ (fun y => derivMatrix u y r j₂) x (EuclideanSpace.single j₁ 1) := by
  have hfd1 : ∀ j : Fin (n + 1),
      fderiv ℝ (fun y => derivMatrix u y r j) x =
        ((EuclideanSpace.proj r : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (EuclideanSpace.single j (1 : ℝ)))).comp (fderiv ℝ (fderiv ℝ u) x) := fun j => by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have heq : (fun y => derivMatrix u y r j) =
        fun y => ((EuclideanSpace.proj r : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (EuclideanSpace.single j (1 : ℝ)))) (fderiv ℝ u y) := funext fun y => by
      simp [derivMatrix_apply]
    rw [heq]
    exact (ContinuousLinearMap.hasFDerivAt _ |>.comp x hdiff.hasFDerivAt).fderiv
  rw [hfd1 j₁, hfd1 j₂]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    EuclideanSpace.proj]
  exact congrArg (· r)
    (hu.isSymmSndFDerivAt (by norm_num) (EuclideanSpace.single j₂ 1) (EuclideanSpace.single j₁ 1))

/-- **The classical Piola identity.** At any point `x` where `u : ℝ^{n+1} → ℝ^{n+1}` is `C²`,
every cofactor row `fderivCofactorRow u i` is pointwise divergence-free:
`∑ j, ∂_j (fderivCofactorRow u i · j)(x) = 0`. -/
theorem sum_fderiv_fderivCofactorRow_eq_zero
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hu : ContDiffAt ℝ 2 u x) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1),
        fderiv ℝ (fun y => fderivCofactorRow u i y j) x (EuclideanSpace.single j 1) = 0 := by
  have hdiff : ∀ k l : Fin (n + 1),
      DifferentiableAt ℝ (fun y => (Matrix.of (derivMatrix u y))ᵀ k l) x := fun k l => by
    have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have heq : (fun y => (Matrix.of (derivMatrix u y))ᵀ k l) =
        fun y => ((EuclideanSpace.proj l : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (EuclideanSpace.single k (1 : ℝ)))) (fderiv ℝ u y) := funext fun y => by
      simp [Matrix.transpose_apply, Matrix.of_apply, derivMatrix_apply]
    rw [heq]
    exact (ContinuousLinearMap.differentiableAt _).comp x hfd
  have hcomm : ∀ j k l : Fin (n + 1),
      fderiv ℝ (fun y => (Matrix.of (derivMatrix u y))ᵀ k l) x (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y => (Matrix.of (derivMatrix u y))ᵀ j l) x (EuclideanSpace.single k 1) :=
    fun j k l => by
      simpa [Matrix.transpose_apply, Matrix.of_apply] using fderiv_derivMatrix_symm hu l k j
  have hpiola :=
    Matrix.sum_fderiv_adjugate_eq_zero_of_comm
      (A := fun y => (Matrix.of (derivMatrix u y))ᵀ)
      (e := fun j : Fin (n + 1) => EuclideanSpace.single j (1 : ℝ)) x hdiff hcomm i
  have heq_fn : ∀ j : Fin (n + 1),
      (fun y => fderivCofactorRow u i y j) =
        fun y => (Matrix.of (derivMatrix u y))ᵀ.adjugate i j := fun j => funext fun y => by
    rw [fderivCofactorRow_apply, ← Matrix.adjugate_transpose, Matrix.transpose_apply]
  simpa only [heq_fn] using hpiola

/-- **Pointwise norm bound for the `i`-th cofactor row.** For any map `u` and any row `i`,
`‖fderivCofactorRow u i x‖ ≤ (n + 1) * n! * ‖fderiv ℝ u x‖ ^ n`. -/
theorem norm_fderivCofactorRow_le
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖fderivCofactorRow u i x‖ ≤
      (n + 1 : ℝ) * (Nat.factorial n : ℝ) * ‖fderiv ℝ u x‖ ^ n := by
  have hentry : ∀ r k : Fin (n + 1), ‖Matrix.of (derivMatrix u x) r k‖ ≤ ‖fderiv ℝ u x‖ := by
    intro r k
    rw [Matrix.of_apply, derivMatrix_apply]
    calc ‖fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ)) r‖
        ≤ ‖fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ))‖ := PiLp.norm_apply_le _ r
      _ ≤ ‖fderiv ℝ u x‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ u x‖ := by simp [PiLp.norm_single]
  have hcomp_bd : ∀ j : Fin (n + 1),
      ‖fderivCofactorRow u i x j‖ ≤ (Nat.factorial n : ℝ) * ‖fderiv ℝ u x‖ ^ n := fun j => by
    simpa [fderivCofactorRow_apply] using
      Matrix.norm_adjugate_apply_le (A := Matrix.of (derivMatrix u x)) hentry j i
  calc ‖fderivCofactorRow u i x‖
      ≤ ∑ j : Fin (n + 1), ‖fderivCofactorRow u i x j‖ := by
        have hsq : ‖fderivCofactorRow u i x‖ ^ 2 =
            ∑ j : Fin (n + 1), ‖fderivCofactorRow u i x j‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
        have hle : ∑ j : Fin (n + 1), ‖fderivCofactorRow u i x j‖ ^ 2 ≤
            (∑ j : Fin (n + 1), ‖fderivCofactorRow u i x j‖) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _
        nlinarith [norm_nonneg (fderivCofactorRow u i x),
          Finset.sum_nonneg (s := Finset.univ) fun (j : Fin (n + 1)) _ =>
            norm_nonneg (fderivCofactorRow u i x j)]
    _ ≤ ∑ _j : Fin (n + 1), ((Nat.factorial n : ℝ) * ‖fderiv ℝ u x‖ ^ n) :=
        Finset.sum_le_sum fun j _ => hcomp_bd j
    _ = (n + 1 : ℝ) * (Nat.factorial n : ℝ) * ‖fderiv ℝ u x‖ ^ n := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        ring

end CofactorRow

end TauCeti
