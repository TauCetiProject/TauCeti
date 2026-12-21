/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.PDE.CompensatedCompactness.DivCurl
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# The Piola identity and the Coifman–Lions–Meyer–Semmes Jacobian estimate

This file proves the Piola identity for the cofactor vector of a `C²` map `u : ℝⁿ → ℝⁿ`
(`n ≥ 2`) and deduces the Coifman–Lions–Meyer–Semmes `H¹` maximal-function bound for the
Jacobian determinant `det ∇u`.

## Main results

* `TauCeti.fderivMatrix`: the Jacobian matrix `(∂_j u^i(x))_{i, j}` of a map
  `u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`.
* `TauCeti.cofactorVector`: the first-row cofactor vector `σ(x)` of `fderivMatrix u x`.
* `TauCeti.det_fderivMatrix_eq_inner_cofactorVector_gradient`: Laplace expansion
  `det (fderivMatrix u x) = ⟪cofactorVector u x, ∇ (fun y => u y 0) x⟫`.
* `TauCeti.sum_fderiv_cofactorVector_eq_zero`: the **Piola identity**
  `∑ j, ∂_j (cofactorVector u · j)(x) = 0` for every `C²` map `u` on `ℝ^{n+1}`.
* `TauCeti.isWeakDivFree_cofactorVector`: the cofactor vector of a `C²` map is weakly
  divergence-free.
* `TauCeti.norm_cofactorVector_le`: pointwise bound
  `‖cofactorVector u x‖ ≤ (n + 1) * n! * ‖fderiv ℝ u x‖ ^ n`.
* `TauCeti.exists_lintegral_smoothMaximalFunction_det_fderivMatrix_le`: for `n ≥ 1` (so
  dimension `n + 1 ≥ 2`) and `φ ∈ C_c¹(B(0, 1))` with `‖∇φ‖ ≤ M`, there is a finite constant
  `C = C(n, M)` such that every `C²` map `u : ℝ^{n+1} → ℝ^{n+1}` satisfies
  `∫⁻ x, M_φ(det ∇u)(x) ≤ C · ‖Du‖_{L^{n+1}}^{n+1}`.

## References

* R. Coifman, P.-L. Lions, Y. Meyer and S. Semmes, *Compensated compactness and Hardy spaces*,
  J. Math. Pures Appl. (9) 72 (1993), 247–286.
-/

public section

namespace TauCeti

open _root_.MeasureTheory Metric Module Set
open scoped ENNReal Gradient RealInnerProductSpace

section Definitions

variable {n : ℕ}

/-- The Jacobian matrix `(∂_j u^i(x))_{i, j}` of a map
`u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`. -/
noncomputable def fderivMatrix
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => fderiv ℝ (fun y => u y i) x (EuclideanSpace.single j 1)

/-- Entrywise unfolding lemma for `TauCeti.fderivMatrix`. -/
theorem fderivMatrix_apply
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    fderivMatrix u x i j = fderiv ℝ (fun y => u y i) x (EuclideanSpace.single j 1) := by
  rw [fderivMatrix]; rfl

/-- The first-row cofactor vector of the Jacobian matrix of `u : ℝ^{n+1} → ℝ^{n+1}`:
its `j`-th entry is `(-1)^j det (minor omitting row 0 and column j)`. -/
noncomputable def cofactorVector
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun j : Fin (n + 1) =>
    (-1 : ℝ) ^ (j : ℕ) * ((fderivMatrix u x).submatrix Fin.succ j.succAbove).det

/-- Componentwise unfolding lemma for `TauCeti.cofactorVector`. -/
theorem cofactorVector_apply
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    cofactorVector u x j =
      (-1 : ℝ) ^ (j : ℕ) * ((fderivMatrix u x).submatrix Fin.succ j.succAbove).det := by
  rw [cofactorVector]

/-- **Laplace expansion of the Jacobian determinant.** For any map `u`,
`det (fderivMatrix u x) = ⟪cofactorVector u x, ∇ (fun y => u y 0) x⟫`. -/
theorem det_fderivMatrix_eq_inner_cofactorVector_gradient
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (fderivMatrix u x).det = ⟪cofactorVector u x, ∇ (fun y => u y 0) x⟫ := by
  rw [Matrix.det_succ_row_zero, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, cofactorVector_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hgrad : ∇ (fun y => u y 0) x j = fderivMatrix u x 0 j := by
    have h1 : ⟪∇ (fun y => u y 0) x, EuclideanSpace.single j (1 : ℝ)⟫ =
        fderiv ℝ (fun y => u y 0) x (EuclideanSpace.single j 1) := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [fderivMatrix_apply, ← h1, EuclideanSpace.inner_single_right]
    simp
  rw [hgrad]
  ring

/-- Leibniz-sum representation of the `j`-th cofactor:
`cofactorVector u x j` equals the signed sum over `τ : Perm (Fin (n + 1))` with `τ 0 = j`
of `∏ i, ∂_{τ i.succ} u^{i.succ}(x)`. -/
private theorem cofactorVector_apply_eq_sum_perm
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    cofactorVector u x j =
      ∑ τ : Equiv.Perm (Fin (n + 1)),
        if τ 0 = j then
          (Equiv.Perm.sign τ : ℝ) * ∏ i : Fin n, fderivMatrix u x i.succ (τ i.succ)
        else 0 := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i k =>
      Fin.cases (if k = j then (1 : ℝ) else 0) (fun i' => fderivMatrix u x i'.succ k) i
  have hrow0 : A.det = cofactorVector u x j := by
    rw [Matrix.det_succ_row_zero, cofactorVector_apply]
    have hsub : ∀ k : Fin (n + 1),
        A.submatrix Fin.succ k.succAbove = (fderivMatrix u x).submatrix Fin.succ k.succAbove := by
      intro k; ext i l; simp [A]
    simp only [hsub, A, Matrix.of_apply, Fin.cases_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [← hrow0, ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Matrix.transpose_apply, A, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
    Units.smul_def, zsmul_eq_mul]
  split_ifs with hτ
  · simp
  · simp

/-- Componentwise `C^k` regularity of a map into `EuclideanSpace ℝ (Fin m)`. -/
private theorem contDiff_coord {m : ℕ} {k : ℕ∞}
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hu : ContDiff ℝ k u) (i : Fin m) :
    ContDiff ℝ k (fun y => u y i) :=
  ((contDiff_piLp (p := 2)).1 hu) i

/-- Each entry of `fderivMatrix u` is `C¹` when `u` is `C²`. -/
private theorem contDiff_fderivMatrix_entry {m : ℕ}
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hu : ContDiff ℝ 2 u)
    (i j : Fin m) :
    ContDiff ℝ 1 (fun y => fderivMatrix u y i j) := by
  have hcd : ContDiff ℝ 1 (fderiv ℝ (fun y => u y i)) :=
    (contDiff_coord hu i).fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp hcd

/-- The cofactor vector of a `C²` map is `C¹`. -/
theorem contDiff_cofactorVector
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (cofactorVector u) := by
  rw [contDiff_piLp (p := 2)]
  intro j
  simp only [cofactorVector_apply_eq_sum_perm]
  refine ContDiff.sum fun τ _ => ?_
  split_ifs
  · refine contDiff_const.mul ?_
    have hprod : ∀ s : Finset (Fin n),
        ContDiff ℝ 1 (fun y => ∏ i ∈ s, fderivMatrix u y i.succ (τ i.succ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (contDiff_const (c := (1 : ℝ)))
      | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (contDiff_fderivMatrix_entry hu a.succ (τ a.succ)).mul ih
    exact hprod Finset.univ
  · exact contDiff_const

/-- Helper: differentiate the Leibniz-sum formula for `cofactorVector u · j` along `e_j`. -/
private theorem fderiv_cofactorVector_apply
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    fderiv ℝ (fun y => cofactorVector u y j) x (EuclideanSpace.single j 1) =
      ∑ τ : Equiv.Perm (Fin (n + 1)),
        if τ 0 = j then
          (Equiv.Perm.sign τ : ℝ) *
            ∑ k : Fin n,
              fderiv ℝ (fun y => fderivMatrix u y k.succ (τ k.succ)) x
                (EuclideanSpace.single j 1) *
              ∏ i ∈ Finset.univ.erase k, fderivMatrix u x i.succ (τ i.succ)
        else 0 := by
  -- Rewrite the `j`-th cofactor as a Leibniz sum and differentiate term by term.
  have hfun : (fun y => cofactorVector u y j) =
      fun y => ∑ τ : Equiv.Perm (Fin (n + 1)),
        if τ 0 = j then
          (Equiv.Perm.sign τ : ℝ) * ∏ i : Fin n, fderivMatrix u y i.succ (τ i.succ)
        else 0 := funext fun y => cofactorVector_apply_eq_sum_perm u y j
  rw [hfun]
  have hterm : ∀ τ : Equiv.Perm (Fin (n + 1)),
      HasFDerivAt
        (fun y => if τ 0 = j then
          (Equiv.Perm.sign τ : ℝ) * ∏ i : Fin n, fderivMatrix u y i.succ (τ i.succ)
        else 0)
        (if τ 0 = j then
          (Equiv.Perm.sign τ : ℝ) •
            ∑ k : Fin n,
              (∏ i ∈ Finset.univ.erase k, fderivMatrix u x i.succ (τ i.succ)) •
                fderiv ℝ (fun y => fderivMatrix u y k.succ (τ k.succ)) x
        else 0) x := fun τ => by
    split_ifs with hτ
    · have hprod : HasFDerivAt
          (fun y => ∏ i : Fin n, fderivMatrix u y i.succ (τ i.succ))
          (∑ k : Fin n,
            (∏ i ∈ Finset.univ.erase k, fderivMatrix u x i.succ (τ i.succ)) •
              fderiv ℝ (fun y => fderivMatrix u y k.succ (τ k.succ)) x) x :=
        HasFDerivAt.finsetProd fun i _ =>
          ((contDiff_fderivMatrix_entry hu i.succ (τ i.succ)).differentiable
            one_ne_zero x).hasFDerivAt
      exact hprod.const_mul _
    · exact hasFDerivAt_const _ _
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun τ _ => hterm τ
  rw [hsum.fderiv]
  have happly_sum : ∀ {ι : Type} (s : Finset ι)
      (g : ι → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin (n + 1))),
      (∑ i ∈ s, g i) v = ∑ i ∈ s, g i v := fun s g v =>
    map_sum (ContinuousLinearMap.apply ℝ ℝ v) g s
  refine (happly_sum Finset.univ _ _).trans (Finset.sum_congr rfl fun τ _ => ?_)
  split_ifs
  · refine (map_smul (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ)))
        (Equiv.Perm.sign τ : ℝ) _).trans ?_
    rw [smul_eq_mul]
    refine congrArg ((Equiv.Perm.sign τ : ℝ) * ·)
      ((happly_sum Finset.univ _ _).trans (Finset.sum_congr rfl fun k _ => ?_))
    refine (map_smul (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))) _ _).trans ?_
    rw [smul_eq_mul, ContinuousLinearMap.apply_apply, mul_comm]
  · simp

/-- Helper: symmetry of mixed partial derivatives of `u` (Schwarz's theorem). -/
private theorem fderiv_fderivMatrix_symm
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (r j₁ j₂ : Fin (n + 1)) :
    fderiv ℝ (fun y => fderivMatrix u y r j₁) x (EuclideanSpace.single j₂ 1) =
      fderiv ℝ (fun y => fderivMatrix u y r j₂) x (EuclideanSpace.single j₁ 1) := by
  have hcd : ContDiffAt ℝ 2 (fun y => u y r) x := (contDiff_coord hu r).contDiffAt
  have hfd1 : ∀ j : Fin (n + 1),
      fderiv ℝ (fun y => fderivMatrix u y r j) x =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ (fun y => u y r)) x) := fun j => by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun y => u y r)) x :=
      ((contDiff_coord hu r).fderiv_right (by norm_num)).differentiable one_ne_zero x
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
  rw [hfd1 j₁, hfd1 j₂]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hcd.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single j₂ 1)
    (EuclideanSpace.single j₁ 1)

/-- **The Piola identity.** For every `C²` map `u : ℝ^{n+1} → ℝ^{n+1}` and every point `x`,
the classical divergence of the first-row cofactor vector vanishes:
`∑ j, ∂_j (cofactorVector u · j)(x) = 0`. -/
theorem sum_fderiv_cofactorVector_eq_zero
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ j : Fin (n + 1),
      fderiv ℝ (fun y => cofactorVector u y j) x (EuclideanSpace.single j 1) = 0 := by
  -- Differentiate each cofactor component and collapse the sum over `j = τ 0`.
  simp_rw [fderiv_cofactorVector_apply hu x]
  rw [Finset.sum_comm]
  have hcollapse : ∀ τ : Equiv.Perm (Fin (n + 1)),
      (∑ j : Fin (n + 1),
        if τ 0 = j then
          (Equiv.Perm.sign τ : ℝ) *
            ∑ k : Fin n,
              fderiv ℝ (fun y => fderivMatrix u y k.succ (τ k.succ)) x
                (EuclideanSpace.single j 1) *
              ∏ i ∈ Finset.univ.erase k, fderivMatrix u x i.succ (τ i.succ)
        else 0) =
      ∑ k : Fin n,
        (Equiv.Perm.sign τ : ℝ) *
          (fderiv ℝ (fun y => fderivMatrix u y k.succ (τ k.succ)) x
              (EuclideanSpace.single (τ 0) 1) *
            ∏ i ∈ Finset.univ.erase k, fderivMatrix u x i.succ (τ i.succ)) := fun τ => by
    rw [Finset.sum_eq_single (τ 0)]
    · simp [Finset.mul_sum]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcollapse]
  rw [Finset.sum_comm]
  -- For each `k`, the involution `τ ↦ τ * swap 0 k.succ` negates every summand by Schwarz.
  refine Finset.sum_eq_zero fun k _ => ?_
  set F : Equiv.Perm (Fin (n + 1)) → ℝ := fun τ =>
    (Equiv.Perm.sign τ : ℝ) *
      (fderiv ℝ (fun y => fderivMatrix u y k.succ (τ k.succ)) x
          (EuclideanSpace.single (τ 0) 1) *
        ∏ i ∈ Finset.univ.erase k, fderivMatrix u x i.succ (τ i.succ))
  have hneg : ∀ τ : Equiv.Perm (Fin (n + 1)), F (τ * Equiv.swap 0 k.succ) = -F τ := fun τ => by
    have hsign : (Equiv.Perm.sign (τ * Equiv.swap 0 k.succ) : ℝ) = -(Equiv.Perm.sign τ : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap (Fin.succ_ne_zero k).symm]; push_cast; ring
    have hprod_eq :
        ∏ i ∈ Finset.univ.erase k, fderivMatrix u x i.succ ((τ * Equiv.swap 0 k.succ) i.succ) =
          ∏ i ∈ Finset.univ.erase k, fderivMatrix u x i.succ (τ i.succ) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have h2 : i.succ ≠ k.succ := Fin.succ_injective _ |>.ne (Finset.ne_of_mem_erase hi)
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) h2]
    have h0 : (τ * Equiv.swap 0 k.succ) 0 = τ k.succ := by simp
    have hk : (τ * Equiv.swap 0 k.succ) k.succ = τ 0 := by simp
    have hsymm := fderiv_fderivMatrix_symm hu x k.succ (τ 0) (τ k.succ)
    simp only [F, hsign, h0, hk, hprod_eq, hsymm]
    ring
  have hsum_eq : ∑ τ : Equiv.Perm (Fin (n + 1)), F τ = ∑ τ : Equiv.Perm (Fin (n + 1)), -F τ := by
    conv_lhs =>
      rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap (0 : Fin (n + 1)) k.succ)) F]
    exact Finset.sum_congr rfl fun τ _ => hneg τ
  rw [Finset.sum_neg_distrib] at hsum_eq
  linarith

/-- The cofactor vector of a `C²` map `u : ℝ^{n+1} → ℝ^{n+1}` is weakly divergence-free. -/
theorem isWeakDivFree_cofactorVector
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} (hu : ContDiff ℝ 2 u) :
    IsWeakDivFree (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (cofactorVector u) := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  refine isWeakDivFree_of_sum_inner_fderiv_eq_zero b (contDiff_cofactorVector hu) fun x => ?_
  have hproj : ∀ j : Fin (n + 1),
      ⟪fderiv ℝ (cofactorVector u) x (b j), b j⟫ =
        fderiv ℝ (fun y => cofactorVector u y j) x (EuclideanSpace.single j 1) := fun j => by
    have hbj : b j = EuclideanSpace.single j (1 : ℝ) := by
      simp [b, EuclideanSpace.basisFun_apply]
    rw [hbj]
    have hcomp : fderiv ℝ (fun y => cofactorVector u y j) x =
        (PiLp.proj (p := 2) (fun _ : Fin (n + 1) => ℝ) j).comp (fderiv ℝ (cofactorVector u) x) :=
      ((PiLp.proj (p := 2) (fun _ : Fin (n + 1) => ℝ) j).hasFDerivAt.comp x
        ((contDiff_cofactorVector hu).differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      EuclideanSpace.inner_single_right]
    simp
  simp_rw [hproj]
  exact sum_fderiv_cofactorVector_eq_zero hu x

/-- Pointwise bound on the cofactor vector in terms of `‖fderiv ℝ u x‖ ^ n`. -/
theorem norm_cofactorVector_le
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖cofactorVector u x‖ ≤
      ((n + 1 : ℝ) * (Nat.factorial n : ℝ)) * ‖fderiv ℝ u x‖ ^ n := by
  -- Bound each Jacobian matrix entry by `‖fderiv ℝ u x‖`.
  have hentry : ∀ i j : Fin (n + 1), |fderivMatrix u x i j| ≤ ‖fderiv ℝ u x‖ := fun i j => by
    have hcomp : fderiv ℝ (fun y => u y i) x =
        (PiLp.proj (p := 2) (fun _ : Fin (n + 1) => ℝ) i).comp (fderiv ℝ u x) :=
      ((PiLp.proj (p := 2) (fun _ : Fin (n + 1) => ℝ) i).hasFDerivAt.comp x
        (hu.differentiable (by norm_num) x).hasFDerivAt).fderiv
    rw [fderivMatrix_apply, hcomp, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    calc |fderiv ℝ u x (EuclideanSpace.single j 1) i|
        = ‖fderiv ℝ u x (EuclideanSpace.single j 1) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖fderiv ℝ u x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ u x‖ := by simp [PiLp.norm_single]
  -- Bound each `n × n` minor determinant by `n! * ‖fderiv ℝ u x‖ ^ n`.
  have hcomp_bd : ∀ j : Fin (n + 1),
      |cofactorVector u x j| ≤ (Nat.factorial n : ℝ) * ‖fderiv ℝ u x‖ ^ n := fun j => by
    rw [cofactorVector_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Matrix.det_apply']
    simp only [Matrix.submatrix_apply]
    calc |∑ σ : Equiv.Perm (Fin n),
            (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, fderivMatrix u x (σ i).succ (j.succAbove i)|
        ≤ ∑ σ : Equiv.Perm (Fin n),
            |(Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, fderivMatrix u x (σ i).succ (j.succAbove i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), ‖fderiv ℝ u x‖ ^ n := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [abs_mul, hsign, one_mul, Finset.abs_prod]
          calc ∏ i : Fin n, |fderivMatrix u x (σ i).succ (j.succAbove i)|
              ≤ ∏ _i : Fin n, ‖fderiv ℝ u x‖ := by gcongr with i _; exact hentry _ _
            _ = ‖fderiv ℝ u x‖ ^ n := by simp
      _ = (Nat.factorial n : ℝ) * ‖fderiv ℝ u x‖ ^ n := by simp [Fintype.card_perm]
  -- Combine the `n + 1` components via `‖v‖₂ ≤ ∑ j, ‖v j‖`.
  calc ‖cofactorVector u x‖
      ≤ ∑ j : Fin (n + 1), ‖cofactorVector u x j‖ := by
        have hsq : ‖cofactorVector u x‖ ^ 2 = ∑ j : Fin (n + 1), ‖cofactorVector u x j‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
        have hle : ∑ j : Fin (n + 1), ‖cofactorVector u x j‖ ^ 2 ≤
            (∑ j : Fin (n + 1), ‖cofactorVector u x j‖) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _
        nlinarith [norm_nonneg (cofactorVector u x),
          Finset.sum_nonneg (s := Finset.univ) fun (j : Fin (n + 1)) _ =>
            norm_nonneg (cofactorVector u x j)]
    _ ≤ ∑ _j : Fin (n + 1), (Nat.factorial n : ℝ) * ‖fderiv ℝ u x‖ ^ n := by
        refine Finset.sum_le_sum fun j _ => ?_
        simpa [Real.norm_eq_abs] using hcomp_bd j
    _ = ((n + 1 : ℝ) * (Nat.factorial n : ℝ)) * ‖fderiv ℝ u x‖ ^ n := by
        simp [mul_assoc]

/-- `L^((n+1)/n)` bound for the cofactor vector in terms of `‖fderiv ℝ u‖_{L^{n+1}}^n`. -/
theorem eLpNorm_cofactorVector_le (hn : 1 ≤ n)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} (hu : ContDiff ℝ 2 u) :
    eLpNorm (cofactorVector u) (ENNReal.ofReal ((n + 1 : ℝ) / (n : ℝ))) volume ≤
      ENNReal.ofReal ((n + 1 : ℝ) * (Nat.factorial n : ℝ)) *
        eLpNorm (fderiv ℝ u) (ENNReal.ofReal (n + 1 : ℝ)) volume ^ n := by
  -- Raise the pointwise cofactor bound to the power `p = (n + 1) / n` and integrate.
  set p : ℝ := (n + 1 : ℝ) / (n : ℝ)
  set K : ℝ := (n + 1 : ℝ) * (Nat.factorial n : ℝ)
  have hp_pos : 0 < p := div_pos (by positivity) (by exact_mod_cast hn)
  have hp'_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hfu_meas : AEStronglyMeasurable (fderiv ℝ u) volume :=
    (hu.continuous_fderiv two_ne_zero).aestronglyMeasurable
  have hσ_meas : AEStronglyMeasurable (cofactorVector u) volume :=
    (contDiff_cofactorVector hu).continuous.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top hσ_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top hfu_meas,
    ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal hp'_pos.le, one_div, one_div]
  have hpt : ∀ x, ‖cofactorVector u x‖ₑ ^ p ≤
      ENNReal.ofReal K ^ p * ‖fderiv ℝ u x‖ₑ ^ (n + 1 : ℝ) := fun x => by
    have h2 : ‖cofactorVector u x‖ₑ ≤ ENNReal.ofReal K * ‖fderiv ℝ u x‖ₑ ^ n := by
      simp only [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hK0]
      exact ENNReal.ofReal_le_ofReal (norm_cofactorVector_le hu x)
    calc ‖cofactorVector u x‖ₑ ^ p
        ≤ (ENNReal.ofReal K * ‖fderiv ℝ u x‖ₑ ^ n) ^ p := by gcongr
      _ = ENNReal.ofReal K ^ p * (‖fderiv ℝ u x‖ₑ ^ n) ^ p :=
          ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
      _ = ENNReal.ofReal K ^ p * ‖fderiv ℝ u x‖ₑ ^ (n + 1 : ℝ) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; congr 2; simp only [p]; field_simp
  calc (∫⁻ x, ‖cofactorVector u x‖ₑ ^ p ∂volume) ^ p⁻¹
      ≤ (∫⁻ x, ENNReal.ofReal K ^ p * ‖fderiv ℝ u x‖ₑ ^ (n + 1 : ℝ) ∂volume) ^ p⁻¹ := by
        gcongr with x; exact hpt x
    _ = (ENNReal.ofReal K ^ p * ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (n + 1 : ℝ) ∂volume) ^ p⁻¹ := by
        rw [lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)]
    _ = (ENNReal.ofReal K ^ p) ^ p⁻¹ *
          (∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (n + 1 : ℝ) ∂volume) ^ p⁻¹ :=
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp_pos.le)
    _ = ENNReal.ofReal K *
          ((∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (n + 1 : ℝ) ∂volume) ^ ((n + 1 : ℝ)⁻¹)) ^ n := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp_pos.ne', ENNReal.rpow_one,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 2; simp only [p]; field_simp

/-- Helper: the `L^{n+1}` norm of `∇(u · 0)` is at most that of `fderiv ℝ u`. -/
private theorem eLpNorm_gradient_coord_zero_le
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} (hu : ContDiff ℝ 2 u) :
    eLpNorm (∇ (fun z => u z 0)) (ENNReal.ofReal (n + 1 : ℝ)) volume ≤
      eLpNorm (fderiv ℝ u) (ENNReal.ofReal (n + 1 : ℝ)) volume := by
  refine eLpNorm_mono ((contDiff_coord hu 0).continuous_gradient two_ne_zero).aestronglyMeasurable
    fun x => ?_
  rw [norm_gradient_eq_norm_fderiv]
  have hcomp : fderiv ℝ (fun y => u y 0) x =
      (PiLp.proj (p := 2) (fun _ : Fin (n + 1) => ℝ) 0).comp (fderiv ℝ u x) :=
    ((PiLp.proj (p := 2) (fun _ : Fin (n + 1) => ℝ) 0).hasFDerivAt.comp x
      (hu.differentiable (by norm_num) x).hasFDerivAt).fderiv
  rw [hcomp]
  calc ‖(PiLp.proj (p := 2) (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))).comp (fderiv ℝ u x)‖
      ≤ ‖PiLp.proj (p := 2) (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))‖ * ‖fderiv ℝ u x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖fderiv ℝ u x‖ := by
        gcongr
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          simpa using PiLp.norm_apply_le v (0 : Fin (n + 1))
    _ = ‖fderiv ℝ u x‖ := one_mul _

/-- **The Coifman–Lions–Meyer–Semmes Jacobian estimate in `H¹` (maximal-function form).**
For `n ≥ 1` (dimension `n + 1 ≥ 2`) and `φ ∈ C_c¹(B(0, 1))` with `‖∇φ‖ ≤ M`, there exists a
finite constant `C = C(n, M)` such that every `C²` map
`u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))` satisfies

`∫⁻ x, M_φ(det ∇u)(x) ≤ C · ‖Du‖_{L^{n+1}}^{n+1}`. -/
theorem exists_lintegral_smoothMaximalFunction_det_fderivMatrix_le
    (hn : 1 ≤ n) {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ ball 0 1) {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))},
        ContDiff ℝ 2 u →
        ∫⁻ x, smoothMaximalFunction (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) φ
            (fun y => (fderivMatrix u y).det) x ∂volume ≤
          C * eLpNorm (fderiv ℝ u) (ENNReal.ofReal (n + 1 : ℝ)) volume ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdim : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  set p : ℝ := (n + 1 : ℝ) / (n : ℝ)
  have hp : p.HolderConjugate (n + 1 : ℝ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hn_pos).2 (by linarith), ?_⟩
    simp only [p]; field_simp
  obtain ⟨C₁, hC₁_ne, hC₁⟩ :=
    exists_lintegral_smoothMaximalFunction_inner_gradient_le
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) hdim hp hφ hsupp hM
  set K : ℝ := (n + 1 : ℝ) * (Nat.factorial n : ℝ)
  refine ⟨C₁ * ENNReal.ofReal K, ENNReal.mul_ne_top hC₁_ne ENNReal.ofReal_ne_top, fun {u} hu => ?_⟩
  have hdet_eq :
      (fun y => (fderivMatrix u y).det) =
        fun y => ⟪cofactorVector u y, ∇ (fun z => u z 0) y⟫ :=
    funext fun y => det_fderivMatrix_eq_inner_cofactorVector_gradient u y
  rw [hdet_eq]
  have hmain := hC₁ (contDiff_cofactorVector hu).continuous.locallyIntegrable
    (isWeakDivFree_cofactorVector hu) ((contDiff_coord hu 0).of_le one_le_two)
  have hσ_norm := eLpNorm_cofactorVector_le hn hu
  have hgrad0_norm := eLpNorm_gradient_coord_zero_le hu
  calc ∫⁻ x, smoothMaximalFunction volume φ
          (fun y => ⟪cofactorVector u y, ∇ (fun z => u z 0) y⟫) x ∂volume
      ≤ C₁ * eLpNorm (cofactorVector u) (ENNReal.ofReal p) volume *
          eLpNorm (∇ (fun z => u z 0)) (ENNReal.ofReal (n + 1 : ℝ)) volume := hmain
    _ ≤ C₁ * (ENNReal.ofReal K * eLpNorm (fderiv ℝ u) (ENNReal.ofReal (n + 1 : ℝ)) volume ^ n) *
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal (n + 1 : ℝ)) volume := by gcongr
    _ = C₁ * ENNReal.ofReal K *
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal (n + 1 : ℝ)) volume ^ (n + 1) := by
        rw [pow_succ]; ring

end Definitions

end TauCeti
