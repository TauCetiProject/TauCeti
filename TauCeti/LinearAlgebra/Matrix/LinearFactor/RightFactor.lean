/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Polynomial.RightDiv
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.Ideal
import TauCeti.LinearAlgebra.Matrix.Charpoly.Separable
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Residue.Kernel

/-!
# Kernel-line right linear factors of matrix polynomials

For a square matrix polynomial `A : Matrix n n R[X]` over a commutative ring `R`, identifying
`Matrix n n R[X]` with `(Matrix n n R)[X]` via `matPolyEquiv` turns right evaluation at a matrix
`B : Matrix n n R` (`Matrix.evalRight`) and right Euclidean division by `charmatrix B = z I - B`
(`Matrix.divByCharmatrix`) into polynomial evaluation and `Polynomial.divByMonicRight`.

When `B = V * diagonal a * V⁻¹` for an invertible matrix `V` and eigenvalues `a : n → R`, right
evaluation of `A` at `B` vanishes if and only if each column `j` of `V` lies in the kernel of
`A(a j)`. Consequently `B` is invariant under scaling the columns of `V` by units. Over a field
`K`, if each `a j` is a simple eigenvalue with one-dimensional kernel `ker A(a j)`, then `(B, D)`
in `A = D * charmatrix B` with `charpoly B = ∏ j, (X - C (a j))` is unique, and each kernel line is
spanned by a nonzero column of `A(a j).adjugate`.

## Main definitions

* `Matrix.evalRight`: right evaluation of a matrix polynomial `A` at a matrix `B`.
* `Matrix.divByCharmatrix`: right quotient of `A` by `charmatrix B`.

## Main results

* `Matrix.divByCharmatrix_mul_add_evalRight`, `Matrix.exists_mul_charmatrix_iff_evalRight_eq_zero`:
  characterization of right divisibility by `charmatrix B`.
* `Matrix.exists_mul_charmatrix_conj_diagonal_iff`: `A` has right factor
  `charmatrix (V * diagonal a * V⁻¹)` if and only if column `j` of `V` lies in `ker A(a j)`.
* `Matrix.finrank_ker_eval_eq_one_of_rootMultiplicity_eq_one`: a simple root of `det A` has a
  one-dimensional kernel.
* `Matrix.eq_and_eq_of_mul_charmatrix_eq_of_finrank_ker_eq_one`,
  `Matrix.existsUnique_rightFactor_of_kernelMatrix`: uniqueness of the kernel-line right factor and
  its monic/polynomial quotient.
* `Matrix.adjugate_ne_zero_of_finrank_ker_eq_one`,
  `Matrix.exists_adjugate_col_mem_ker_ne_zero`, `Matrix.conj_diagonal_eq_det_inv_smul_adjugate`:
  explicit adjugate formulas for the kernel-line generators and the right factor.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*,
  Ann. of Math. **160** (2004), Lemmas 3.11, 4.2–4.3, and Proposition 4.8.
-/

public section

open Polynomial

namespace Matrix

section RightEvalDiv

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Right evaluation of a matrix polynomial `A = ∑ k, A_k z^k` at a matrix `B`, defined as
`∑ k, A_k * B^k` via `matPolyEquiv`. -/
noncomputable def evalRight (A : Matrix n n R[X]) (B : Matrix n n R) : Matrix n n R :=
  (matPolyEquiv A).eval B

/-- Unfolding lemma for `Matrix.evalRight`. -/
theorem evalRight_def (A : Matrix n n R[X]) (B : Matrix n n R) :
    A.evalRight B = (matPolyEquiv A).eval B := (rfl)

/-- Right evaluation of the zero matrix polynomial is zero. -/
@[simp]
theorem evalRight_zero (B : Matrix n n R) : (0 : Matrix n n R[X]).evalRight B = 0 := by
  simp [evalRight]

/-- Right evaluation is additive. -/
@[simp]
theorem evalRight_add (A₁ A₂ : Matrix n n R[X]) (B : Matrix n n R) :
    (A₁ + A₂).evalRight B = A₁.evalRight B + A₂.evalRight B := by
  simp [evalRight]

/-- Right evaluation respects subtraction. -/
@[simp]
theorem evalRight_sub (A₁ A₂ : Matrix n n R[X]) (B : Matrix n n R) :
    (A₁ - A₂).evalRight B = A₁.evalRight B - A₂.evalRight B := by
  simp [evalRight]

/-- Right evaluation of a constant matrix polynomial is the matrix itself. -/
@[simp]
theorem evalRight_map_C (M B : Matrix n n R) : (M.map C).evalRight B = M := by
  simp [evalRight]

/-- Left multiplication by a constant matrix commutes with right evaluation. -/
theorem evalRight_map_C_mul (L : Matrix n n R) (A : Matrix n n R[X]) (B : Matrix n n R) :
    (L.map C * A).evalRight B = L * A.evalRight B := by
  simp [evalRight, eval_C_mul]

/-- Right evaluation at a scalar matrix `r • 1` is entrywise polynomial evaluation at `r`. -/
theorem evalRight_scalar (A : Matrix n n R[X]) (r : R) :
    A.evalRight (scalar n r) = A.map (eval r) := by
  rw [evalRight, matPolyEquiv_eval_eq_map]

/-- Right evaluation of `D * charmatrix B` at `B` vanishes. -/
@[simp]
theorem evalRight_mul_charmatrix_self (D : Matrix n n R[X]) (B : Matrix n n R) :
    (D * charmatrix B).evalRight B = 0 := by
  rw [evalRight, map_mul, matPolyEquiv_charmatrix, eval_mul_X_sub_C]

/-- Right quotient of a matrix polynomial `A` by `charmatrix B = z I - B`. -/
noncomputable def divByCharmatrix (A : Matrix n n R[X]) (B : Matrix n n R) : Matrix n n R[X] :=
  matPolyEquiv.symm ((matPolyEquiv A).divByMonicRight (X - C B))

/-- Unfolding lemma for `Matrix.divByCharmatrix`. -/
theorem divByCharmatrix_def (A : Matrix n n R[X]) (B : Matrix n n R) :
    A.divByCharmatrix B = matPolyEquiv.symm ((matPolyEquiv A).divByMonicRight (X - C B)) := (rfl)

/-- Right Euclidean division by `charmatrix B`:
`A.divByCharmatrix B * charmatrix B + (A.evalRight B).map C = A`. -/
theorem divByCharmatrix_mul_add_evalRight (A : Matrix n n R[X]) (B : Matrix n n R) :
    A.divByCharmatrix B * charmatrix B + (A.evalRight B).map C = A := by
  apply matPolyEquiv.injective
  rw [map_add, map_mul, matPolyEquiv_map_C, matPolyEquiv_charmatrix, divByCharmatrix,
    AlgEquiv.apply_symm_apply, evalRight, add_comm, ← modByMonicRight_X_sub_C_eq_C_eval,
    modByMonicRight_add_div]

/-- A matrix polynomial `A` has `charmatrix B` as a right factor if and only if
`A.evalRight B = 0`. -/
theorem exists_mul_charmatrix_iff_evalRight_eq_zero (A : Matrix n n R[X]) (B : Matrix n n R) :
    (∃ D, A = D * charmatrix B) ↔ A.evalRight B = 0 := by
  refine ⟨?_, fun h => ⟨A.divByCharmatrix B, ?_⟩⟩
  · rintro ⟨D, rfl⟩
    exact evalRight_mul_charmatrix_self D B
  · have hdiv := divByCharmatrix_mul_add_evalRight A B
    rw [h, Matrix.map_zero _ C_0, add_zero] at hdiv
    exact hdiv.symm

/-- If `A.evalRight B = 0`, then `A.divByCharmatrix B * charmatrix B = A`. -/
theorem divByCharmatrix_mul_charmatrix_eq {A : Matrix n n R[X]} {B : Matrix n n R}
    (h : A.evalRight B = 0) : A.divByCharmatrix B * charmatrix B = A := by
  have hdiv := divByCharmatrix_mul_add_evalRight A B
  rwa [h, Matrix.map_zero _ C_0, add_zero] at hdiv

/-- Right division by `charmatrix B` cancels right multiplication by `charmatrix B`. -/
@[simp]
theorem mul_divByCharmatrix_cancel (D : Matrix n n R[X]) (B : Matrix n n R) :
    (D * charmatrix B).divByCharmatrix B = D := by
  apply matPolyEquiv.injective
  simp only [divByCharmatrix, AlgEquiv.apply_symm_apply, map_mul, matPolyEquiv_charmatrix]
  exact mul_divByMonicRight_cancel_right (matPolyEquiv D) (monic_X_sub_C B)

/-- Explicit coefficient formula for `A.divByCharmatrix B`. -/
theorem coeff_divByCharmatrix (A : Matrix n n R[X]) (B : Matrix n n R) (i j : n) (k : ℕ) :
    (A.divByCharmatrix B i j).coeff k =
      (∑ m ∈ Finset.Icc (k + 1) (matPolyEquiv A).natDegree,
        (matPolyEquiv A).coeff m * B ^ (m - (k + 1))) i j := by
  rw [divByCharmatrix, matPolyEquiv_symm_apply_coeff, coeff_divByMonicRight_X_sub_C]

/-- Dividing a matrix polynomial on the right by `charmatrix B` preserves its leading
coefficient. -/
theorem leadingCoeff_matPolyEquiv_divByCharmatrix {A : Matrix n n R[X]} {B : Matrix n n R}
    (heval : A.evalRight B = 0) :
    (matPolyEquiv (A.divByCharmatrix B)).leadingCoeff = (matPolyEquiv A).leadingCoeff := by
  have hmul : matPolyEquiv (A.divByCharmatrix B) * (X - C B) = matPolyEquiv A := by
    rw [← matPolyEquiv_charmatrix, ← map_mul, divByCharmatrix_mul_charmatrix_eq heval]
  rw [← hmul, leadingCoeff_mul_monic (monic_X_sub_C B)]

/-- Dividing a monic matrix polynomial on the right by `charmatrix B` preserves monicity. -/
theorem monic_matPolyEquiv_divByCharmatrix {A : Matrix n n R[X]} {B : Matrix n n R}
    (hA : (matPolyEquiv A).Monic) (heval : A.evalRight B = 0) :
    (matPolyEquiv (A.divByCharmatrix B)).Monic := by
  rw [Monic, leadingCoeff_matPolyEquiv_divByCharmatrix heval, hA.leadingCoeff]

/-- Dividing a nonzero matrix polynomial on the right by `charmatrix B` decreases the polynomial
degree by `1`. -/
theorem natDegree_matPolyEquiv_divByCharmatrix {A : Matrix n n R[X]} {B : Matrix n n R}
    (hA : A ≠ 0) (heval : A.evalRight B = 0) :
    (matPolyEquiv (A.divByCharmatrix B)).natDegree + 1 = (matPolyEquiv A).natDegree := by
  have hA' : matPolyEquiv A ≠ 0 := by simpa using hA
  have : Nontrivial (Matrix n n R) := Nontrivial.of_polynomial_ne hA'
  have hmul : matPolyEquiv (A.divByCharmatrix B) * (X - C B) = matPolyEquiv A := by
    rw [← matPolyEquiv_charmatrix, ← map_mul, divByCharmatrix_mul_charmatrix_eq heval]
  have hD0 : matPolyEquiv (A.divByCharmatrix B) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact hA (matPolyEquiv.injective (by simpa using hmul.symm))
  rw [← hmul, ← (monic_X_sub_C B).natDegree_mul_comm, (monic_X_sub_C B).natDegree_mul' hD0,
    natDegree_X_sub_C, add_comm]

/-- Left multiplication by a constant matrix commutes with right division by `charmatrix B`. -/
theorem divByCharmatrix_map_C_mul (L : Matrix n n R) (A : Matrix n n R[X]) (B : Matrix n n R) :
    (L.map C * A).divByCharmatrix B = L.map C * A.divByCharmatrix B := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  apply matPolyEquiv.injective
  have hu := (div_modByMonicRight_unique (p := matPolyEquiv (L.map C * A))
    (matPolyEquiv (L.map C * A.divByCharmatrix B))
    (matPolyEquiv ((L * A.evalRight B).map C)) (monic_X_sub_C B) ⟨?_, ?_⟩).1
  · simpa [divByCharmatrix] using hu.symm
  · rw [← matPolyEquiv_charmatrix, ← map_mul, ← map_add]
    congr 1
    have hmap : (L * A.evalRight B).map C = L.map C * (A.evalRight B).map C :=
      (map_mul C.mapMatrix L (A.evalRight B)).symm ▸ rfl
    rw [hmap, mul_assoc, ← mul_add, add_comm ((A.evalRight B).map C),
      divByCharmatrix_mul_add_evalRight]
  · rw [matPolyEquiv_map_C, degree_X_sub_C]
    exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr Nat.zero_lt_one)

end RightEvalDiv

section KernelDiagonal

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Right evaluation at `V * diagonal a * V⁻¹` multiplied on the right by `V` evaluates `A` at
`a j` on column `j` of `V`. -/
theorem evalRight_conj_diagonal_mul_apply (A : Matrix n n R[X]) (V : GL n R) (a : n → R)
    (i j : n) :
    (A.evalRight (V.val * diagonal a * V⁻¹.val) * V.val) i j =
      (A.map (eval (a j)) *ᵥ (fun r => V.val r j)) i := by
  have hsum : A.evalRight (V.val * diagonal a * V⁻¹.val) * V.val =
      ∑ k ∈ (matPolyEquiv A).support,
        (matPolyEquiv A).coeff k * (V.val * diagonal (fun j => a j ^ k)) := by
    rw [evalRight, eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, Units.conj_pow, Units.inv_mul_cancel_right, diagonal_pow]
    rfl
  rw [hsum, Matrix.sum_apply]
  simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, map_apply, mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  refine (Finset.sum_subset (support_subset_support_matPolyEquiv A i r) ?_).symm.trans ?_
  · intro k _ hk
    simp [notMem_support_iff.mp hk]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [matPolyEquiv_coeff_apply]
    ring

/-- Right evaluation at `V * diagonal a * V⁻¹` vanishes if and only if each column `j` of `V`
lies in `ker A(a j)`. -/
theorem evalRight_conj_diagonal_eq_zero_iff (A : Matrix n n R[X]) (V : GL n R) (a : n → R) :
    A.evalRight (V.val * diagonal a * V⁻¹.val) = 0 ↔
      ∀ j, A.map (eval (a j)) *ᵥ (fun r => V.val r j) = 0 := by
  refine ⟨fun h j => funext fun i => ?_, fun h => ?_⟩
  · have h0 := evalRight_conj_diagonal_mul_apply A V a i j
    rw [h, Matrix.zero_mul, Matrix.zero_apply] at h0
    exact h0.symm
  · have hmul : A.evalRight (V.val * diagonal a * V⁻¹.val) * V.val = 0 := by
      ext i j
      rw [evalRight_conj_diagonal_mul_apply A V a i j, h j]
      simp
    calc
      A.evalRight (V.val * diagonal a * V⁻¹.val)
          = (A.evalRight (V.val * diagonal a * V⁻¹.val) * V.val) * V⁻¹.val := by
            simp [mul_assoc]
      _ = 0 := by rw [hmul, zero_mul]

/-- A matrix polynomial `A` has right linear factor `charmatrix (V * diagonal a * V⁻¹)` if and
only if column `j` of `V` lies in `ker A(a j)` for every `j`. -/
theorem exists_mul_charmatrix_conj_diagonal_iff (A : Matrix n n R[X]) (V : GL n R)
    (a : n → R) :
    (∃ D, A = D * charmatrix (V.val * diagonal a * V⁻¹.val)) ↔
      ∀ j, A.map (eval (a j)) *ᵥ (fun r => V.val r j) = 0 :=
  (exists_mul_charmatrix_iff_evalRight_eq_zero A _).trans
    (evalRight_conj_diagonal_eq_zero_iff A V a)

/-- Scaling the columns of `V` by coordinatewise units leaves `V * diagonal a * V⁻¹` unchanged. -/
theorem conj_diagonal_mul_diagGL (V : GL n R) (a : n → R) (c : n → Rˣ) :
    (V * TauCeti.diagGL c).val * diagonal a * (V * TauCeti.diagGL c)⁻¹.val =
      V.val * diagonal a * V⁻¹.val := by
  have hdiag : (TauCeti.diagGL c).val * diagonal a * (TauCeti.diagGL c)⁻¹.val = diagonal a := by
    rw [TauCeti.diagGL_coe, (commute_diagonal _ a).eq, ← TauCeti.diagGL_coe,
      Units.mul_inv_cancel_right]
  calc
    (V * TauCeti.diagGL c).val * diagonal a * (V * TauCeti.diagGL c)⁻¹.val
        = V.val * ((TauCeti.diagGL c).val * diagonal a * (TauCeti.diagGL c)⁻¹.val) * V⁻¹.val := by
          simp [mul_assoc]
    _ = V.val * diagonal a * V⁻¹.val := by rw [hdiag]

end KernelDiagonal

section FieldTheory

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The polynomial `(X - C a) ^ dim ker A(a)` divides `A.det`. -/
theorem X_sub_C_pow_finrank_ker_dvd_det (A : Matrix n n K[X]) (a : K) :
    (X - C a) ^ Module.finrank K (LinearMap.ker (A.map (eval a)).mulVecLin) ∣ A.det :=
  pow_finrank_ker_map_dvd_det (f := evalRingHom a) (ker_evalRingHom a).le
    (fun P => ⟨GeneralLinearGroup.map C P, by
      ext i j
      simp⟩) A

/-- A simple root of `A.det` has a one-dimensional kernel `ker A(a)`. -/
theorem finrank_ker_eval_eq_one_of_rootMultiplicity_eq_one {A : Matrix n n K[X]} {a : K}
    (hdet : A.det ≠ 0) (hmul : A.det.rootMultiplicity a = 1) :
    Module.finrank K (LinearMap.ker (A.map (eval a)).mulVecLin) = 1 := by
  have hle : Module.finrank K (LinearMap.ker (A.map (eval a)).mulVecLin) ≤ 1 := by
    rw [← hmul]
    exact (le_rootMultiplicity_iff hdet).mpr (X_sub_C_pow_finrank_ker_dvd_det A a)
  have hne : LinearMap.ker (A.map (eval a)).mulVecLin ≠ ⊥ := by
    rw [← LinearMap.det_eq_zero_iff_ker_ne_bot, Matrix.det_mulVecLin]
    have hr : A.det.IsRoot a := by
      rw [← rootMultiplicity_pos hdet, hmul]
      omega
    rwa [IsRoot.def, eval_det, matPolyEquiv_eval_eq_map] at hr
  have hpos : 0 < Module.finrank K (LinearMap.ker (A.map (eval a)).mulVecLin) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
  omega

/-- Uniqueness of `(B, D)` in `A = D * charmatrix B` when `B` has distinct eigenvalues `a j`
and each `ker A(a j)` is one-dimensional. -/
theorem eq_and_eq_of_mul_charmatrix_eq_of_finrank_ker_eq_one
    {A D₁ D₂ : Matrix n n K[X]} {B₁ B₂ : Matrix n n K} {a : n → K}
    (ha : Function.Injective a)
    (hker : ∀ j, Module.finrank K (LinearMap.ker (A.map (eval (a j))).mulVecLin) = 1)
    (h₁ : A = D₁ * charmatrix B₁) (h₂ : A = D₂ * charmatrix B₂)
    (hc₁ : B₁.charpoly = ∏ j, (X - C (a j)))
    (hc₂ : B₂.charpoly = ∏ j, (X - C (a j))) :
    B₁ = B₂ ∧ D₁ = D₂ := by
  have hroots {B : Matrix n n K} (hc : B.charpoly = ∏ j, (X - C (a j))) (j : n) :
      B.charpoly.IsRoot (a j) := by
    rw [hc, IsRoot.def, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  obtain ⟨V₁, hV₁⟩ := B₁.exists_mul_eq_mul_diagonal_of_isRoot_charpoly ha (hroots hc₁)
  obtain ⟨V₂, hV₂⟩ := B₂.exists_mul_eq_mul_diagonal_of_isRoot_charpoly ha (hroots hc₂)
  obtain rfl : B₁ = V₁.val * diagonal a * V₁⁻¹.val :=
    (Units.eq_mul_inv_iff_mul_eq (c := V₁)).2 hV₁
  obtain rfl : B₂ = V₂.val * diagonal a * V₂⁻¹.val :=
    (Units.eq_mul_inv_iff_mul_eq (c := V₂)).2 hV₂
  have hker₁ : ∀ j, A.map (eval (a j)) *ᵥ (fun r => V₁.val r j) = 0 :=
    (exists_mul_charmatrix_conj_diagonal_iff A V₁ a).mp ⟨D₁, h₁⟩
  have hker₂ : ∀ j, A.map (eval (a j)) *ᵥ (fun r => V₂.val r j) = 0 :=
    (exists_mul_charmatrix_conj_diagonal_iff A V₂ a).mp ⟨D₂, h₂⟩
  have hcol_ne (V : GL n K) (j : n) : (fun r => V.val r j) ≠ 0 :=
    (linearIndependent_cols_of_isUnit V.isUnit).ne_zero j
  have hscale : ∀ j : n, ∃ c : Kˣ, (fun r => V₂.val r j) = (c : K) • (fun r => V₁.val r j) :=
    fun j => by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨_, hker₁ j⟩
        (Subtype.coe_ne_coe.mp (hcol_ne V₁ j))).mp (hker j) ⟨_, hker₂ j⟩
      have hc' : (fun r => V₂.val r j) = c • (fun r => V₁.val r j) :=
        (congrArg Subtype.val hc).symm
      have hcu : IsUnit c := isUnit_iff_ne_zero.mpr fun hc0 => by
        apply hcol_ne V₂ j
        simpa [hc0] using hc'
      exact ⟨hcu.unit, hc'⟩
  choose c hc using hscale
  have hV₂ : V₂ = V₁ * TauCeti.diagGL c := by
    ext i j
    have := congrFun (hc j) i
    simpa [TauCeti.diagGL_coe, mul_diagonal, mul_comm] using this
  have hB : V₁.val * diagonal a * V₁⁻¹.val = V₂.val * diagonal a * V₂⁻¹.val := by
    rw [hV₂, conj_diagonal_mul_diagGL]
  refine ⟨hB, matPolyEquiv.injective <|
    (monic_X_sub_C (V₁.val * diagonal a * V₁⁻¹.val)).isRegular.right ?_⟩
  have hD := congrArg matPolyEquiv (h₁.symm.trans (hB ▸ h₂))
  simpa only [map_mul, matPolyEquiv_charmatrix] using hD

/-- Given a kernel-line matrix `V` at distinct points `a j` with one-dimensional kernels
`ker A(a j)`, there is a unique right linear factor `charmatrix B` of `A` with eigenvalues `a`. -/
theorem existsUnique_rightFactor_of_kernelMatrix {A : Matrix n n K[X]} {a : n → K}
    (ha : Function.Injective a)
    (hker : ∀ j, Module.finrank K (LinearMap.ker (A.map (eval (a j))).mulVecLin) = 1)
    (V : GL n K) (hV : ∀ j, A.map (eval (a j)) *ᵥ (fun r => V.val r j) = 0) :
    ∃! p : Matrix n n K × Matrix n n K[X],
      p.1.charpoly = ∏ j, (X - C (a j)) ∧ A = p.2 * charmatrix p.1 := by
  let B := V.val * diagonal a * V⁻¹.val
  have hcharB : B.charpoly = ∏ j, (X - C (a j)) := by
    simp only [B, coe_units_inv, charpoly_units_conj, charpoly_diagonal]
  have hD : A = A.divByCharmatrix B * charmatrix B := by
    obtain ⟨D, hD⟩ := (exists_mul_charmatrix_conj_diagonal_iff A V a).mpr hV
    exact (divByCharmatrix_mul_charmatrix_eq
      ((exists_mul_charmatrix_iff_evalRight_eq_zero A B).mp ⟨D, hD⟩)).symm
  refine ⟨(B, A.divByCharmatrix B), ⟨hcharB, hD⟩, ?_⟩
  rintro ⟨B', D'⟩ ⟨hc', hD'⟩
  obtain ⟨hBB', hDD'⟩ := eq_and_eq_of_mul_charmatrix_eq_of_finrank_ker_eq_one ha hker hD' hD
    hc' hcharB
  exact Prod.ext hBB' hDD'

/-- If `dim ker M = 1`, then `M.adjugate ≠ 0`. -/
theorem adjugate_ne_zero_of_finrank_ker_eq_one {M : Matrix n n K}
    (hker : Module.finrank K (LinearMap.ker M.mulVecLin) = 1) : M.adjugate ≠ 0 := by
  have hcard : Fintype.card n = M.rank + 1 := by
    have hr := M.finrank_ker_mulVecLin
    omega
  set m := M.rank
  let e : Fin (m + 1) ≃ n := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨r, c, hrc⟩ := le_rank_iff_exists_det_submatrix_ne_zero.mp (le_refl m)
  let r' : Fin m ↪ Fin (m + 1) := r.trans e.symm.toEmbedding
  let c' : Fin m ↪ Fin (m + 1) := c.trans e.symm.toEmbedding
  have hrc' : ((M.submatrix e e).submatrix r' c').det ≠ 0 := by
    simpa [r', c', submatrix_submatrix, Function.comp_def] using hrc
  have exists_succAbove_comp (f : Fin m ↪ Fin (m + 1)) :
      ∃ (i : Fin (m + 1)) (σ : Equiv.Perm (Fin m)), ⇑f = i.succAbove ∘ σ := by
    have hnsurj : ¬ Function.Surjective f := fun hsurj => by
      have := Fintype.card_le_of_surjective f hsurj
      simp at this
    obtain ⟨i, hi⟩ := not_forall.mp hnsurj
    have hg : ∀ k : Fin m, ∃ k' : Fin m, i.succAbove k' = f k := fun k =>
      Fin.exists_succAbove_eq fun hfk => hi ⟨k, hfk⟩
    choose g hg using hg
    have hginj : Function.Injective g := fun k₁ k₂ hk => f.injective <| by
      rw [← hg k₁, ← hg k₂, hk]
    exact ⟨i, Equiv.ofBijective g ⟨hginj, Finite.injective_iff_surjective.mp hginj⟩,
      funext fun k => (hg k).symm⟩
  obtain ⟨i₀, σ, hσ⟩ := exists_succAbove_comp r'
  obtain ⟨j₀, τ, hτ⟩ := exists_succAbove_comp c'
  have hminor : ((M.submatrix e e).submatrix i₀.succAbove j₀.succAbove).det ≠ 0 := by
    have hsub : (M.submatrix e e).submatrix r' c' =
        (((M.submatrix e e).submatrix i₀.succAbove j₀.succAbove).submatrix σ id).submatrix
          id τ := by
      ext a b
      simp [hσ, hτ]
    rw [hsub, det_permute', det_permute] at hrc'
    exact right_ne_zero_of_mul (right_ne_zero_of_mul hrc')
  have hadj_e : (M.submatrix e e).adjugate j₀ i₀ ≠ 0 := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hminor
  intro hadj
  apply hadj_e
  rw [adjugate_submatrix_equiv_self e M, submatrix_apply, hadj, Matrix.zero_apply]

/-- If `dim ker M = 1`, some column of `M.adjugate` is a nonzero vector in `ker M`. -/
theorem exists_adjugate_col_mem_ker_ne_zero {M : Matrix n n K}
    (hker : Module.finrank K (LinearMap.ker M.mulVecLin) = 1) :
    ∃ k : n, (fun i => M.adjugate i k) ≠ 0 ∧ M *ᵥ (fun i => M.adjugate i k) = 0 := by
  have hadj := adjugate_ne_zero_of_finrank_ker_eq_one hker
  have hcol : ∃ k : n, (fun i => M.adjugate i k) ≠ 0 := by
    by_contra h
    push Not at h
    exact hadj (ext fun i k => congrFun (h k) i)
  obtain ⟨k, hk⟩ := hcol
  have hdet : M.det = 0 := by
    rw [← Matrix.det_mulVecLin, LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hbot
    rw [hbot, finrank_bot] at hker
    omega
  refine ⟨k, hk, ?_⟩
  have hmul := congrArg (fun N : Matrix n n K => N.col k) (mul_adjugate M)
  rw [col_mul_eq_mulVec_col, hdet, zero_smul, col_zero, Pi.zero_apply] at hmul
  exact hmul

/-- Rational adjugate formula for `V * diagonal a * V⁻¹` in terms of `V.val`, `a`, and
`V.val.adjugate`. -/
theorem conj_diagonal_eq_det_inv_smul_adjugate (V : GL n K) (a : n → K) :
    V.val * diagonal a * V⁻¹.val = (V.val.det)⁻¹ • (V.val * diagonal a * V.val.adjugate) := by
  have hcoe : V⁻¹.val = (V : Matrix n n K)⁻¹ := coe_units_inv V
  have hinv : V⁻¹.val = (V.val.det)⁻¹ • V.val.adjugate := by
    rw [hcoe, inv_def]
    simp [Ring.inverse_eq_inv]
  rw [hinv, mul_smul_comm]

end FieldTheory

end Matrix
