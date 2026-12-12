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

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Basis.SumExtend
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.Polynomial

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
  rw [evalRight, map_mul, matPolyEquiv_charmatrix, eval_mul_X_sub_C_self]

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

/-- Right multiplication by `charmatrix B` is cancellative. -/
theorem eq_of_mul_charmatrix_eq {D₁ D₂ : Matrix n n R[X]} {B : Matrix n n R}
    (h : D₁ * charmatrix B = D₂ * charmatrix B) : D₁ = D₂ := by
  have := congrArg (fun M => M.divByCharmatrix B) h
  simpa using this

/-- Explicit coefficient formula for `A.divByCharmatrix B`. -/
theorem coeff_divByCharmatrix (A : Matrix n n R[X]) (B : Matrix n n R) (i j : n) (k : ℕ) :
    (A.divByCharmatrix B i j).coeff k =
      (∑ m ∈ Finset.Icc (k + 1) (matPolyEquiv A).natDegree,
        (matPolyEquiv A).coeff m * B ^ (m - (k + 1))) i j := by
  rw [divByCharmatrix, matPolyEquiv_symm_apply_coeff, coeff_divByMonicRight_X_sub_C]

/-- Dividing a monic matrix polynomial on the right by `charmatrix B` preserves monicity. -/
theorem monic_matPolyEquiv_divByCharmatrix {A : Matrix n n R[X]} {B : Matrix n n R}
    (hA : (matPolyEquiv A).Monic) (heval : A.evalRight B = 0) :
    (matPolyEquiv (A.divByCharmatrix B)).Monic := by
  nontriviality Matrix n n R
  have hmul : matPolyEquiv (A.divByCharmatrix B) * (X - C B) = matPolyEquiv A := by
    rw [← matPolyEquiv_charmatrix, ← map_mul, divByCharmatrix_mul_charmatrix_eq heval]
  have hlc := congrArg leadingCoeff hmul
  rwa [leadingCoeff_mul_monic (monic_X_sub_C B), hA.leadingCoeff] at hlc

/-- Dividing a matrix polynomial on the right by `charmatrix B` preserves its leading
coefficient. -/
theorem leadingCoeff_matPolyEquiv_divByCharmatrix {A : Matrix n n R[X]} {B : Matrix n n R}
    (heval : A.evalRight B = 0) :
    (matPolyEquiv (A.divByCharmatrix B)).leadingCoeff = (matPolyEquiv A).leadingCoeff := by
  have hmul : matPolyEquiv (A.divByCharmatrix B) * (X - C B) = matPolyEquiv A := by
    rw [← matPolyEquiv_charmatrix, ← map_mul, divByCharmatrix_mul_charmatrix_eq heval]
  rw [← hmul, leadingCoeff_mul_monic (monic_X_sub_C B)]

/-- Dividing a nonzero matrix polynomial on the right by `charmatrix B` decreases the polynomial
degree by `1`. -/
theorem natDegree_matPolyEquiv_divByCharmatrix {A : Matrix n n R[X]} {B : Matrix n n R}
    (hA : A ≠ 0) (heval : A.evalRight B = 0) :
    (matPolyEquiv (A.divByCharmatrix B)).natDegree + 1 = (matPolyEquiv A).natDegree := by
  have : Nontrivial (Matrix n n R) := ⟨⟨1, 0, fun h => hA <| ext fun i j => by
    have hi : (1 : R) = 0 := by simpa using congrArg (fun M : Matrix n n R => M i i) h
    have h1 : A i j = C 1 * A i j := by simp
    rw [hi, C_0, zero_mul] at h1
    exact h1⟩⟩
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

private theorem conj_diagonal_pow_mul (V : GL n R) (a : n → R) (k : ℕ) :
    (V.val * diagonal a * V⁻¹.val) ^ k * V.val = V.val * diagonal (fun j => a j ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (V.val * diagonal a * V⁻¹.val) ^ (k + 1) * V.val
          = (V.val * diagonal a * V⁻¹.val) * ((V.val * diagonal a * V⁻¹.val) ^ k * V.val) := by
            rw [pow_succ', mul_assoc]
      _ = V.val * diagonal a * (V⁻¹.val * V.val) * diagonal (fun j => a j ^ k) := by
            rw [ih]
            simp [mul_assoc]
      _ = V.val * diagonal (fun j => a j ^ (k + 1)) := by
            simp [pow_succ', mul_assoc]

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
    rw [mul_assoc, conj_diagonal_pow_mul]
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
    rw [← map_inv TauCeti.diagGL, TauCeti.diagGL_coe, TauCeti.diagGL_coe]
    ext i j
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, Pi.inv_apply]
      rw [mul_right_comm, Units.mul_inv, one_mul]
    · simp [hij]
  calc
    (V * TauCeti.diagGL c).val * diagonal a * (V * TauCeti.diagGL c)⁻¹.val
        = V.val * ((TauCeti.diagGL c).val * diagonal a * (TauCeti.diagGL c)⁻¹.val) * V⁻¹.val := by
          simp [mul_assoc]
    _ = V.val * diagonal a * V⁻¹.val := by rw [hdiag]

/-- The characteristic polynomial of `V * diagonal a * V⁻¹` is `∏ j, (X - C (a j))`. -/
theorem charpoly_conj_diagonal (V : GL n R) (a : n → R) :
    (V.val * diagonal a * V⁻¹.val).charpoly = ∏ j, (X - C (a j)) := by
  have h : (V.val * diagonal a * V⁻¹.val) * V.val = V.val * diagonal a := by
    simp [mul_assoc]
  exact charpoly_eq_prod_of_mul_eq_mul_diagonal h

/-- Every column of `M.adjugate` lies in `ker M` when `M.det = 0`. -/
theorem mulVec_adjugate_col_eq_zero_of_det_eq_zero {M : Matrix n n R} (hdet : M.det = 0)
    (j : n) : M *ᵥ (fun i => M.adjugate i j) = 0 := by
  ext i
  have h := congrArg (fun N : Matrix n n R => N i j) (mul_adjugate M)
  rw [hdet, zero_smul, Matrix.zero_apply] at h
  simpa [Matrix.mul_apply, mulVec, dotProduct] using h

end KernelDiagonal

section FieldTheory

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

private theorem pow_card_dvd_det_of_forall_col_dvd {R : Type*} [CommRing R] {S : Finset n}
    {M : Matrix n n R} {d : R} (hcol : ∀ j ∈ S, ∀ i, d ∣ M i j) :
    d ^ S.card ∣ M.det := by
  rw [det_apply']
  refine Finset.dvd_sum fun σ _ => dvd_mul_of_dvd_right ?_ _
  have hprod : ∏ j : n, M (σ j) j = (∏ j ∈ S, M (σ j) j) * (∏ j ∈ Sᶜ, M (σ j) j) := by
    simpa using (Finset.prod_mul_prod_compl S fun j => M (σ j) j).symm
  rw [hprod]
  refine dvd_mul_of_dvd_left ?_ _
  rw [← Finset.prod_const (b := d)]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun j hj => hcol j hj (σ j)

/-- The polynomial `(X - C a) ^ dim ker A(a)` divides `A.det`. -/
theorem X_sub_C_pow_finrank_ker_dvd_det (A : Matrix n n K[X]) (a : K) :
    (X - C a) ^ Module.finrank K (LinearMap.ker (A.map (eval a)).mulVecLin) ∣ A.det := by
  set M := A.map (eval a)
  set kerM := LinearMap.ker M.mulVecLin
  let bK := Module.Free.chooseBasis K kerM
  let v : Module.Free.ChooseBasisIndex K kerM → (n → K) := fun i => (bK i : n → K)
  have hv : LinearIndependent K v :=
    bK.linearIndependent.map' kerM.subtype (Submodule.ker_subtype kerM)
  let b₀ := Module.Basis.sumExtend hv
  have : Finite (Module.Free.ChooseBasisIndex K kerM ⊕ Module.Basis.sumExtendIndex hv) :=
    Module.Finite.finite_basis b₀
  let e : (Module.Free.ChooseBasisIndex K kerM ⊕ Module.Basis.sumExtendIndex hv) ≃ n :=
    b₀.indexEquiv (Pi.basisFun K n)
  let b := b₀.reindex e
  let P : Matrix n n K := (Pi.basisFun K n).toMatrix b
  have hP : IsUnit P.det :=
    isUnit_det_of_right_inverse ((Pi.basisFun K n).toMatrix_mul_toMatrix_flip b)
  let S : Finset n := Finset.univ.image (fun i => e (.inl i))
  have hinj : Function.Injective (fun i => e (.inl i)) := e.injective.comp Sum.inl_injective
  have hScard : S.card = Module.finrank K kerM := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Module.finrank_eq_card_basis bK]
  have hdvd : (X - C a) ^ S.card ∣ (A * P.map C).det := by
    refine pow_card_dvd_det_of_forall_col_dvd fun j hj i => ?_
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hj
    rw [dvd_iff_isRoot, IsRoot.def]
    have hmul : (A * P.map C).map (eval a) = M * P := by
      have h' := map_mul (evalRingHom a).mapMatrix A (P.map C)
      simpa [M, RingHom.mapMatrix_apply, Matrix.map_map, Function.comp_def] using h'
    have hPij (r k : n) : P r k = b k r := by
      simp [P, Module.Basis.toMatrix_apply]
    have hcol : (M * P) i (e (.inl i₀)) = 0 := by
      have hb : b (e (.inl i₀)) = (bK i₀ : n → K) := by
        rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
        exact Module.Basis.sumExtend_apply_inl hv i₀
      rw [Matrix.mul_apply]
      simp only [hPij, hb]
      exact congrFun (bK i₀).property i
    have hi : ((A * P.map C).map (eval a)) i (e (.inl i₀)) = 0 := by
      rw [hmul]
      exact hcol
    simpa [Matrix.map_apply] using hi
  have hdetP : (P.map C).det = C P.det := (RingHom.map_det C P).symm
  rw [det_mul, hdetP] at hdvd
  rw [← hScard]
  exact ((isUnit_C.mpr hP).dvd_mul_right).mp hdvd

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

/-- A matrix `B` whose characteristic polynomial splits into distinct linear factors
`∏ j, (X - C (a j))` is diagonalizable as `V * diagonal a * V⁻¹`. -/
theorem exists_conj_diagonal_of_charpoly_eq_prod {B : Matrix n n K} {a : n → K}
    (ha : Function.Injective a) (hchar : B.charpoly = ∏ j, (X - C (a j))) :
    ∃ V : GL n K, B = V.val * diagonal a * V⁻¹.val := by
  have heig : ∀ j : n, ∃ v : n → K, Module.End.HasEigenvector B.mulVecLin (a j) v := fun j => by
    have hr : B.mulVecLin.charpoly.IsRoot (a j) := by
      rw [charpoly_mulVecLin, hchar, IsRoot.def, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hr
    exact hr.exists_hasEigenvector
  choose v hv using heig
  have hli : LinearIndependent K v :=
    Module.End.eigenvectors_linearIndependent' B.mulVecLin a ha v hv
  let b := basisOfLinearIndependentOfCardEqFinrank' v hli
    (Module.finrank_fintype_fun_eq_card K).symm
  let Vmat : Matrix n n K := (Pi.basisFun K n).toMatrix b
  have hVdet : IsUnit Vmat.det :=
    isUnit_det_of_right_inverse ((Pi.basisFun K n).toMatrix_mul_toMatrix_flip b)
  let V : GL n K := GeneralLinearGroup.mkOfDetNeZero Vmat hVdet.ne_zero
  refine ⟨V, (Units.eq_mul_inv_iff_mul_eq (c := V)).2 ?_⟩
  have hVij (i j : n) : Vmat i j = v j i := by
    simp [Vmat, Module.Basis.toMatrix_apply, b]
  ext i j
  have hBv : (B *ᵥ v j) i = a j * v j i := congrFun (hv j).apply_eq_smul i
  have hVval : (V : Matrix n n K) = Vmat := rfl
  calc
    (B * V.val) i j = ∑ k : n, B i k * v j k := by simp [hVval, Matrix.mul_apply, hVij]
    _ = a j * v j i := hBv
    _ = (V.val * diagonal a) i j := by simp [hVval, mul_diagonal, hVij, mul_comm]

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
  obtain ⟨V₁, rfl⟩ := exists_conj_diagonal_of_charpoly_eq_prod ha hc₁
  obtain ⟨V₂, rfl⟩ := exists_conj_diagonal_of_charpoly_eq_prod ha hc₂
  have hker₁ : ∀ j, A.map (eval (a j)) *ᵥ (fun r => V₁.val r j) = 0 :=
    (exists_mul_charmatrix_conj_diagonal_iff A V₁ a).mp ⟨D₁, h₁⟩
  have hker₂ : ∀ j, A.map (eval (a j)) *ᵥ (fun r => V₂.val r j) = 0 :=
    (exists_mul_charmatrix_conj_diagonal_iff A V₂ a).mp ⟨D₂, h₂⟩
  have hcol_ne : ∀ (V : GL n K) (j : n), (fun r => V.val r j) ≠ 0 := fun V j h0 => by
    have := congrArg (fun M : Matrix n n K => (M *ᵥ Pi.single j 1) j)
      (by simp : V⁻¹.val * V.val = 1)
    have hV0 : V.val *ᵥ Pi.single j 1 = 0 := by ext r; simpa [mulVec_single] using congrFun h0 r
    rw [← mulVec_mulVec, hV0, mulVec_zero, one_mulVec] at this
    simp at this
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
  refine ⟨hB, eq_of_mul_charmatrix_eq (h₁.symm.trans (hB ▸ h₂))⟩

/-- Given a kernel-line matrix `V` at distinct points `a j` with one-dimensional kernels
`ker A(a j)`, there is a unique right linear factor `charmatrix B` of `A` with eigenvalues `a`. -/
theorem existsUnique_rightFactor_of_kernelMatrix {A : Matrix n n K[X]} {a : n → K}
    (ha : Function.Injective a)
    (hker : ∀ j, Module.finrank K (LinearMap.ker (A.map (eval (a j))).mulVecLin) = 1)
    (V : GL n K) (hV : ∀ j, A.map (eval (a j)) *ᵥ (fun r => V.val r j) = 0) :
    ∃! p : Matrix n n K × Matrix n n K[X],
      p.1.charpoly = ∏ j, (X - C (a j)) ∧ A = p.2 * charmatrix p.1 := by
  let B := V.val * diagonal a * V⁻¹.val
  have hD : A = A.divByCharmatrix B * charmatrix B := by
    obtain ⟨D, hD⟩ := (exists_mul_charmatrix_conj_diagonal_iff A V a).mpr hV
    exact (divByCharmatrix_mul_charmatrix_eq
      ((exists_mul_charmatrix_iff_evalRight_eq_zero A B).mp ⟨D, hD⟩)).symm
  refine ⟨(B, A.divByCharmatrix B), ⟨charpoly_conj_diagonal V a, hD⟩, ?_⟩
  rintro ⟨B', D'⟩ ⟨hc', hD'⟩
  obtain ⟨hBB', hDD'⟩ := eq_and_eq_of_mul_charmatrix_eq_of_finrank_ker_eq_one ha hker hD' hD
    hc' (charpoly_conj_diagonal V a)
  exact Prod.ext hBB' hDD'

private theorem det_updateCol_ne_zero_of_finrank_ker_eq_one {M : Matrix n n K}
    (hker : Module.finrank K (LinearMap.ker M.mulVecLin) = 1)
    {v w : n → K} (hv_mem : v ∈ LinearMap.ker M.mulVecLin) {j₀ : n} (hv0 : v ≠ 0)
    (hj₀ : v j₀ ≠ 0) (hw : w ∉ LinearMap.range M.mulVecLin) :
    (M.updateCol j₀ w).det ≠ 0 := by
  rw [← Matrix.det_mulVecLin, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not,
    Submodule.eq_bot_iff]
  intro x hx
  have hsum : M *ᵥ (Function.update x j₀ 0) + x j₀ • w = 0 := by
    ext i
    have hMx : M.updateCol j₀ w *ᵥ x = 0 := hx
    have hi := congrFun hMx i
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hi ⊢
    have hrest : ∑ k ∈ Finset.univ.erase j₀, M i k * Function.update x j₀ 0 k =
        ∑ k ∈ Finset.univ.erase j₀, (if k = j₀ then w i else M i k) * x k :=
      Finset.sum_congr rfl fun k hk => by
        have hkj : k ≠ j₀ := (Finset.mem_erase.mp hk).1
        simp [hkj, Function.update_of_ne]
    rw [Function.update_self, mul_zero, zero_add, hrest]
    simpa [updateCol_apply, mul_comm, add_comm] using hi
  have hx_j₀ : x j₀ = 0 := by
    by_contra hx0
    apply hw
    refine ⟨-(x j₀)⁻¹ • Function.update x j₀ 0, ?_⟩
    have hsmul := congrArg (-(x j₀)⁻¹ • ·) hsum
    simp only [smul_add, smul_smul, neg_mul,
      inv_mul_cancel₀ hx0, neg_one_smul, smul_zero, add_neg_eq_zero] at hsmul
    rw [mulVecLin_apply, mulVec_smul]
    exact hsmul
  have hx_ker : Function.update x j₀ 0 ∈ LinearMap.ker M.mulVecLin := by
    simpa [hx_j₀] using hsum
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨v, hv_mem⟩
    (Subtype.coe_ne_coe.mp hv0)).mp hker ⟨_, hx_ker⟩
  have hc' : Function.update x j₀ 0 = c • v := (congrArg Subtype.val hc).symm
  have hc0 : c = 0 := by
    have := congrFun hc' j₀
    simpa [hj₀] using this
  ext k
  by_cases hk : k = j₀
  · simpa [hk] using hx_j₀
  · have := congrFun hc' k
    simpa [hk, hc0] using this

/-- If `dim ker M = 1`, then `M.adjugate ≠ 0`. -/
theorem adjugate_ne_zero_of_finrank_ker_eq_one {M : Matrix n n K}
    (hker : Module.finrank K (LinearMap.ker M.mulVecLin) = 1) : M.adjugate ≠ 0 := by
  have hne : LinearMap.ker M.mulVecLin ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hker
    omega
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
  have hrange : LinearMap.range M.mulVecLin ≠ ⊤ := fun htop => by
    have hrank := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [hker, htop, finrank_top, Module.finrank_fintype_fun_eq_card] at hrank
    have := Fintype.card_pos_iff.mpr ⟨j₀⟩
    omega
  obtain ⟨w, hw⟩ : ∃ w : n → K, w ∉ LinearMap.range M.mulVecLin := by
    by_contra h
    push Not at h
    exact hrange (eq_top_iff.mpr fun x _ => h x)
  have hdet_upd := det_updateCol_ne_zero_of_finrank_ker_eq_one hker hv_mem hv0 hj₀ hw
  intro hadj
  have hcram := congrFun (cramer_eq_adjugate_mulVec M w) j₀
  rw [cramer_apply, hadj, zero_mulVec, Pi.zero_apply] at hcram
  exact hdet_upd hcram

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
  exact ⟨k, hk, mulVec_adjugate_col_eq_zero_of_det_eq_zero hdet k⟩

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
