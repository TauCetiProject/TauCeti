/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Polynomial.RightDivision

import TauCeti.LinearAlgebra.Dimension.FinrankOne
import TauCeti.LinearAlgebra.Matrix.Charpoly.Separable
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# Kernel-line right linear factors of matrix polynomials

For a square matrix polynomial `A : Matrix n n R[X]` over a commutative ring `R`, `A` has right
linear factor `charmatrix (V * diagonal a * V⁻¹)` for an invertible matrix `V` and `a : n → R` if
and only if each column `j` of `V` lies in the kernel of `A(a j)`
(`Matrix.exists_mul_charmatrix_conj_diagonal_iff`).

Over a field `K`, if the points `a j` are distinct and each kernel `ker A(a j)` is
one-dimensional, then there is at most one pair `(B, D)` in `A = D * charmatrix B` with
`B.charpoly = ∏ j, (X - C (a j))`
(`Matrix.eq_and_eq_of_mul_charmatrix_eq_of_finrank_ker_eq_one`). Given an invertible matrix `V` of
kernel generators and one-dimensional kernels `ker A(a j)` (which forces the `a j` to be
distinct), there exists a unique such pair `(B, D)`
(`Matrix.existsUnique_eq_mul_charmatrix_of_mulVec_eq_zero`).

## Main results

* `Matrix.exists_mul_charmatrix_conj_diagonal_iff`: `A` has right factor
  `charmatrix (V * diagonal a * V⁻¹)` if and only if column `j` of `V` lies in `ker A(a j)`.
* `Matrix.eq_and_eq_of_mul_charmatrix_eq_of_finrank_ker_eq_one`,
  `Matrix.existsUnique_eq_mul_charmatrix_of_mulVec_eq_zero`: uniqueness (and existence given an
  invertible matrix of kernel generators) of the kernel-line right factor `charmatrix B` and its
  polynomial quotient `D` (which is monic when `A` is monic of positive degree, by
  `Matrix.monic_matPolyEquiv_divByCharmatrixRight`).

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*,
  Ann. of Math. **160** (2004), Lemmas 2.3, 3.2–3.4, 3.11, 4.2–4.3, and Proposition 4.8.
* I. Gohberg, P. Lancaster, and L. Rodman, *Matrix Polynomials*, Academic Press (1982),
  for the right-divisor criterion (cited in Borodin, Lemma 3.2).
-/

public section

open Polynomial

namespace Matrix

section CommRing

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- A matrix polynomial `A` has right linear factor `charmatrix (V * diagonal a * V⁻¹)` if and
only if column `j` of `V` lies in `ker A(a j)` for every `j`. -/
theorem exists_mul_charmatrix_conj_diagonal_iff (A : Matrix n n R[X]) (V : GL n R)
    (a : n → R) :
    (∃ D, A = D * charmatrix (V.val * diagonal a * V⁻¹.val)) ↔
      ∀ j, A.map (eval (a j)) *ᵥ (fun r => V.val r j) = 0 :=
  (exists_mul_charmatrix_iff_evalRight_eq_zero A _).trans
    (evalRight_conj_diagonal_eq_zero_iff A V a)

end CommRing

section FieldTheory

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

private theorem exists_units_smul_col_eq_of_finrank_ker_eq_one {M : Matrix n n K}
    (hker : Module.finrank K (LinearMap.ker M.mulVecLin) = 1)
    {V₁ V₂ : GL n K} {j₁ j₂ : n}
    (hv₁ : M *ᵥ (fun r => V₁.val r j₁) = 0) (hv₂ : M *ᵥ (fun r => V₂.val r j₂) = 0) :
    ∃ c : Kˣ, (fun r => V₂.val r j₂) = (c : K) • (fun r => V₁.val r j₁) := by
  have hne (V : GL n K) (j : n) : (fun r => V.val r j) ≠ 0 :=
    (linearIndependent_cols_of_isUnit V.isUnit).ne_zero j
  let x₁ : LinearMap.ker M.mulVecLin :=
    ⟨_, LinearMap.mem_ker.mpr (by rw [Matrix.mulVecLin_apply]; exact hv₁)⟩
  let x₂ : LinearMap.ker M.mulVecLin :=
    ⟨_, LinearMap.mem_ker.mpr (by rw [Matrix.mulVecLin_apply]; exact hv₂)⟩
  have hx₁ : x₁ ≠ 0 := fun h => hne V₁ j₁ (congrArg Subtype.val h)
  have hx₂ : x₂ ≠ 0 := fun h => hne V₂ j₂ (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := TauCeti.exists_units_smul_eq_of_finrank_eq_one hker hx₂ hx₁
  refine ⟨c, ?_⟩
  simpa [x₁, x₂, Submodule.coe_smul, Units.smul_def] using (congrArg Subtype.val hc).symm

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
  have hscale : ∀ j : n, ∃ c : Kˣ, (fun r => V₂.val r j) = (c : K) • (fun r => V₁.val r j) :=
    fun j => exists_units_smul_col_eq_of_finrank_ker_eq_one (hker j) (hker₁ j) (hker₂ j)
  choose c hc using hscale
  have hV₂ : V₂ = V₁ * GeneralLinearGroup.diagonal c := by
    ext i j
    have := congrFun (hc j) i
    simpa [GeneralLinearGroup.coe_diagonal_apply, mul_diagonal, mul_comm] using this
  have hB : V₁.val * diagonal a * V₁⁻¹.val = V₂.val * diagonal a * V₂⁻¹.val := by
    rw [hV₂, V₁.conj_diagonal_mul_diagGL]
  have hD : D₁ = D₂ := by
    have hprod := congrArg (fun M : Matrix n n K[X] =>
      M.divByCharmatrixRight (V₁.val * diagonal a * V₁⁻¹.val)) (h₁.symm.trans (hB ▸ h₂))
    simpa only [mul_divByCharmatrixRight_cancel] using hprod
  exact ⟨hB, hD⟩

/-- Given an invertible matrix `V` whose columns lie in the one-dimensional kernels
`ker A(a j)`, there is a unique pair `(B, D)` with `B.charpoly = ∏ j, (X - C (a j))` and
`A = D * charmatrix B`. -/
theorem existsUnique_eq_mul_charmatrix_of_mulVec_eq_zero {A : Matrix n n K[X]} {a : n → K}
    (hker : ∀ j, Module.finrank K (LinearMap.ker (A.map (eval (a j))).mulVecLin) = 1)
    (V : GL n K) (hV : ∀ j, A.map (eval (a j)) *ᵥ (fun r => V.val r j) = 0) :
    ∃! p : Matrix n n K × Matrix n n K[X],
      p.1.charpoly = ∏ j, (X - C (a j)) ∧ A = p.2 * charmatrix p.1 := by
  have ha : Function.Injective a := fun j₁ j₂ ha_eq => by
    obtain ⟨c, hc'⟩ := exists_units_smul_col_eq_of_finrank_ker_eq_one (hker j₁) (hV j₁)
      (ha_eq ▸ hV j₂)
    by_contra hne
    have hzero : ∑ j ∈ ({j₁, j₂} : Finset n),
        (if j = j₁ then (c : K) else -1) • (fun r => V.val r j) = 0 := by
      rw [Finset.sum_pair hne]
      simp [Ne.symm hne, hc']
    have hcoeff := linearIndependent_iff'.mp (linearIndependent_cols_of_isUnit V.isUnit)
      {j₁, j₂} _ hzero j₂ (by simp)
    simp [Ne.symm hne] at hcoeff
  let B := V.val * diagonal a * V⁻¹.val
  have hcharB : B.charpoly = ∏ j, (X - C (a j)) := by
    simp only [B, coe_units_inv, charpoly_units_conj, charpoly_diagonal]
  have hD : A = A.divByCharmatrixRight B * charmatrix B :=
    (divByCharmatrixRight_mul_charmatrix_eq
      ((evalRight_conj_diagonal_eq_zero_iff A V a).mpr hV)).symm
  refine ⟨(B, A.divByCharmatrixRight B), ⟨hcharB, hD⟩, ?_⟩
  rintro ⟨B', D'⟩ ⟨hc', hD'⟩
  obtain ⟨hBB', hDD'⟩ := eq_and_eq_of_mul_charmatrix_eq_of_finrank_ker_eq_one ha hker hD' hD
    hc' hcharB
  exact Prod.ext hBB' hDD'

end FieldTheory

end Matrix
