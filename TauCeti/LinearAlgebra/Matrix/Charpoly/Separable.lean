/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Matrices with separable characteristic polynomial

A square matrix over a field with distinct prescribed eigenvalues, one for each index, is
diagonalizable with exactly those diagonal entries: its eigenvectors for these eigenvalues form a
basis (`Matrix.exists_mul_eq_mul_diagonal_of_isRoot_charpoly`). Over an integral domain the same
holds over the fraction field (`Matrix.exists_map_mul_eq_mul_diagonal_of_isRoot_charpoly`), so the
determinant is the product of the eigenvalues (`Matrix.det_eq_prod_of_isRoot_charpoly`). In
particular a matrix whose characteristic polynomial splits with distinct roots is diagonalizable
(`Matrix.exists_mul_eq_mul_diagonal_of_separable`). When the matrix is invertible, the diagonal
entries of any such diagonalization are units (`Matrix.isUnit_of_mul_eq_mul_diagonal`). Conversely,
the diagonal entries of any diagonalization of a matrix with separable characteristic polynomial
are distinct (`Matrix.injective_of_separable_of_mul_eq_mul_diagonal`).

## Main results

* `Matrix.exists_mul_eq_mul_diagonal_of_isRoot_charpoly`: a matrix with distinct prescribed
  eigenvalues is conjugate to the diagonal matrix of these eigenvalues.
* `Matrix.exists_map_mul_eq_mul_diagonal_of_isRoot_charpoly`: over a domain, a matrix with
  distinct prescribed eigenvalues is conjugate over the fraction field to the diagonal matrix of
  these eigenvalues.
* `Matrix.det_eq_prod_of_isRoot_charpoly`: over a domain, the determinant of a matrix with
  distinct prescribed eigenvalues is their product.
* `Matrix.exists_mul_eq_mul_diagonal_of_separable`: a matrix with split separable characteristic
  polynomial is conjugate to a diagonal matrix.
* `Matrix.isUnit_of_mul_eq_mul_diagonal`: an invertible matrix conjugate to a diagonal matrix has
  unit diagonal entries.
* `Matrix.injective_of_separable_of_mul_eq_mul_diagonal`: a diagonalization of a matrix with
  separable characteristic polynomial has distinct diagonal entries.
* `Matrix.exists_vecMul_eq_smul_of_rootMultiplicity_eq_one`: a simple root of the characteristic
  polynomial has a left eigenvector that is an eigenvector of every matrix in the commutant.
* `Matrix.ne_scalar_of_separable_charpoly`: over a nontrivial commutative ring, a matrix of size
  at least two with separable characteristic polynomial is not scalar.

## Provenance

`Matrix.exists_vecMul_eq_smul_of_rootMultiplicity_eq_one` is adapted from
`New.Space.row_mul_eq_smul_of_commute` in `src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Polynomial

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A matrix with distinct prescribed eigenvalues is diagonalizable with exactly those diagonal
entries.** If `x` is injective and every `x i` is a root of the characteristic polynomial of `M`,
eigenvectors for the `x i` form a basis, and the matrix `P` of this basis satisfies
`M * P = P * diagonal x`. -/
theorem exists_mul_eq_mul_diagonal_of_isRoot_charpoly {F : Type*} [Field F] (M : Matrix ι ι F)
    {x : ι → F} (hx : Function.Injective x) (hM : ∀ i, M.charpoly.IsRoot (x i)) :
    ∃ P : GL ι F, M * P = P * diagonal x := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨1, Subsingleton.elim _ _⟩
  set f := Matrix.toLin' M
  have hev (i : ι) : Module.End.HasEigenvalue f (x i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, show f = M.mulVecLin from M.toLin'_apply',
      Matrix.charpoly_mulVecLin]
    exact hM i
  choose v hv using fun i ↦ (hev i).exists_hasEigenvector
  have hli : LinearIndependent F v := Module.End.eigenvectors_linearIndependent' f x hx v hv
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let _ := (Pi.basisFun F ι).invertibleToMatrix b
  have hd : LinearMap.toMatrix b b f = diagonal x :=
    (b.toMatrix_eq_diagonal_iff b f x).2 fun i ↦ by simpa [b] using (hv i).apply_eq_smul
  refine ⟨unitOfInvertible ((Pi.basisFun F ι).toMatrix b), ?_⟩
  rw [val_unitOfInvertible, ← hd, basis_toMatrix_mul_linearMap_toMatrix,
    mul_basis_toMatrix (Pi.basisFun F ι) b (Pi.basisFun F ι), Matrix.toLin_eq_toLin']

/-- **A matrix over a domain with distinct prescribed eigenvalues is diagonalizable over the
fraction field.** If `x` is injective and every `x i` is a root of the characteristic polynomial
of `M`, the image of `M` over `FractionRing R` is conjugate to the diagonal matrix of the images of
the `x i`. -/
theorem exists_map_mul_eq_mul_diagonal_of_isRoot_charpoly {R : Type*} [CommRing R] [IsDomain R]
    (M : Matrix ι ι R) {x : ι → R} (hx : Function.Injective x)
    (hM : ∀ i, M.charpoly.IsRoot (x i)) :
    ∃ P : GL ι (FractionRing R), M.map (algebraMap R (FractionRing R)) * P =
      P * diagonal (algebraMap R (FractionRing R) ∘ x) :=
  (M.map _).exists_mul_eq_mul_diagonal_of_isRoot_charpoly
    ((IsFractionRing.injective R _).comp hx) fun i ↦ by
      rw [charpoly_map]
      exact (hM i).map _

/-- **The determinant of a matrix over a domain with distinct prescribed eigenvalues.** If `x` is
injective and every `x i` is a root of the characteristic polynomial of `M`, then
`M.det = ∏ i, x i`. -/
theorem det_eq_prod_of_isRoot_charpoly {R : Type*} [CommRing R] [IsDomain R] {M : Matrix ι ι R}
    {x : ι → R} (hx : Function.Injective x) (hM : ∀ i, M.charpoly.IsRoot (x i)) :
    M.det = ∏ i, x i := by
  obtain ⟨P, hP⟩ := M.exists_map_mul_eq_mul_diagonal_of_isRoot_charpoly hx hM
  apply IsFractionRing.injective R (FractionRing R)
  rw [RingHom.map_det, map_prod]
  exact det_eq_prod_of_mul_eq_mul_diagonal hP

/-- **A matrix with split separable characteristic polynomial is diagonalizable**: there are an
invertible `P` and a diagonal matrix `diagonal d` with `M * P = P * diagonal d`. -/
theorem exists_mul_eq_mul_diagonal_of_separable {F : Type*} [Field F] (M : Matrix ι ι F)
    (hs : M.charpoly.Splits) (hM : M.charpoly.Separable) :
    ∃ (P : GL ι F) (d : ι → F), M * P = P * diagonal d := by
  classical
  set s := M.charpoly.roots.toFinset
  have hcard : Fintype.card s = Fintype.card ι := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hM),
      ← hs.natDegree_eq_card_roots, charpoly_natDegree_eq_dim]
  let e : ι ≃ s := Fintype.equivOfCardEq hcard.symm
  obtain ⟨P, hP⟩ := M.exists_mul_eq_mul_diagonal_of_isRoot_charpoly
    (Subtype.coe_injective.comp e.injective) fun i ↦ by
      have := (e i).property
      rwa [Multiset.mem_toFinset, mem_roots hM.ne_zero] at this
  exact ⟨P, _, hP⟩

/-- If an invertible matrix `M` satisfies `M * P = P * diagonal d` for an invertible `P`, then every
diagonal entry `d i` is a unit. -/
theorem isUnit_of_mul_eq_mul_diagonal {R : Type*} [CommRing R] {M : Matrix ι ι R} (hM : IsUnit M)
    {P : GL ι R} {d : ι → R} (h : M * P = P * diagonal d) (i : ι) : IsUnit (d i) := by
  have hdet := congrArg det h
  rw [det_mul, det_mul, det_diagonal, mul_comm] at hdet
  have hprod : IsUnit (∏ j, d j) := isUnit_of_mul_isUnit_right (hdet ▸
    ((isUnit_iff_isUnit_det _).1 (Units.isUnit P)).mul ((isUnit_iff_isUnit_det _).1 hM))
  exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) hprod

/-- The diagonal entries of a diagonalization of a matrix with separable characteristic polynomial
are distinct. -/
theorem injective_of_separable_of_mul_eq_mul_diagonal {R : Type*} [CommRing R] [Nontrivial R]
    {M : Matrix ι ι R} (hsep : M.charpoly.Separable) {P : GL ι R} {d : ι → R}
    (hP : M * P = P * diagonal d) : Function.Injective d := by
  rw [charpoly_eq_prod_of_mul_eq_mul_diagonal hP] at hsep
  exact fun i j hij ↦ hsep.inj_of_prod_X_sub_C (Finset.mem_univ i) (Finset.mem_univ j) hij

/-- A square matrix of size at least two over a nontrivial commutative ring with separable
characteristic polynomial is not a scalar matrix. -/
theorem ne_scalar_of_separable_charpoly {R : Type*} [CommRing R] [Nontrivial R] [Nontrivial ι]
    {M : Matrix ι ι R} (hsep : M.charpoly.Separable) (c : R) : M ≠ scalar ι c := by
  rintro rfl
  rw [scalar_apply, charpoly_diagonal, Finset.prod_const, Finset.card_univ] at hsep
  exact (Fintype.one_lt_card (α := ι)).ne' (hsep.of_pow (not_isUnit_X_sub_C c)
    Fintype.card_ne_zero).2

/-- If `r` is a simple root of the characteristic polynomial of `A`, then `r` has a left
eigenvector `v`, and every matrix that commutes with `A` multiplies `v` by a scalar. -/
theorem exists_vecMul_eq_smul_of_rootMultiplicity_eq_one {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι F} {r : F} (hr : A.charpoly.rootMultiplicity r = 1) :
    ∃ v : ι → F, v ≠ 0 ∧ v ᵥ* A = r • v ∧ ∀ t, Commute t A → ∃ a : F, v ᵥ* t = a • v := by
  let f : Module.End F (ι → F) := Aᵀ.mulVecLin
  have hf (v : ι → F) : f v = v ᵥ* A := by simp [f]
  have hf_char : f.charpoly = A.charpoly := by rw [charpoly_mulVecLin, charpoly_transpose]
  have hev : f.HasEigenvalue r := (Module.End.hasEigenvalue_iff_isRoot_charpoly f r).2
    (hf_char ▸ (Polynomial.rootMultiplicity_pos'.1 (hr ▸ one_pos)).2)
  -- the eigenspace is a line, as `r` is a simple root
  have h_rank : Module.finrank F (f.eigenspace r) = 1 := by
    refine le_antisymm ((LinearMap.finrank_eigenspace_le f r).trans ?_)
      (Submodule.one_le_finrank_iff.2 hev)
    rw [hf_char, hr]
  obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
  have hvA : v ᵥ* A = r • v := by rw [← hf, hv.apply_eq_smul]
  refine ⟨v, hv.2, hvA, fun t ht ↦ ?_⟩
  have h_mem : v ᵥ* t ∈ f.eigenspace r := by
    rw [Module.End.mem_eigenspace_iff, hf, vecMul_vecMul, ht.eq, ← vecMul_vecMul, hvA, smul_vecMul]
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one h_rank (x := ⟨v, hv.1⟩)
    (fun h ↦ hv.2 (congrArg Subtype.val h)) ⟨_, h_mem⟩
  exact ⟨a, (congrArg Subtype.val ha).symm⟩

end Matrix
