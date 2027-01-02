/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Basis
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Bases of weight vectors for a cocharacter

Let `l` be a cocharacter of an affine group and `V` a representation. If `V` has a basis `b` whose
vector `b i` has weight `wt i` for `l`, then the weight spaces and the weight filtration of `V` are
read off from the function `wt`:

* the weight-`n` space is spanned by the `b i` with `wt i = n`
  (`Module.Basis.cocharacterWeightSpace_eq_span`), so its dimension is the number of such `i`
  (`Module.Basis.finrank_cocharacterWeightSpace_eq_card`);
* the step `Fᵃ V` of the weight filtration is spanned by the `b i` with `a ≤ wt i`
  (`Module.Basis.weightFiltration_eq_span`);
* the determinant of the coefficient matrix restricts to the character `∑ i, wt i`
  (`Module.Basis.map_det_coefficientMatrix_eq_T`).

Over a principal ideal domain, for instance a field, every finite torsion-free representation has
such a basis (`BialgHom.exists_basis_mem_cocharacterWeightSpace`). If two cocharacters have the same
weight multiplicities on `V`, then `V` has a basis of weight vectors for each of them, with the same
index type and the same weights (`BialgHom.exists_basis_basis_mem_cocharacterWeightSpace`).

In any basis `b`, the weight of a vector can be read off from its matrix coefficients: a vector `v`
has weight `m` if and only if `l` sends the matrix coefficient of `v` and each coordinate functional
to the coordinate of `v` times `T ^ m`
(`Module.Basis.mem_cocharacterWeightSpace_iff_matrixCoefficient`), and `b i` has weight `m` if and
only if `l` sends the `i`-th column of the coefficient matrix to `T ^ m` times the `i`-th unit
vector (`Module.Basis.mem_cocharacterWeightSpace_iff_coefficientMatrix`). So in a basis of weight
vectors `l` sends the coefficient matrix to the diagonal matrix `diag(T ^ wt i)`, and a polynomial
in its entries to the value of the polynomial there (`Module.Basis.map_aeval_coefficientMatrix`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.c, for the weight decomposition of a representation
  of a diagonalizable group.
-/

public section

open TauCeti Module

namespace Module.Basis

open Comodule LaurentPolynomial
open scoped TensorProduct

section Semiring

variable {R H V ι : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [AddCommMonoid V]
  [Module R V] [Comodule R H V]

/-- A vector `v` has weight `m` for the cocharacter `l` if and only if `l` sends the matrix
coefficient of `v` and each coordinate functional of a basis to the corresponding coordinate of `v`
times `T ^ m`. -/
theorem mem_cocharacterWeightSpace_iff_matrixCoefficient (e : Basis ι R V)
    (l : H →ₐc[R] R[T;T⁻¹]) {v : V} {m : ℤ} :
    v ∈ l.cocharacterWeightSpace V m ↔
      ∀ k, l (matrixCoefficient (C := H) (e.coord k) v) = e.repr v k • T m := by
  classical
  -- Read both sides of the weight equation in the coordinates of `V ⊗ R[T;T⁻¹] = ι →₀ R[T;T⁻¹]`.
  rw [BialgHom.mem_cocharacterWeightSpace,
    ← (TensorProduct.equivFinsuppOfBasisLeft e).injective.eq_iff, Finsupp.ext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, matrixCoefficient_def,
    ← LinearMap.lTensor_def, e.equivFinsuppOfBasisLeft_lTensor_apply,
    TensorProduct.equivFinsuppOfBasisLeft_apply, LinearMap.rTensor_def]
  simp only [CoalgHom.coe_toLinearMap, BialgHom.coe_toCoalgHom]

/-- A basis vector `e i` has weight `m` for the cocharacter `l` if and only if `l` sends the `i`-th
column of the coefficient matrix of `e` to `T ^ m` times the `i`-th unit vector. -/
theorem mem_cocharacterWeightSpace_iff_coefficientMatrix [DecidableEq ι] (e : Basis ι R V)
    (l : H →ₐc[R] R[T;T⁻¹]) {i : ι} {m : ℤ} :
    e i ∈ l.cocharacterWeightSpace V m ↔
      ∀ k, l (coefficientMatrix (C := H) e k i) = if k = i then T m else 0 := by
  rw [e.mem_cocharacterWeightSpace_iff_matrixCoefficient]
  refine forall_congr' fun k ↦ ?_
  rw [coefficientMatrix_apply, e.repr_self_apply, ite_smul, one_smul, zero_smul]
  simp only [eq_comm (a := i)]

end Semiring

/-- **A cocharacter is diagonal in a basis of weight vectors.** If each `e i` has weight `w i` for
`l`, then `l` sends the value of a polynomial at the coefficient matrix of `e` to its value at the
diagonal matrix `diag(T ^ w i)`. -/
theorem map_aeval_coefficientMatrix {R H V ι : Type*} [CommSemiring R] [CommSemiring H]
    [Bialgebra R H] [AddCommMonoid V] [Module R V] [Comodule R H V] [DecidableEq ι]
    (e : Basis ι R V) {l : H →ₐc[R] R[T;T⁻¹]} {w : ι → ℤ}
    (hl : ∀ i, e i ∈ l.cocharacterWeightSpace V (w i)) (F : MvPolynomial (ι × ι) R) :
    l (MvPolynomial.aeval (fun q ↦ coefficientMatrix (C := H) e q.1 q.2) F) =
      MvPolynomial.aeval
        (fun q ↦ Matrix.diagonal (fun i ↦ (T (w i) : R[T;T⁻¹])) q.1 q.2) F := by
  rw [← BialgHom.coe_toAlgHom, MvPolynomial.comp_aeval_apply]
  congr 2
  funext q
  rw [BialgHom.coe_toAlgHom,
    (e.mem_cocharacterWeightSpace_iff_coefficientMatrix l).mp (hl q.2) q.1, Matrix.diagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl

end Module.Basis

namespace BialgHom

universe w

section Semiring

variable {R H V ι : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V] (l : H →ₐc[R] LaurentPolynomial R)
  (b : Basis ι R V) {wt : ι → ℤ} (hb : ∀ i, b i ∈ l.cocharacterWeightSpace V (wt i))
include hb

/-- In a basis of weight vectors, those of weight `n` span the weight-`n` space. -/
theorem _root_.Module.Basis.cocharacterWeightSpace_eq_span (n : ℤ) :
    l.cocharacterWeightSpace V n = Submodule.span R (b '' {i | wt i = n}) := by
  simp only [cocharacterWeightSpace_def] at hb ⊢
  simpa using b.diagonalizableGroupWeightSpace_eq_span _ hb (Multiplicative.ofAdd n)

/-- **Weight multiplicities count weight basis vectors.** In a basis of weight vectors, the
dimension of the weight-`n` space is the number of basis vectors of weight `n`. -/
theorem _root_.Module.Basis.finrank_cocharacterWeightSpace_eq_card [StrongRankCondition R] (n : ℤ) :
    finrank R (l.cocharacterWeightSpace V n) = Nat.card {i // wt i = n} := by
  simp only [cocharacterWeightSpace_def] at hb
  rw [cocharacterWeightSpace_def]
  exact (b.finrank_diagonalizableGroupWeightSpace_eq_card _ hb (Multiplicative.ofAdd n)).trans
    (by simp)

/-- In a basis of weight vectors, those of weight at least `a` span the filtration step at `a`. -/
theorem _root_.Module.Basis.weightFiltration_eq_span (a : ℤ) :
    l.weightFiltration V a = Submodule.span R (b '' {i | a ≤ wt i}) := by
  simp only [weightFiltration_def, b.cocharacterWeightSpace_eq_span l hb,
    ← Submodule.span_iUnion₂, ← Set.image_iUnion₂]
  congr 2
  ext i
  simp

end Semiring

/-- If the vectors of a finite basis have weights `wt i`, the cocharacter maps the determinant of
the coefficient matrix to `Tⁿ`, where `n` is the sum of the `wt i`. -/
theorem _root_.Module.Basis.map_det_coefficientMatrix_eq_T {R H V ι : Type*} [CommRing R]
    [CommRing H] [Bialgebra R H] [AddCommMonoid V] [Module R V] [Comodule R H V] [Fintype ι]
    [DecidableEq ι] (l : H →ₐc[R] LaurentPolynomial R) (b : Basis ι R V) {wt : ι → ℤ}
    (hb : ∀ i, b i ∈ l.cocharacterWeightSpace V (wt i)) :
    l (Comodule.coefficientMatrix (C := H) b).det = LaurentPolynomial.T (∑ i, wt i) := by
  simp only [cocharacterWeightSpace_def] at hb
  have h := DiagonalizableGroup.map_det_coefficientMatrix_of_forall_mem_weightSpace
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l) b hb
  rw [← ofAdd_sum] at h
  refine (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).injective (h.trans ?_)
  simp [LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T]

variable {R H : Type*} {V : Type w} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Semiring H]
  [Bialgebra R H] [AddCommGroup V] [Module R V] [Comodule R H V] [Module.Finite R V]
  [Module.IsTorsionFree R V] (l l' : H →ₐc[R] LaurentPolynomial R)

variable (V) in
/-- **Every finite torsion-free representation has a basis of weight vectors** for a given
cocharacter, over a principal ideal domain. -/
theorem exists_basis_mem_cocharacterWeightSpace :
    ∃ (ι : Type w) (_ : Fintype ι) (b : Basis ι R V) (wt : ι → ℤ),
      ∀ i, b i ∈ l.cocharacterWeightSpace V (wt i) := by
  simp only [cocharacterWeightSpace_def]
  obtain ⟨ι, hι, b, wt, hb⟩ := DiagonalizableGroup.exists_basis_mem_weightSpace V
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom
  exact ⟨ι, hι, b, fun i ↦ (wt i).toAdd, hb⟩

variable {l l'} in
/-- If two cocharacters have the same weight multiplicities on a finite torsion-free `V` over a
principal ideal domain, then `V` has a basis of weight vectors for each of them with the same
weights. -/
theorem exists_basis_basis_mem_cocharacterWeightSpace
    (h : ∀ n, finrank R (l.cocharacterWeightSpace V n) =
      finrank R (l'.cocharacterWeightSpace V n)) :
    ∃ (ι : Type w) (_ : Fintype ι) (b b' : Basis ι R V) (wt : ι → ℤ),
      (∀ i, b i ∈ l.cocharacterWeightSpace V (wt i)) ∧
        ∀ i, b' i ∈ l'.cocharacterWeightSpace V (wt i) := by
  obtain ⟨ι, hι, b, wt, hb⟩ := l.exists_basis_mem_cocharacterWeightSpace V
  obtain ⟨ι', hι', b', wt', hb'⟩ := l'.exists_basis_mem_cocharacterWeightSpace V
  -- The two weight functions have fibers of the same size, so they agree after reindexing.
  have hfiber (n : ℤ) : Nonempty ({i // wt i = n} ≃ {i // wt' i = n}) := by
    rw [← Finite.card_eq, ← b.finrank_cocharacterWeightSpace_eq_card l hb, h,
      b'.finrank_cocharacterWeightSpace_eq_card l' hb']
  let e (n : ℤ) := (hfiber n).some
  refine ⟨ι, hι, b, b'.reindex (Equiv.ofFiberEquiv e).symm, wt, hb, fun i ↦ ?_⟩
  rw [Basis.reindex_apply, Equiv.symm_symm, ← Equiv.ofFiberEquiv_map e i]
  exact hb' _

end BialgHom
