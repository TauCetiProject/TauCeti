/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Basis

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

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.c, for the weight decomposition of a representation
  of a diagonalizable group.
-/

public section

open TauCeti Module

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
