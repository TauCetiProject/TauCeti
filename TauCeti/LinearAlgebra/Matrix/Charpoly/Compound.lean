/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Combinatorics.Colex
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration
public import TauCeti.LinearAlgebra.Matrix.Compound
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import TauCeti.Combinatorics.Colex
import TauCeti.Data.Set.PowersetCard
import TauCeti.LinearAlgebra.Eigenspace.Triangularization
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# The characteristic polynomial of a compound matrix

The `r`-th compound matrix `A.compound r` of a square matrix `A`, indexed by the `r`-element
subsets of its index type, is the matrix of the `r`-th exterior power of the endomorphism `A`
(`Matrix.toMatrix_exteriorPower_map_toLin'`). If `A` is upper triangular, so is its compound
matrix, for the colexicographic order on subsets, and the diagonal entry at a subset `S` is the
product of the diagonal entries `A i i`, `i ∈ S`. Over a field where the characteristic polynomial
of `A` splits, Schur triangularization (`LinearMap.exists_basis_toMatrix_isUpperTriangular`)
reduces to this case, so the characteristic polynomial of `A.compound r` is `∏ (X - ∏_{i ∈ S} αᵢ)`,
the product running over the `r`-element sub-multisets `S` of the roots `α` of that of `A`, that
is, over the `r`-element sets of positions in the list of roots counted with multiplicity.

So the characteristic polynomial of `A.compound r` is determined by that of `A`, over any
commutative ring: it is that of the compound matrix of the companion matrix of the characteristic
polynomial of `A`. Over a domain this follows by mapping to an algebraic closure of its fraction
field; in general, by specializing the identity for the generic matrix, whose entries are
independent variables over `ℤ`. This argument follows that of
`Matrix.charpoly_kronecker_eq_companion` for Kronecker products, in
`TauCeti.LinearAlgebra.Matrix.Kronecker.Charpoly`.

## Main results

* `Matrix.IsUpperTriangular.compound_apply_eq_zero`,
  `Matrix.IsUpperTriangular.blockTriangular_compound`: the compound matrix of an upper triangular
  matrix is upper triangular for the colexicographic order on subsets.
* `Matrix.IsUpperTriangular.compound_apply_self`: its diagonal entry at `S` is `∏_{i ∈ S} A i i`.
* `Matrix.charpoly_compound_of_isUpperTriangular`: its characteristic polynomial is the product
  of the `X - ∏_{i ∈ S} A i i`.
* `Matrix.charpoly_compound_of_splits`, `Matrix.map_charpoly_compound`: if the characteristic
  polynomial of `A` splits, possibly after mapping to a field, that of `A.compound r` is the
  product of the `X - ∏ S` over the `r`-element sub-multisets `S` of its roots.
* `Matrix.IsEigenvalueEnumeration.compound`: the eigenvalues of `A.compound r` in terms of those of
  `A`, over any domain that contains the latter.
* `Matrix.charpoly_compound_eq_companion`: over any commutative ring, the characteristic
  polynomial of `A.compound r` is that of the compound matrix of the companion matrix of the
  characteristic polynomial of `A`.
* `Matrix.charpoly_compound_eq_map_companion`: if that characteristic polynomial is the image of
  a monic polynomial `P` under a ring homomorphism, that of `A.compound r` is the image of that of
  the compound matrix of the companion matrix of `P`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.5, proof of (1.5.3).
* J. S. Milne, *Abelian Varieties*, version 2.00 (2008), Chapter II, Corollary 1.5 and
  Remark 1.6(a).
-/

public section

open Polynomial Finset Finset.Colex Set.powersetCard

namespace Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] {A : Matrix ι ι R} {r : ℕ}

/-- **Compound matrices of upper triangular matrices are upper triangular.** If `A` is upper
triangular, the entry of `A.compound r` at `(S, T)` vanishes when `T` is smaller than `S` in the
colexicographic order. -/
theorem IsUpperTriangular.compound_apply_eq_zero (hA : A.IsUpperTriangular)
    {S T : Set.powersetCard ι r} (h : toColex (T : Finset ι) < toColex (S : Finset ι)) :
    A.compound r S T = 0 := by
  rw [compound_apply, det_apply]
  refine sum_eq_zero fun σ _ ↦ ?_
  -- Every term of the Leibniz expansion has a factor below the diagonal.
  suffices ∃ i, A (ofFinEmbEquiv.symm S (σ i)) (ofFinEmbEquiv.symm T i) = 0 by
    obtain ⟨i, hi⟩ := this
    rw [prod_eq_zero (mem_univ i) (by simpa using hi), smul_zero]
  by_contra! hne
  have hle := toColex_image_le_toColex_image_of_le (s := ofFinEmbEquiv.symm S ∘ σ)
    (ofFinEmbEquiv.symm T).injective fun i ↦ not_lt.1 fun hlt ↦ hne i (hA hlt)
  rw [← image_image, image_univ_equiv, image_ofFinEmbEquiv_symm_univ,
    image_ofFinEmbEquiv_symm_univ] at hle
  exact h.not_ge hle

/-- The compound matrix of an upper triangular matrix is block triangular for the
colexicographic order on subsets, with blocks of size one. -/
theorem IsUpperTriangular.blockTriangular_compound (hA : A.IsUpperTriangular) (r : ℕ) :
    (A.compound r).BlockTriangular fun S ↦ toColex (S : Finset ι) :=
  fun _ _ h ↦ hA.compound_apply_eq_zero h

/-- The diagonal entry of the compound matrix of an upper triangular matrix `A` at a subset `S` is
the product of the diagonal entries `A i i`, `i ∈ S`. -/
theorem IsUpperTriangular.compound_apply_self (hA : A.IsUpperTriangular)
    (S : Set.powersetCard ι r) : A.compound r S S = ∏ i ∈ (S : Finset ι), A i i := by
  rw [compound_apply,
    det_of_isUpperTriangular (hA.submatrix_of_strictMono (ofFinEmbEquiv.symm S).strictMono)]
  exact prod_comp_ofFinEmbEquiv_symm S fun i ↦ A i i

variable [Fintype ι]

/-- The characteristic polynomial of the compound matrix of an upper triangular matrix `A` is the
product of the `X - C (∏_{i ∈ S} A i i)` over the `r`-element subsets `S`. -/
theorem charpoly_compound_of_isUpperTriangular (hA : A.IsUpperTriangular) (r : ℕ) :
    (A.compound r).charpoly =
      ∏ S : Set.powersetCard ι r, (X - C (∏ i ∈ (S : Finset ι), A i i)) := by
  rw [charpoly, (hA.blockTriangular_compound r).charmatrix.det_eq_prod_diag
    fun S T h ↦ Subtype.ext (toColex.injective h)]
  simp only [charmatrix_apply_eq, hA.compound_apply_self]

/-- Over a field where the characteristic polynomial of `A` splits, that of `A.compound r` is the
product of the `X - C S.prod` over the `r`-element sub-multisets `S` of its roots, counted with
multiplicity. -/
theorem charpoly_compound_of_splits {K : Type*} [Field K] {A : Matrix ι ι K}
    (hA : A.charpoly.Splits) (r : ℕ) :
    (A.compound r).charpoly =
      (((A.charpoly.roots.powersetCard r).map Multiset.prod).map (X - C ·)).prod := by
  let b := Pi.basisFun K ι
  rw [← toMatrix_exteriorPower_map_toLin', LinearMap.charpoly_toMatrix]
  rw [← charpoly_toLin A b, toLin_eq_toLin'] at hA ⊢
  -- Schur triangularization of `A` makes its compound matrix upper triangular.
  obtain ⟨b', hbtri, hα⟩ := (toLin' A).exists_basis_toMatrix_isUpperTriangular hA
  rw [← LinearMap.charpoly_toMatrix _ (b'.exteriorPower r),
    b'.toMatrix_exteriorPower_map_eq_compound b', charpoly_compound_of_isUpperTriangular hbtri,
    ← hα, Multiset.map_map]
  exact prod_eq_multiset_prod_powersetCard _ (fun x ↦ X - C x) r

/-- The image under a ring homomorphism `φ` into a field of the characteristic polynomial of
`A.compound r`, when the image of that of `A` splits, is the product of the `X - C S.prod` over the
`r`-element sub-multisets `S` of the roots of the image of that of `A`, counted with
multiplicity. -/
theorem map_charpoly_compound {K : Type*} [Field K] (φ : R →+* K)
    (hA : (A.charpoly.map φ).Splits) (r : ℕ) :
    (A.compound r).charpoly.map φ =
      ((((A.charpoly.map φ).roots.powersetCard r).map Multiset.prod).map (X - C ·)).prod := by
  rw [← charpoly_map] at hA ⊢
  rw [← charpoly_map, ← compound_map]
  exact charpoly_compound_of_splits hA r

/-- **The eigenvalues of a compound matrix.** If the `α i` are the eigenvalues of `A`, with
multiplicity, then those of the `r`-th compound matrix of `A` are the products `∏ i ∈ S, α i` over
the `r`-element sets `S` of indices. The matrix `A` need not be diagonalizable. -/
theorem IsEigenvalueEnumeration.compound [IsDomain R] {α : ι → R}
    (h : A.IsEigenvalueEnumeration α) (r : ℕ) :
    (A.compound r).IsEigenvalueEnumeration fun S ↦ ∏ i ∈ (S : Finset ι), α i := by
  -- The eigenvalues may be computed over the field of fractions of `R`.
  have hφ := IsFractionRing.injective R (FractionRing R)
  rw [← isEigenvalueEnumeration_map_iff hφ] at h ⊢
  rw [← compound_map, isEigenvalueEnumeration_iff_charpoly_eq_prod,
    charpoly_compound_of_splits h.splits, ← (isEigenvalueEnumeration_iff_map_univ _ _).1 h,
    Multiset.map_map]
  simpa using (prod_eq_multiset_prod_powersetCard (algebraMap R (FractionRing R) ∘ α)
    (fun x ↦ X - C x) r).symm

/-- Reindexing a square matrix along an order isomorphism does not change the characteristic
polynomial of its compound matrices. -/
theorem charpoly_compound_submatrix_orderIso {κ : Type*} [LinearOrder κ] [Fintype κ] (e : κ ≃o ι)
    (A : Matrix ι ι R) (r : ℕ) :
    ((A.submatrix e e).compound r).charpoly = (A.compound r).charpoly := by
  let g : Set.powersetCard κ r ≃ Set.powersetCard ι r := e.toEquiv.finsetCardCongr r
  rw [compound_submatrix_orderIso, ← charpoly_reindex g.symm (A.compound r)]
  congr 1
  ext S T
  simp only [reindex_apply, submatrix_apply]
  exact congr_arg₂ (A.compound r) (e.toEquiv.finsetCardCongr_apply_eq_map r S).symm
    (e.toEquiv.finsetCardCongr_apply_eq_map r T).symm

/-- Mapping along a ring homomorphism `φ` commutes with taking the characteristic polynomial of the
compound matrix of the companion matrix of a monic polynomial `P`. -/
theorem map_charpoly_compound_companion {S : Type*} [CommRing S] (φ : S →+* R) {P : S[X]}
    (hP : P.Monic) (r : ℕ) :
    (P.companion.compound r).charpoly.map φ = ((P.map φ).companion.compound r).charpoly := by
  nontriviality R
  rw [← charpoly_map, ← compound_map, map_companion hP, reindex_apply]
  exact charpoly_compound_submatrix_orderIso (Fin.castOrderIso (hP.natDegree_map φ).symm) _ r

/-- `Matrix.charpoly_compound_eq_companion` over a domain, by mapping to an algebraic closure of
its fraction field. -/
private theorem charpoly_compound_eq_companion_of_isDomain [IsDomain R] (A : Matrix ι ι R)
    (r : ℕ) : (A.compound r).charpoly = (A.charpoly.companion.compound r).charpoly := by
  let φ := algebraMap R (AlgebraicClosure (FractionRing R))
  have := FaithfulSMul.trans R (FractionRing R) (AlgebraicClosure (FractionRing R))
  refine Polynomial.map_injective φ (FaithfulSMul.algebraMap_injective R _) ?_
  rw [map_charpoly_compound φ (IsAlgClosed.splits _),
    map_charpoly_compound φ (IsAlgClosed.splits _), charpoly_companion A.charpoly_monic]

/-- Over any commutative ring, the characteristic polynomial of `A.compound r` is determined by
that of `A`: it is that of the compound matrix of its companion matrix. -/
theorem charpoly_compound_eq_companion (A : Matrix ι ι R) (r : ℕ) :
    (A.compound r).charpoly = (A.charpoly.companion.compound r).charpoly := by
  nontriviality R
  -- Specialize the identity for the generic matrix over the domain `ℤ[xᵢⱼ]`.
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom R) fun x : ι × ι ↦ A x.1 x.2
  rw [← mvPolynomialX_map_eval₂ (Int.castRingHom R) A, ← MvPolynomial.coe_eval₂Hom,
    compound_map, charpoly_map, charpoly_map,
    ← map_charpoly_compound_companion φ (mvPolynomialX ι ι ℤ).charpoly_monic,
    ← charpoly_compound_eq_companion_of_isDomain]

/-- If the characteristic polynomial of `A` is the image under `φ : S →+* R` of a monic polynomial
`P`, then that of `A.compound r` is the image of that of the compound matrix of the companion
matrix of `P`. -/
theorem charpoly_compound_eq_map_companion {S : Type*} [CommRing S] (φ : S →+* R) {P : S[X]}
    (hP : P.Monic) (hA : A.charpoly = P.map φ) (r : ℕ) :
    (A.compound r).charpoly = (P.companion.compound r).charpoly.map φ := by
  nontriviality R
  rw [charpoly_compound_eq_companion, hA, map_charpoly_compound_companion φ hP]

end Matrix
