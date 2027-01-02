/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Data.Multiset.Bind
import TauCeti.LinearAlgebra.Eigenspace.Triangularization
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# The characteristic polynomial of a Kronecker product

The Kronecker product `A ⊗ₖ B` of two upper triangular matrices is upper triangular for the
lexicographic order on pairs of indices, with diagonal the products of the diagonal entries. Over
a field where the characteristic polynomials of `A` and `B` split, Schur triangularization
(`LinearMap.exists_basis_toMatrix_isUpperTriangular`) reduces to this case, so the characteristic
polynomial of `A ⊗ₖ B` is `∏ (X - α * β)`, the product running over all pairs of a root `α` of
that of `A` and a root `β` of that of `B`, counted with multiplicity.

So the characteristic polynomial of `A ⊗ₖ B` is determined by those of `A` and `B`, over any
commutative ring: it is that of the Kronecker product of their companion matrices. Over a domain
this follows by mapping to an algebraic closure of its fraction field; in general, by specializing
the identity for the generic matrices, whose entries are independent variables over `ℤ`.

## Main results

* `Matrix.charpoly_kronecker_of_isUpperTriangular`: the characteristic polynomial of the Kronecker
  product `A ⊗ₖ B` of two upper triangular matrices is the product of the `X - A i i * B j j`.
* `Matrix.charpoly_kronecker_of_splits`, `Matrix.map_charpoly_kronecker`: if the characteristic
  polynomials of `A` and `B` split, possibly after mapping to a field, that of `A ⊗ₖ B` is the
  product of the `X - α * β` over pairs of roots.
* `Matrix.IsEigenvalueEnumeration.kronecker`: the eigenvalues of `A ⊗ₖ B` in terms of those of `A`
  and `B`, over any domain that contains the latter.
* `Matrix.map_charpoly_kronecker_companion`: the characteristic polynomial of the Kronecker
  product of the companion matrices of two monic polynomials commutes with ring homomorphisms.
* `Matrix.charpoly_kronecker_eq_companion`: over any commutative ring, the characteristic
  polynomial of `A ⊗ₖ B` is that of the Kronecker product of the companion matrices of the
  characteristic polynomials of `A` and `B`.
* `Matrix.charpoly_kronecker_eq_map_companion`: if those characteristic polynomials are images of
  monic polynomials `P` and `Q` under a ring homomorphism, that of `A ⊗ₖ B` is the image of that
  of the Kronecker product of the companion matrices of `P` and `Q`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2, Stabilités
  (1.2.5)(ii).
-/

public section

open Polynomial
open scoped Kronecker

namespace Matrix

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- The characteristic polynomial of the Kronecker product of two upper triangular matrices is the
product of the `X - C (A i i * B j j)` over its diagonal entries. -/
theorem charpoly_kronecker_of_isUpperTriangular [LinearOrder m] [LinearOrder n]
    {A : Matrix m m R} {B : Matrix n n R} (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (A ⊗ₖ B).charpoly = ∏ i, ∏ j, (X - C (A i i * B j j)) := by
  rw [← charpoly_reindex toLex, charpoly_of_isUpperTriangular _ (hA.kronecker hB),
    ← Fintype.prod_prod_type']
  refine Fintype.prod_equiv toLex.symm _ _ fun x ↦ ?_
  rw [reindex_apply, submatrix_apply, kroneckerMap_apply]

/-- Over a field where the characteristic polynomials of `A` and `B` split, the characteristic
polynomial of `A ⊗ₖ B` is the product of the `X - C (α * β)` over all pairs of a root `α` of that
of `A` and a root `β` of that of `B`, counted with multiplicity. -/
theorem charpoly_kronecker_of_splits {K : Type*} [Field K] {A : Matrix m m K} {B : Matrix n n K}
    (hA : A.charpoly.Splits) (hB : B.charpoly.Splits) :
    (A ⊗ₖ B).charpoly =
      (((A.charpoly.roots ×ˢ B.charpoly.roots).map fun x ↦ x.1 * x.2).map (X - C ·)).prod := by
  let b := Pi.basisFun K m
  let e := Pi.basisFun K n
  rw [← charpoly_toLin _ (b.tensorProduct e), toLin_kronecker]
  rw [← charpoly_toLin A b] at hA ⊢
  rw [← charpoly_toLin B e] at hB ⊢
  -- Schur triangularization of `A` and `B` makes their Kronecker product upper triangular.
  obtain ⟨b', hbtri, hα⟩ := (toLin b b A).exists_basis_toMatrix_isUpperTriangular hA
  obtain ⟨e', hetri, hβ⟩ := (toLin e e B).exists_basis_toMatrix_isUpperTriangular hB
  rw [← LinearMap.charpoly_toMatrix _ (b'.tensorProduct e'), TensorProduct.toMatrix_map,
    charpoly_kronecker_of_isUpperTriangular hbtri hetri, ← hα, ← hβ]
  simp only [Multiset.map_map, Function.comp_def, Multiset.prod_map_product_eq_prod_prod,
    Finset.prod_eq_multiset_prod]

/-- The image under a ring homomorphism `φ` into a field of the characteristic polynomial of a
Kronecker product `A ⊗ₖ B`, when the images of those of `A` and `B` split, is the product of the
`X - C (α * β)` over all pairs of a root `α` of the image of that of `A` and a root `β` of the
image of that of `B`, counted with multiplicity. -/
theorem map_charpoly_kronecker {K : Type*} [Field K] (φ : R →+* K) {A : Matrix m m R}
    {B : Matrix n n R} (hA : (A.charpoly.map φ).Splits) (hB : (B.charpoly.map φ).Splits) :
    (A ⊗ₖ B).charpoly.map φ = ((((A.charpoly.map φ).roots ×ˢ (B.charpoly.map φ).roots).map
      fun x ↦ x.1 * x.2).map (X - C ·)).prod := by
  rw [← charpoly_map] at hA hB
  rw [← charpoly_map, map_kronecker, ← charpoly_map, ← charpoly_map]
  exact charpoly_kronecker_of_splits hA hB

/-- **The eigenvalues of a Kronecker product.** If the `α i` are the eigenvalues of `A` and the
`β j` those of `B`, with multiplicity, then those of `A ⊗ₖ B` are the products `α i * β j`. The
matrices need not be diagonalizable. -/
theorem IsEigenvalueEnumeration.kronecker [IsDomain R] {A : Matrix m m R} {B : Matrix n n R}
    {α : m → R} {β : n → R} (hA : A.IsEigenvalueEnumeration α) (hB : B.IsEigenvalueEnumeration β) :
    (A ⊗ₖ B).IsEigenvalueEnumeration fun x ↦ α x.1 * β x.2 := by
  -- The eigenvalues may be computed over the field of fractions of `R`.
  have hφ := IsFractionRing.injective R (FractionRing R)
  rw [← isEigenvalueEnumeration_map_iff hφ] at hA hB ⊢
  rw [map_kronecker, isEigenvalueEnumeration_iff_charpoly_eq_prod,
    charpoly_kronecker_of_splits hA.splits hB.splits,
    ← (isEigenvalueEnumeration_iff_map_univ _ _).1 hA,
    ← (isEigenvalueEnumeration_iff_map_univ _ _).1 hB, ← Multiset.prodMap_map_product,
    ← Finset.product_val, Finset.univ_product_univ, Multiset.map_map, Multiset.map_map]
  simp

/-- Mapping along a ring homomorphism `φ` commutes with taking the characteristic polynomial of the
Kronecker product of the companion matrices of monic polynomials `P` and `Q`. -/
theorem map_charpoly_kronecker_companion {S : Type*} [CommRing S] [Nontrivial R] (φ : S →+* R)
    {P Q : S[X]} (hP : P.Monic) (hQ : Q.Monic) :
    (P.companion ⊗ₖ Q.companion).charpoly.map φ =
      ((P.map φ).companion ⊗ₖ (Q.map φ).companion).charpoly := by
  rw [← charpoly_map, map_kronecker, map_companion hP, map_companion hQ, kroneckerMap_reindex,
    charpoly_reindex]

/-- `Matrix.charpoly_kronecker_eq_companion` over a domain, by mapping to an algebraic closure of
its fraction field. -/
private theorem charpoly_kronecker_eq_companion_of_isDomain [IsDomain R] (A : Matrix m m R)
    (B : Matrix n n R) :
    (A ⊗ₖ B).charpoly = (A.charpoly.companion ⊗ₖ B.charpoly.companion).charpoly := by
  let φ := algebraMap R (AlgebraicClosure (FractionRing R))
  have hφ : Function.Injective φ := by
    rw [show φ = (algebraMap (FractionRing R) _).comp (algebraMap R (FractionRing R)) from
      IsScalarTower.algebraMap_eq _ _ _]
    exact (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).injective.comp
      (IsFractionRing.injective R _)
  refine Polynomial.map_injective φ hφ ?_
  rw [map_charpoly_kronecker φ (IsAlgClosed.splits _) (IsAlgClosed.splits _),
    map_charpoly_kronecker φ (IsAlgClosed.splits _) (IsAlgClosed.splits _),
    charpoly_companion A.charpoly_monic, charpoly_companion B.charpoly_monic]

/-- Over any commutative ring, the characteristic polynomial of `A ⊗ₖ B` is determined by those
of `A` and `B`: it is that of the Kronecker product of their companion matrices. -/
theorem charpoly_kronecker_eq_companion (A : Matrix m m R) (B : Matrix n n R) :
    (A ⊗ₖ B).charpoly = (A.charpoly.companion ⊗ₖ B.charpoly.companion).charpoly := by
  nontriviality R
  -- Specialize the identity for the generic matrices over the domain `ℤ[xᵢⱼ, yₖₗ]`.
  let Ag : Matrix m m (MvPolynomial (m × m ⊕ n × n) ℤ) := of fun i j ↦ .X (.inl (i, j))
  let Bg : Matrix n n (MvPolynomial (m × m ⊕ n × n) ℤ) := of fun k l ↦ .X (.inr (k, l))
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (Sum.elim (fun x : m × m ↦ A x.1 x.2) fun x : n × n ↦ B x.1 x.2)
  have hA : Ag.map φ = A := by ext; simp [Ag, φ]
  have hB : Bg.map φ = B := by ext; simp [Bg, φ]
  rw [← hA, ← hB, charpoly_map, charpoly_map,
    ← map_charpoly_kronecker_companion φ Ag.charpoly_monic Bg.charpoly_monic,
    ← charpoly_kronecker_eq_companion_of_isDomain, ← charpoly_map, map_kronecker]

/-- If the characteristic polynomials of `A` and `B` are the images under `φ : S →+* R` of monic
polynomials `P` and `Q`, then that of `A ⊗ₖ B` is the image of that of the Kronecker product of the
companion matrices of `P` and `Q`. -/
theorem charpoly_kronecker_eq_map_companion {S : Type*} [CommRing S] (φ : S →+* R)
    {A : Matrix m m R} {B : Matrix n n R} {P Q : S[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hA : A.charpoly = P.map φ) (hB : B.charpoly = Q.map φ) :
    (A ⊗ₖ B).charpoly = (P.companion ⊗ₖ Q.companion).charpoly.map φ := by
  nontriviality R
  rw [charpoly_kronecker_eq_companion, hA, hB, map_charpoly_kronecker_companion φ hP hQ]

end Matrix
