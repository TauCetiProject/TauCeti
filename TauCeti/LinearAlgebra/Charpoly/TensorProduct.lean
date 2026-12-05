/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import TauCeti.LinearAlgebra.Eigenspace.Triangularization
import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion

/-!
# The characteristic polynomial of a tensor product

Let `f` and `g` be endomorphisms of finite free modules `M` and `N` over a commutative ring `R`.
After mapping to an algebraically closed field `Ω`, the characteristic polynomial of
`TensorProduct.map f g` on `M ⊗[R] N` is `∏ (X - α * β)`, the product running over all pairs of a
root `α` of the characteristic polynomial of `f` and a root `β` of that of `g` in `Ω`, counted
with multiplicity. So the eigenvalues of `f ⊗ g` are the products `α * β`, with multiplicity.

The proof triangularizes. The Kronecker product of two upper triangular matrices is upper
triangular for the lexicographic order on pairs of indices, with diagonal the products of the
diagonal entries. Over a field where both characteristic polynomials split, Schur
triangularization (`LinearMap.exists_basis_toMatrix_isUpperTriangular`) supplies bases in which
`f` and `g` are upper triangular, and their tensor product basis makes `f ⊗ g` upper triangular. The
general case passes to the matrices of `f` and `g` and maps them to `Ω`.

Since the characteristic polynomial of `f ⊗ g` is determined by those of `f` and `g`, integrality
of characteristic polynomials passes to tensor products: if those of `f` and `g` are images of
polynomials over a ring `S`, so is that of `f ⊗ g`. Indeed it is the image of the characteristic
polynomial of the Kronecker product of the companion matrices of those polynomials over `S`.

## Main results

* `Matrix.charpoly_kronecker_of_isUpperTriangular`: the characteristic polynomial of the
  Kronecker product of two upper triangular matrices is the product of the `X - A i i * B j j`.
* `LinearMap.charpoly_tensorProduct_of_splits`: over a field where the characteristic
  polynomials of `f` and `g` split, that of `f ⊗ g` is the product of the `X - α * β` over pairs
  of roots.
* `Matrix.map_charpoly_kronecker`, `LinearMap.map_charpoly_tensorProduct`: the same after mapping
  to an algebraically closed field, over any commutative ring.
* `LinearMap.aroots_charpoly_tensorProduct`: the roots of the characteristic polynomial of
  `f ⊗ g` in an algebraically closed field are the products of those of `f` and `g`.
* `LinearMap.charpoly_tensorProduct_mem_lifts`: if the characteristic polynomials of `f` and `g`
  come from `S[X]`, so does that of `f ⊗ g`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2, Stabilités
  (1.2.5)(ii).
-/

public section

open Module Polynomial
open scoped Kronecker

namespace Matrix

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- The characteristic polynomial of the Kronecker product of two upper triangular matrices is the
product of the `X - C (A i i * B j j)` over its diagonal entries. -/
theorem charpoly_kronecker_of_isUpperTriangular [LinearOrder m] [LinearOrder n]
    {A : Matrix m m R} {B : Matrix n n R} (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (A ⊗ₖ B).charpoly = ∏ i, ∏ j, (X - C (A i i * B j j)) := by
  -- The Kronecker product is upper triangular for the lexicographic order on pairs of indices.
  let e : m × n ≃ m ×ₗ n := toLex
  have htri : (reindex e e (A ⊗ₖ B)).IsUpperTriangular := by
    intro i j (hji : j < i)
    rw [reindex_apply, submatrix_apply, kroneckerMap_apply]
    rcases Prod.Lex.lt_iff.mp hji with h | ⟨-, h'⟩
    · exact mul_eq_zero_of_left (hA h) _
    · exact mul_eq_zero_of_right _ (hB h')
  rw [← charpoly_reindex e, charpoly_of_isUpperTriangular _ htri, ← Fintype.prod_prod_type']
  exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl

end Matrix

namespace LinearMap

section Field

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Over a field where the characteristic polynomials of `f` and `g` split, the characteristic
polynomial of `f ⊗ g` is the product of the `X - C (α * β)` over all pairs of a root `α` of that
of `f` and a root `β` of that of `g`, counted with multiplicity. -/
theorem charpoly_tensorProduct_of_splits {f : V →ₗ[K] V} {g : W →ₗ[K] W}
    (hf : f.charpoly.Splits) (hg : g.charpoly.Splits) :
    (TensorProduct.map f g).charpoly =
      (((f.charpoly.roots ×ˢ g.charpoly.roots).map fun x ↦ x.1 * x.2).map (X - C ·)).prod := by
  obtain ⟨b, hbtri, hα⟩ := f.exists_basis_toMatrix_isUpperTriangular hf
  obtain ⟨e, hetri, hβ⟩ := g.exists_basis_toMatrix_isUpperTriangular hg
  rw [← charpoly_toMatrix _ (b.tensorProduct e), TensorProduct.toMatrix_map,
    Matrix.charpoly_kronecker_of_isUpperTriangular hbtri hetri, ← hα, ← hβ]
  simp only [Multiset.map_map, Function.comp_def, Multiset.prod_map_product_eq_prod_prod,
    Finset.prod_eq_multiset_prod]

end Field

end LinearMap

namespace Matrix

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n] {Ω : Type*} [Field Ω] [IsAlgClosed Ω]

/-- The image under a ring homomorphism `φ` into an algebraically closed field of the
characteristic polynomial of a Kronecker product `A ⊗ₖ B` is the product of the `X - C (α * β)`
over all pairs of a root `α` of the image of that of `A` and a root `β` of the image of that of
`B`, counted with multiplicity. -/
theorem map_charpoly_kronecker (φ : R →+* Ω) (A : Matrix m m R) (B : Matrix n n R) :
    (A ⊗ₖ B).charpoly.map φ = ((((A.charpoly.map φ).roots ×ˢ (B.charpoly.map φ).roots).map
      fun x ↦ x.1 * x.2).map (X - C ·)).prod := by
  have hmap : (A ⊗ₖ B).map φ = A.map φ ⊗ₖ B.map φ := by
    ext
    simp [kroneckerMap_apply]
  rw [← charpoly_map, hmap, ← charpoly_map, ← charpoly_map]
  set A' := A.map φ
  set B' := B.map φ
  let b := Pi.basisFun Ω m
  let e := Pi.basisFun Ω n
  rw [← charpoly_toLin _ (b.tensorProduct e), toLin_kronecker, ← charpoly_toLin A' b,
    ← charpoly_toLin B' e]
  exact LinearMap.charpoly_tensorProduct_of_splits (IsAlgClosed.splits _) (IsAlgClosed.splits _)

end Matrix

namespace LinearMap

section CommRing

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]
  (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]

/-- After mapping to an algebraically closed field `Ω`, the characteristic polynomial of `f ⊗ g`
is the product of the `X - C (α * β)` over all pairs of a root `α` in `Ω` of that of `f` and a root
`β` in `Ω` of that of `g`, counted with multiplicity. -/
theorem map_charpoly_tensorProduct (f : M →ₗ[R] M) (g : N →ₗ[R] N) :
    (TensorProduct.map f g).charpoly.map (algebraMap R Ω) =
      (((f.charpoly.aroots Ω ×ˢ g.charpoly.aroots Ω).map fun x ↦ x.1 * x.2).map
        (X - C ·)).prod := by
  classical
  let b := Module.Free.chooseBasis R M
  let e := Module.Free.chooseBasis R N
  rw [← charpoly_toMatrix _ (b.tensorProduct e), TensorProduct.toMatrix_map, aroots_def,
    aroots_def, ← charpoly_toMatrix f b, ← charpoly_toMatrix g e]
  exact Matrix.map_charpoly_kronecker _ _ _

/-- The roots in an algebraically closed field `Ω` of the characteristic polynomial of `f ⊗ g`
are the products `α * β` of a root `α` of that of `f` and a root `β` of that of `g`, counted with
multiplicity. -/
theorem aroots_charpoly_tensorProduct (f : M →ₗ[R] M) (g : N →ₗ[R] N) :
    (TensorProduct.map f g).charpoly.aroots Ω =
      (f.charpoly.aroots Ω ×ˢ g.charpoly.aroots Ω).map fun x ↦ x.1 * x.2 := by
  rw [aroots_def, map_charpoly_tensorProduct, roots_multiset_prod_X_sub_C]

end CommRing

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- If the characteristic polynomials of `f` and `g` are images of polynomials over a commutative
ring `S`, so is that of `f ⊗ g`. -/
theorem charpoly_tensorProduct_mem_lifts {S : Type*} [CommRing S] [Algebra S K]
    {f : V →ₗ[K] V} {g : W →ₗ[K] W} (hf : f.charpoly ∈ lifts (algebraMap S K))
    (hg : g.charpoly ∈ lifts (algebraMap S K)) :
    (TensorProduct.map f g).charpoly ∈ lifts (algebraMap S K) := by
  obtain ⟨P, hP, -, hPm⟩ := lifts_and_natDegree_eq_and_monic hf f.charpoly_monic
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_natDegree_eq_and_monic hg g.charpoly_monic
  -- The Kronecker product of the companion matrices of `P` and `Q` has the right charpoly.
  refine ⟨(P.companion ⊗ₖ Q.companion).charpoly, ?_⟩
  let ι := algebraMap K (AlgebraicClosure K)
  refine Polynomial.map_injective ι ι.injective ?_
  rw [coe_mapRingHom, map_map, Matrix.map_charpoly_kronecker, ← map_map, ← map_map,
    charpoly_companion hPm, charpoly_companion hQm, hP, hQ, ← aroots_def, ← aroots_def,
    map_charpoly_tensorProduct]

end LinearMap
