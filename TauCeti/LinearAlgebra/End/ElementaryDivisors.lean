/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.SigmaParts
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion.Module
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
import Mathlib.RingTheory.IsAdjoinRoot
import TauCeti.Algebra.DirectSum.FiniteSupport

/-!
# Endomorphisms with prescribed elementary divisors

An endomorphism `g` of a free module `V` of finite rank over a commutative ring `R` makes `V` an
`R[X]`-module `Module.AEval' g`, on which `X` acts by `g`. This file determines which products of
cyclic modules arise in this way.

* For monic polynomials `p i`, finite in number, the product of the modules `R[X] ⧸ (p i)` is the
  module of an endomorphism of `V` exactly when the degrees of the `p i` add up to the rank of `V`
  (`TauCeti.exists_end_linearEquiv_pi_quotient_iff`).
* Let `V` be a finite-dimensional vector space over a field `K`, and let `Φ` assign a partition to
  each monic irreducible polynomial `f`. The direct sum of the modules `K[X] ⧸ (f ^ m)`, over all
  `f` and all parts `m` of `Φ f`, is the module of an endomorphism of `V` exactly when only finitely
  many `Φ f` are nonempty and `∑ f, |Φ f| * deg f = dim V`
  (`TauCeti.exists_end_linearEquiv_directSum_partition_iff`).

In the second statement, the family `Φ` is the type of the endomorphism under similarity: its parts
at `f` are the exponents of the elementary divisors that are powers of `f`. The matrix form is
`TauCeti.exists_matrix_linearEquiv_directSum_partition_iff`. An explicit matrix with the type `Φ` is
the block diagonal matrix of the companion matrices of the polynomials `f ^ m`
(`TauCeti.exists_linearEquiv_blockDiagonal'_companion_partition`), and the matrices conjugate to it
are exactly those with the type `Φ`
(`Matrix.isConj_reindex_blockDiagonal'_companion_partition_iff`).

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  §1.10, pp. 90–91.
* The construction of an endomorphism with a prescribed family of partitions follows
  `exists_orbitType_eq` in `EnumerativeCombinatorics/FiniteFieldMatrix/OrbitType.lean` (C. Defant)
  of [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0.
-/

public section

open Matrix Module TauCeti.Polynomial
open _root_.Polynomial
open scoped DirectSum

namespace TauCeti

/-- **Endomorphisms with prescribed cyclic factors.** Let `V` be a free module of finite rank over a
nontrivial commutative ring `R`, and let `p i` be finitely many monic polynomials. The product of
the modules `R[X] ⧸ (p i)` is isomorphic to `V`, with `X` acting by some endomorphism, exactly when
the degrees of the `p i` add up to the rank of `V`. -/
theorem exists_end_linearEquiv_pi_quotient_iff {R V ι : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V] [Fintype ι] {p : ι → R[X]}
    (hp : ∀ i, (p i).Monic) :
    (∃ g : Module.End R V, Nonempty (AEval' g ≃ₗ[R[X]] ∀ i, R[X] ⧸ Ideal.span {p i})) ↔
      ∑ i, (p i).natDegree = finrank R V := by
  have (i : ι) : Module.Finite R (R[X] ⧸ Ideal.span {p i}) := (hp i).finite_quotient
  have (i : ι) : Module.Free R (R[X] ⧸ Ideal.span {p i}) := (hp i).free_quotient
  have hrank : finrank R (∀ i, R[X] ⧸ Ideal.span {p i}) = ∑ i, (p i).natDegree := by
    rw [finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ finrank_quotient_span_eq_natDegree' (hp i)
  rw [← hrank]
  constructor
  · rintro ⟨g, ⟨e⟩⟩
    exact ((AEval'.of g).trans (e.restrictScalars R)).finrank_eq.symm
  · intro h
    -- Transport the multiplication by `X` along an `R`-linear isomorphism.
    let e : V ≃ₗ[R] ∀ i, R[X] ⧸ Ideal.span {p i} := LinearEquiv.ofFinrankEq _ _ h.symm
    exact ⟨e.symm.conj (Algebra.lsmul R R _ (X : R[X])), ⟨LinearEquiv.ofAEval _ e fun v ↦ by
      simp [LinearEquiv.conj_apply]⟩⟩

variable {K : Type*} [Field K] {Φ : MonicIrreducible K → Σ m : ℕ, m.Partition}

/-- The direct sum of the modules `K[X] ⧸ (f ^ m)`, over the monic irreducible polynomials `f` and
the parts `m` of `Φ f`, is the product of these modules if there are finitely many of them. -/
private noncomputable def directSumPartitionEquivPi [Fintype (Σ f, (Φ f).2.parts)] :
    (⨁ (f : MonicIrreducible K) (m : (Φ f).2.parts), K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)}) ≃ₗ[K[X]]
      ∀ x : Σ f, (Φ f).2.parts, K[X] ⧸ Ideal.span {x.1.val ^ (x.2 : ℕ)} := by
  classical
  exact (DirectSum.sigmaLcurryEquiv K[X]
    (δ := fun (f : MonicIrreducible K) (m : (Φ f).2.parts) ↦
      K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)})).symm ≪≫ₗ DirectSum.linearEquivFunOnFintype K[X] _ _

/-- If the direct sum of the modules `K[X] ⧸ (f ^ m)`, over the parts `m` of `Φ f`, is finitely
generated, then there are finitely many parts. -/
private theorem finite_sigma_parts_of_finite
    (h : Module.Finite K[X] (⨁ (f : MonicIrreducible K) (m : (Φ f).2.parts),
      K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)})) : Finite (Σ f, (Φ f).2.parts) := by
  classical
  have h' := Module.Finite.equiv (DirectSum.sigmaLcurryEquiv K[X]
    (δ := fun (f : MonicIrreducible K) (m : (Φ f).2.parts) ↦
      K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)})).symm
  refine Set.finite_univ_iff.1 ((DirectSum.finite_setOf_nontrivial_of_finite _ h').subset
    fun x _ ↦ ?_)
  -- Every summand is nontrivial, since `f` is irreducible and parts are positive.
  rw [Set.mem_ofPred_eq, Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top,
    isUnit_pow_iff ((Φ x.1).2.parts_pos Multiset.coe_mem).ne']
  exact x.1.property.2.not_isUnit

/-- The degrees of the polynomials `f ^ m`, over the parts `m` of `Φ f`, add up to
`∑ f, |Φ f| * deg f`. -/
private theorem sum_natDegree_pow_parts [Fintype (Σ f, (Φ f).2.parts)] :
    ∑ x : Σ f, (Φ f).2.parts, (x.1.val ^ (x.2 : ℕ)).natDegree =
      ∑ᶠ f : MonicIrreducible K, (Φ f).1 * f.val.natDegree := by
  rw [← sum_sigma_parts_mul]
  exact Finset.sum_congr rfl fun x _ ↦ x.1.property.1.natDegree_pow _

/-- **Endomorphisms with prescribed elementary divisors.** Let `V` be a finite-dimensional vector
space over a field `K`, and let `Φ` assign a partition to each monic irreducible polynomial. The
direct sum of the modules `K[X] ⧸ (f ^ m)`, over all `f` and all parts `m` of `Φ f`, is isomorphic
to `V`, with `X` acting by some endomorphism, exactly when all but finitely many `Φ f` are empty and
`∑ f, |Φ f| * deg f` is the dimension of `V`. -/
theorem exists_end_linearEquiv_directSum_partition_iff {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] :
    (∃ g : Module.End K V, Nonempty (AEval' g ≃ₗ[K[X]]
      ⨁ (f : MonicIrreducible K) (m : (Φ f).2.parts), K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)})) ↔
      {f | (Φ f).1 ≠ 0}.Finite ∧
        ∑ᶠ f : MonicIrreducible K, (Φ f).1 * f.val.natDegree = finrank K V := by
  have key [Fintype (Σ f, (Φ f).2.parts)] := exists_end_linearEquiv_pi_quotient_iff (V := V)
    fun x : Σ f, (Φ f).2.parts ↦ x.1.property.1.pow (x.2 : ℕ)
  constructor
  · rintro ⟨g, ⟨e⟩⟩
    have := finite_sigma_parts_of_finite (Module.Finite.equiv e)
    have := Fintype.ofFinite (Σ f, (Φ f).2.parts)
    exact ⟨finite_sigma_parts_iff.1 inferInstance,
      sum_natDegree_pow_parts.symm.trans (key.1 ⟨g, ⟨e ≪≫ₗ directSumPartitionEquivPi⟩⟩)⟩
  · rintro ⟨hΦ, h⟩
    have := finite_sigma_parts_iff.2 hΦ
    have := Fintype.ofFinite (Σ f, (Φ f).2.parts)
    obtain ⟨g, ⟨e⟩⟩ := key.2 (sum_natDegree_pow_parts.trans h)
    exact ⟨g, ⟨e ≪≫ₗ directSumPartitionEquivPi.symm⟩⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Matrices with prescribed elementary divisors.** Let `Φ` assign a partition to each monic
irreducible polynomial over a field `K`. The direct sum of the modules `K[X] ⧸ (f ^ m)`, over all
`f` and all parts `m` of `Φ f`, is the `K[X]`-module of a square matrix with rows and columns
indexed by `n` exactly when all but finitely many `Φ f` are empty and `∑ f, |Φ f| * deg f` is the
size of `n`. -/
theorem exists_matrix_linearEquiv_directSum_partition_iff :
    (∃ A : Matrix n n K, Nonempty (AEval' (toLin' A) ≃ₗ[K[X]]
      ⨁ (f : MonicIrreducible K) (m : (Φ f).2.parts), K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)})) ↔
      {f | (Φ f).1 ≠ 0}.Finite ∧
        ∑ᶠ f : MonicIrreducible K, (Φ f).1 * f.val.natDegree = Fintype.card n := by
  rw [← finrank_fintype_fun_eq_card K, ← exists_end_linearEquiv_directSum_partition_iff]
  exact ⟨fun ⟨A, h⟩ ↦ ⟨toLin' A, h⟩,
    fun ⟨g, h⟩ ↦ ⟨toLin'.symm g, by rwa [LinearEquiv.apply_symm_apply]⟩⟩

/-- **The primary normal form.** Let `Φ` assign a partition to each monic irreducible polynomial
over a field `K`, with finitely many parts altogether, and let `σ` identify `n` with the indices of
the block diagonal matrix of the companion matrices of the polynomials `f ^ m`, where `m` runs over
the parts of `Φ f`. A square matrix `A` is conjugate to this block diagonal matrix exactly when its
`K[X]`-module is the direct sum of the modules `K[X] ⧸ (f ^ m)`. -/
theorem _root_.Matrix.isConj_reindex_blockDiagonal'_companion_partition_iff
    [Finite (Σ f, (Φ f).2.parts)] [DecidableEq (Σ f, (Φ f).2.parts)] (A : Matrix n n K)
    (σ : (Σ x : Σ f, (Φ f).2.parts, Fin (x.1.val ^ (x.2 : ℕ)).natDegree) ≃ n) :
    IsConj A (reindex σ σ (blockDiagonal' fun x : Σ f, (Φ f).2.parts ↦
        (x.1.val ^ (x.2 : ℕ)).companion)) ↔
      Nonempty (AEval' (toLin' A) ≃ₗ[K[X]]
        ⨁ (f : MonicIrreducible K) (m : (Φ f).2.parts), K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)}) := by
  have := Fintype.ofFinite (Σ f, (Φ f).2.parts)
  rw [A.isConj_reindex_blockDiagonal'_companion_iff fun x ↦ x.1.property.1.pow _]
  exact ⟨fun ⟨e⟩ ↦ ⟨e ≪≫ₗ directSumPartitionEquivPi.symm⟩,
    fun ⟨e⟩ ↦ ⟨e ≪≫ₗ directSumPartitionEquivPi⟩⟩

/-- **Every type is realized by companion blocks.** Let `Φ` assign a partition to each monic
irreducible polynomial over a field `K`, with finitely many parts altogether, and let
`∑ f, |Φ f| * deg f` be the size of `n`. Then the indices of the block diagonal matrix of the
companion matrices of the polynomials `f ^ m`, where `m` runs over the parts of `Φ f`, can be
identified with `n`, and the `K[X]`-module of the resulting matrix is the direct sum of the modules
`K[X] ⧸ (f ^ m)`. -/
theorem exists_linearEquiv_blockDiagonal'_companion_partition
    [Finite (Σ f, (Φ f).2.parts)] [DecidableEq (Σ f, (Φ f).2.parts)]
    (h : ∑ᶠ f : MonicIrreducible K, (Φ f).1 * f.val.natDegree = Fintype.card n) :
    ∃ σ : (Σ x : Σ f, (Φ f).2.parts, Fin (x.1.val ^ (x.2 : ℕ)).natDegree) ≃ n,
      Nonempty (AEval' (toLin' (reindex σ σ (blockDiagonal' fun x : Σ f, (Φ f).2.parts ↦
          (x.1.val ^ (x.2 : ℕ)).companion))) ≃ₗ[K[X]]
        ⨁ (f : MonicIrreducible K) (m : (Φ f).2.parts), K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)}) := by
  have := Fintype.ofFinite (Σ f, (Φ f).2.parts)
  have hcard : Fintype.card (Σ x : Σ f, (Φ f).2.parts, Fin (x.1.val ^ (x.2 : ℕ)).natDegree) =
      Fintype.card n := by
    simp_rw [Fintype.card_sigma, Fintype.card_fin]
    exact sum_natDegree_pow_parts.trans h
  exact ⟨Fintype.equivOfCardEq hcard,
    (isConj_reindex_blockDiagonal'_companion_partition_iff _ _).1 (IsConj.refl _)⟩

end TauCeti
