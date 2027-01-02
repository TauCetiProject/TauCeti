/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.OrbitType.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion.Module
import TauCeti.Algebra.DirectSum.FiniteSupport
import TauCeti.Combinatorics.Enumerative.Partition.SigmaParts
import TauCeti.LinearAlgebra.End.CyclicDecomposition
import TauCeti.LinearAlgebra.End.OrbitType.Charpoly
import TauCeti.LinearAlgebra.Matrix.AEval.Basic

/-!
# Endomorphisms and matrices with a prescribed orbit type

The orbit type of an endomorphism `g` of a finite-dimensional vector space `V` over a field `K`
assigns a partition to each monic irreducible polynomial over `K`. This file determines which
families of partitions `Φ` occur, and realizes each of them by a matrix.

* The orbit type of `g` is `Φ` exactly when the `K[X]`-module `Module.AEval' g`, on which `X` acts
  by `g`, is the direct sum of the modules `K[X] ⧸ (f ^ m)` over all `f` and all parts `m` of `Φ f`
  (`Module.End.orbitType_eq_iff_nonempty_linearEquiv`).
* Two endomorphisms have the same orbit type exactly when a linear isomorphism intertwines them
  (`Module.End.orbitType_eq_orbitType_iff`). So square matrices of the same size are conjugate
  exactly when they have the same orbit type (`Matrix.isConj_iff_orbitType_eq`).
* A square matrix is invertible exactly when its orbit type at `X` is empty
  (`Matrix.isUnit_iff_orbitType_toLin'_X`).
* The family `Φ` is the orbit type of an endomorphism of `V` exactly when only finitely many `Φ f`
  are nonempty and `∑ f, deg f * |Φ f| = dim V` (`Module.End.exists_orbitType_eq_iff`). The matrix
  form is `Matrix.exists_orbitType_toLin'_eq_iff`.
* The block diagonal matrix of the companion matrices of the polynomials `f ^ m`, over all `f` and
  all parts `m` of `Φ f`, has the orbit type `Φ`
  (`Matrix.exists_orbitType_blockDiagonal'_companion`), and the matrices conjugate to it are exactly
  those with the orbit type `Φ`
  (`Matrix.isConj_reindex_blockDiagonal'_companion_iff_orbitType`).

The endomorphism is constructed from its cyclic factors `K[X] ⧸ (f ^ m)` by
`TauCeti.exists_end_linearEquiv_pi_quotient_iff`, which holds over any nontrivial commutative ring.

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
  refine Set.finite_univ_iff.1 ((TauCeti.DirectSum.finite_setOf_nontrivial_of_finite _ h').subset
    fun x _ ↦ ?_)
  -- Every summand is nontrivial, since `f` is irreducible and parts are positive.
  rw [Set.mem_ofPred_eq, Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top,
    isUnit_pow_iff ((Φ x.1).2.parts_pos Multiset.coe_mem).ne']
  exact x.1.property.2.not_isUnit

/-- The degrees of the polynomials `f ^ m`, over the parts `m` of `Φ f`, add up to
`∑ f, deg f * |Φ f|`. -/
private theorem sum_natDegree_pow_parts [Fintype (Σ f, (Φ f).2.parts)] :
    ∑ x : Σ f, (Φ f).2.parts, (x.1.val ^ (x.2 : ℕ)).natDegree =
      ∑ᶠ f : MonicIrreducible K, f.val.natDegree * (Φ f).1 := by
  rw [← TauCeti.sum_sigma_mul_parts]
  exact Finset.sum_congr rfl fun x _ ↦ (x.1.property.1.natDegree_pow _).trans (mul_comm _ _)

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **The orbit type is the family of elementary divisors.** The orbit type of `g` is `Φ` exactly
when the `K[X]`-module on which `X` acts by `g` is the direct sum of the modules `K[X] ⧸ (f ^ m)`,
over the monic irreducible polynomials `f` and the parts `m` of `Φ f`. -/
theorem orbitType_eq_iff_nonempty_linearEquiv {g : End K V} :
    orbitType g = Φ ↔ Nonempty (AEval' g ≃ₗ[K[X]]
      ⨁ (f : MonicIrreducible K) (m : (Φ f).2.parts), K[X] ⧸ Ideal.span {f.val ^ (m : ℕ)}) := by
  classical
  constructor
  · rintro rfl
    exact g.nonempty_linearEquiv_directSum_orbitType
  · rintro ⟨e⟩
    have := finite_sigma_parts_of_finite (Module.Finite.equiv e)
    have := Fintype.ofFinite (Σ f, (Φ f).2.parts)
    funext f
    refine TauCeti.sigmaPartition_ext ?_
    rw [orbitType_parts_of_linearEquiv (p := fun x : Σ f, (Φ f).2.parts ↦ x.1)
      (fun x ↦ (Φ x.1).2.parts_pos Multiset.coe_mem) (e ≪≫ₗ directSumPartitionEquivPi)]
    -- The indices over `f` are the parts of `Φ f`.
    have h : ({x | x.1 = f} : Finset (Σ f, (Φ f).2.parts)) =
        Finset.univ.map (Function.Embedding.sigmaMk f) := by
      ext ⟨f', m⟩
      simp only [Finset.mem_filter_univ, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.sigmaMk_apply]
      exact ⟨fun h ↦ by subst h; exact ⟨m, rfl⟩, fun ⟨_, h⟩ ↦ (congrArg Sigma.fst h).symm⟩
    rw [h, Finset.map_val, Multiset.map_map]
    exact Multiset.map_univ_coe _

/-- **Endomorphisms with the same orbit type are similar.** Two endomorphisms of finite-dimensional
vector spaces have the same orbit type exactly when a linear isomorphism of the spaces intertwines
them. -/
theorem orbitType_eq_orbitType_iff {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {g : End K V} {h : End K W} :
    orbitType g = orbitType h ↔ ∃ e : V ≃ₗ[K] W, ∀ v, e (g v) = h (e v) := by
  refine ⟨fun hgh ↦ ?_, fun ⟨e, he⟩ ↦ orbitType_eq_of_apply_eq e he⟩
  obtain ⟨φ⟩ := orbitType_eq_iff_nonempty_linearEquiv.1 hgh
  obtain ⟨ψ⟩ := h.nonempty_linearEquiv_directSum_orbitType
  exact AEval'.nonempty_linearEquiv_iff.1 ⟨φ ≪≫ₗ ψ.symm⟩

/-- **Endomorphisms with a prescribed orbit type.** A family `Φ` of partitions, indexed by the monic
irreducible polynomials over `K`, is the orbit type of an endomorphism of `V` exactly when all but
finitely many `Φ f` are empty and `∑ f, deg f * |Φ f|` is the dimension of `V`. -/
theorem exists_orbitType_eq_iff :
    (∃ g : End K V, orbitType g = Φ) ↔ {f | (Φ f).1 ≠ 0}.Finite ∧
      ∑ᶠ f : MonicIrreducible K, f.val.natDegree * (Φ f).1 = finrank K V := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.finite_setOf_orbitType_fst_ne_zero, g.finsum_natDegree_mul_orbitType_fst⟩
  · rintro ⟨hΦ, h⟩
    have := TauCeti.finite_sigma_parts_iff.2 hΦ
    have := Fintype.ofFinite (Σ f, (Φ f).2.parts)
    obtain ⟨g, ⟨e⟩⟩ := (TauCeti.exists_end_linearEquiv_pi_quotient_iff
      fun x : Σ f, (Φ f).2.parts ↦ x.1.property.1.pow (x.2 : ℕ)).2 (sum_natDegree_pow_parts.trans h)
    exact ⟨g, orbitType_eq_iff_nonempty_linearEquiv.2 ⟨e ≪≫ₗ directSumPartitionEquivPi.symm⟩⟩

end Module.End

namespace Matrix

open Module.End

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two square matrices over a field are conjugate exactly when they have the same orbit type. -/
theorem isConj_iff_orbitType_eq {A B : Matrix n n K} :
    IsConj A B ↔ orbitType (toLin' A) = orbitType (toLin' B) := by
  rw [TauCeti.isConj_matrix_iff_nonempty_linearEquiv, AEval'.nonempty_linearEquiv_iff,
    orbitType_eq_orbitType_iff]

/-- A square matrix over a field is invertible exactly when its orbit type at `X` is empty. -/
theorem isUnit_iff_orbitType_toLin'_X {A : Matrix n n K} :
    IsUnit A ↔ (orbitType (toLin' A) (monicIrreducibleX K)).1 = 0 := by
  rw [← isUnit_iff_orbitType_X, toLin'_apply', isUnit_mulVecLin_iff]

/-- **Matrices with a prescribed orbit type.** A family `Φ` of partitions, indexed by the monic
irreducible polynomials over a field `K`, is the orbit type of a square matrix with rows and columns
indexed by `n` exactly when all but finitely many `Φ f` are empty and `∑ f, deg f * |Φ f|` is the
size of `n`. -/
theorem exists_orbitType_toLin'_eq_iff :
    (∃ A : Matrix n n K, orbitType (toLin' A) = Φ) ↔ {f | (Φ f).1 ≠ 0}.Finite ∧
      ∑ᶠ f : MonicIrreducible K, f.val.natDegree * (Φ f).1 = Fintype.card n := by
  rw [← finrank_fintype_fun_eq_card K, ← exists_orbitType_eq_iff]
  exact ((toLin' : Matrix n n K ≃ₗ[K] _).surjective.exists (p := fun g ↦ orbitType g = Φ)).symm

/-- **The primary normal form.** Let `Φ` assign a partition to each monic irreducible polynomial
over a field `K`, with finitely many parts altogether, and let `σ` identify `n` with the indices of
the block diagonal matrix of the companion matrices of the polynomials `f ^ m`, where `m` runs over
the parts of `Φ f`. A square matrix `A` is conjugate to this block diagonal matrix exactly when its
orbit type is `Φ`. -/
theorem isConj_reindex_blockDiagonal'_companion_iff_orbitType
    [Finite (Σ f, (Φ f).2.parts)] [DecidableEq (Σ f, (Φ f).2.parts)] (A : Matrix n n K)
    (σ : (Σ x : Σ f, (Φ f).2.parts, Fin (x.1.val ^ (x.2 : ℕ)).natDegree) ≃ n) :
    IsConj A (reindex σ σ (blockDiagonal' fun x : Σ f, (Φ f).2.parts ↦
        (x.1.val ^ (x.2 : ℕ)).companion)) ↔ orbitType (toLin' A) = Φ := by
  have := Fintype.ofFinite (Σ f, (Φ f).2.parts)
  rw [A.isConj_reindex_blockDiagonal'_companion_iff fun x ↦ x.1.property.1.pow _,
    orbitType_eq_iff_nonempty_linearEquiv]
  exact ⟨fun ⟨e⟩ ↦ ⟨e ≪≫ₗ directSumPartitionEquivPi.symm⟩,
    fun ⟨e⟩ ↦ ⟨e ≪≫ₗ directSumPartitionEquivPi⟩⟩

/-- **Every orbit type is realized by companion blocks.** Let `Φ` assign a partition to each monic
irreducible polynomial over a field `K`, with finitely many parts altogether, and let
`∑ f, deg f * |Φ f|` be the size of `n`. Then the indices of the block diagonal matrix of the
companion matrices of the polynomials `f ^ m`, where `m` runs over the parts of `Φ f`, can be
identified with `n`, and the resulting matrix has the orbit type `Φ`. -/
theorem exists_orbitType_blockDiagonal'_companion
    [Finite (Σ f, (Φ f).2.parts)] [DecidableEq (Σ f, (Φ f).2.parts)]
    (h : ∑ᶠ f : MonicIrreducible K, f.val.natDegree * (Φ f).1 = Fintype.card n) :
    ∃ σ : (Σ x : Σ f, (Φ f).2.parts, Fin (x.1.val ^ (x.2 : ℕ)).natDegree) ≃ n,
      orbitType (toLin' (reindex σ σ (blockDiagonal' fun x : Σ f, (Φ f).2.parts ↦
        (x.1.val ^ (x.2 : ℕ)).companion))) = Φ := by
  have := Fintype.ofFinite (Σ f, (Φ f).2.parts)
  have hcard : Fintype.card (Σ x : Σ f, (Φ f).2.parts, Fin (x.1.val ^ (x.2 : ℕ)).natDegree) =
      Fintype.card n := by
    simp_rw [Fintype.card_sigma, Fintype.card_fin]
    exact sum_natDegree_pow_parts.trans h
  exact ⟨Fintype.equivOfCardEq hcard,
    (isConj_reindex_blockDiagonal'_companion_iff_orbitType _ _).1 (IsConj.refl _)⟩

end Matrix
