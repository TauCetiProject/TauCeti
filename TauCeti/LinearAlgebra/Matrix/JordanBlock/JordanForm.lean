/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Matrix.JordanBlock.Polynomial
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.LinearAlgebra.End.JordanChain.Basic

/-!
# The Jordan canonical form

Over an algebraically closed field every square matrix `A` is similar to a block diagonal matrix
of Jordan blocks `J_{m_k}(μ_k)` of positive orders, and the index of each `ν` for `A` (its
multiplicity as a root of the minimal polynomial) is the largest order of a block for `ν`, or `0`
when there is none. This is the matrix form through which primary matrix functions are computed
block by block.

## Main results

* `Module.Basis.toMatrix_eq_blockDiagonal'_jordanBlock`: the matrix of an endomorphism in a basis
  made of Jordan chains is block diagonal with Jordan blocks.
* `TauCeti.jordanIndex_blockDiagonal'_jordanBlock`: the index of `ν` for a block diagonal matrix
  of Jordan blocks is the largest order of a block for `ν`.
* `Module.End.exists_basis_toMatrix_eq_blockDiagonal'_jordanBlock`: an endomorphism of a
  finite-dimensional vector space over an algebraically closed field has a basis in which its
  matrix is block diagonal with Jordan blocks of positive order.
* `Matrix.exists_jordanForm`: the Jordan canonical form of a square matrix, with the index of
  each eigenvalue given by the largest order of its blocks.
* `Matrix.exists_isConj_forall_mem_insert_spectrum`: each matrix is conjugate to a matrix whose
  entries are `0`, `1` or eigenvalues.

## Implementation notes

The space is decomposed into the generalized eigenspaces (`Module.End.isInternal_maxGenEigenspace`),
and each of them gets a Jordan-chain basis of the nilpotent part
(`Module.End.exists_jordanChainBasis`), with each chain read from its end so that the ones lie on
the superdiagonal. The index is read off the minimal polynomial of the block diagonal matrix, which
`Matrix.exists_jordanForm` shares with `A`.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Def. 1.2, p. 3.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985,
  Thm. 3.1.11, p. 126.
-/

public section

open Matrix Polynomial Module

namespace Module.Basis

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Fintype ι]
  [DecidableEq ι] {m : ι → ℕ}

/-- If an endomorphism `f` sends each vector `b ⟨k, j⟩` of a basis to `μ k • b ⟨k, j⟩` plus the
previous vector `b ⟨k, j - 1⟩` of the same chain (nothing for `j = 0`), then its matrix in `b` is
block diagonal with the Jordan blocks `J_{m k}(μ k)`. -/
theorem toMatrix_eq_blockDiagonal'_jordanBlock (b : Basis (Σ k, Fin (m k)) R M) (μ : ι → R)
    {f : Module.End R M}
    (hf : ∀ k (j : Fin (m k)), f (b ⟨k, j⟩) =
      μ k • b ⟨k, j⟩ + if h : 0 < (j : ℕ) then b ⟨k, ⟨j - 1, by omega⟩⟩ else 0) :
    LinearMap.toMatrix b b f = blockDiagonal' fun k => TauCeti.jordanBlock (m k) (μ k) := by
  ext ⟨k, i⟩ ⟨k', j⟩
  rw [LinearMap.toMatrix_apply, hf, map_add, map_smul, b.repr_self]
  by_cases hk : k = k'
  · subst hk
    rw [blockDiagonal'_apply_eq]
    split_ifs with hj <;>
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one, repr_self, map_zero, add_zero,
        FunLike.coe_add, Pi.add_apply, Finsupp.single_apply, Sigma.mk.injEq, heq_eq_eq,
        Fin.ext_iff, true_and, TauCeti.jordanBlock_apply, eq_comm (a := i)] <;>
      split_ifs <;> simp_all <;> omega
  · rw [blockDiagonal'_apply_ne _ _ _ hk]
    split_ifs <;> simp [hk]

end Module.Basis

namespace TauCeti

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- A polynomial vanishes at a block diagonal matrix of Jordan blocks `J_{m k}(μ k)` exactly when
it is divisible by `(X - μ k) ^ m k` for every block. -/
theorem aeval_blockDiagonal'_jordanBlock_eq_zero_iff (m : ι → ℕ) (μ : ι → K) (q : K[X]) :
    aeval (blockDiagonal' fun k => jordanBlock (m k) (μ k)) q = 0 ↔
      ∀ k, (X - C (μ k)) ^ m k ∣ q := by
  rw [← blockDiagonal'AlgHom_apply (R := K), aeval_algHom_apply, blockDiagonal'AlgHom_apply,
    ← blockDiagonal'_zero, blockDiagonal'_injective.eq_iff, funext_iff]
  simp [aeval_pi_apply, ← minpoly_jordanBlock, minpoly.dvd_iff]

/-- The index of `ν` for a block diagonal matrix of Jordan blocks `J_{m k}(μ k)` is the largest
order `m k` of a block with `μ k = ν`, and `0` when there is none. -/
@[simp]
theorem jordanIndex_blockDiagonal'_jordanBlock [DecidableEq K] (m : ι → ℕ) (μ : ι → K) (ν : K) :
    jordanIndex (blockDiagonal' fun k => jordanBlock (m k) (μ k)) ν =
      (Finset.univ.filter fun k => μ k = ν).sup m := by
  set J := blockDiagonal' fun k => jordanBlock (m k) (μ k)
  have hJ := aeval_blockDiagonal'_jordanBlock_eq_zero_iff m μ
  have hp : minpoly K J ≠ 0 := minpoly.ne_zero (Matrix.isIntegral J)
  have hdvd := (hJ _).1 (minpoly.aeval K J)
  rw [jordanIndex_def]
  refine le_antisymm ?_ (Finset.sup_le fun k hk => ?_)
  · -- Write the minimal polynomial as `(X - ν) ^ r * g` with `g ν ≠ 0`. Lowering `r` to the
    -- largest order `M` of a block for `ν` still gives a polynomial vanishing at `J`.
    obtain ⟨g, hpg, hg⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hp ν
    set M := (Finset.univ.filter fun k => μ k = ν).sup m
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact hp (by rw [hpg, mul_zero])
    have hq : (X - C ν) ^ M * g ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero ν)) hg0
    have hmin : minpoly K J ∣ (X - C ν) ^ M * g := by
      refine minpoly.dvd K J ((hJ _).2 fun k => ?_)
      by_cases hk : μ k = ν
      · subst hk
        exact (pow_dvd_pow _ (Finset.le_sup (by simp))).mul_right _
      · have hcop :
            IsCoprime ((X - C (μ k)) ^ m k) ((X - C ν) ^ (minpoly K J).rootMultiplicity ν) :=
          ((pairwise_coprime_X_sub_C (s := id) Function.injective_id) hk).pow
        exact ((hcop.dvd_of_dvd_mul_left (hpg ▸ hdvd k))).mul_left _
    calc (minpoly K J).rootMultiplicity ν ≤ ((X - C ν) ^ M * g).rootMultiplicity ν :=
          rootMultiplicity_le_rootMultiplicity_of_dvd hq hmin ν
      _ = M := by
        rw [rootMultiplicity_mul hq, rootMultiplicity_X_sub_C_pow,
          rootMultiplicity_eq_zero fun h => hg (dvd_iff_isRoot.2 h), add_zero]
  · rw [Finset.mem_filter] at hk
    rw [le_rootMultiplicity_iff hp, ← hk.2]
    exact hdvd k

end TauCeti

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- On the generalized `μ`-eigenspace, a Jordan-chain basis of the nilpotent part of `f`, with
each chain read from its end, is a basis in which `f` sends each vector to `μ` times itself plus
the previous vector of its chain. -/
private theorem exists_basis_maxGenEigenspace (f : End K V) (μ : K) :
    ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℕ)
      (b : Basis (Σ i, Fin (m i)) K (f.maxGenEigenspace μ)), (∀ i, 0 < m i) ∧
        ∀ i (j : Fin (m i)), f (b ⟨i, j⟩) =
          μ • (b ⟨i, j⟩ : V) + if h : 0 < (j : ℕ) then (b ⟨i, ⟨j - 1, by omega⟩⟩ : V) else 0 := by
  obtain ⟨ι, _, ⟨c⟩⟩ :=
    exists_jordanChainBasis (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ)
  refine ⟨ι, inferInstance, c.len, c.basis.reindex (Equiv.sigmaCongrRight fun _ => Fin.revPerm),
    c.len_pos, fun i j => ?_⟩
  have key {h : ∀ x ∈ f.maxGenEigenspace μ,
      (f - algebraMap K (End K V) μ) x ∈ f.maxGenEigenspace μ} (x : f.maxGenEigenspace μ) :
      f x = μ • (x : V) + ((f - algebraMap K (End K V) μ).restrict h x : V) := by
    simp [LinearMap.restrict_apply]
  simp only [Basis.reindex_apply, Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply,
    Fin.revPerm_symm, Fin.revPerm_apply]
  rw [key (h := mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ),
    c.apply_basis]
  congr 1
  split_ifs with h₁ h₂ h₂
  · congr 3
    ext
    simp only [Fin.val_rev]
    omega
  · simp only [Fin.val_rev] at h₁
    omega
  · simp only [Fin.val_rev] at h₁
    omega
  · rfl

/-- **Jordan canonical form of an endomorphism.** An endomorphism of a finite-dimensional vector
space over an algebraically closed field has a basis in which its matrix is block diagonal with
Jordan blocks `J_{m k}(μ k)` of positive orders. -/
theorem exists_basis_toMatrix_eq_blockDiagonal'_jordanBlock [IsAlgClosed K] (f : End K V) :
    ∃ (p : ℕ) (m : Fin p → ℕ) (μ : Fin p → K) (b : Basis (Σ k, Fin (m k)) K V),
      (∀ k, 0 < m k) ∧
        LinearMap.toMatrix b b f = blockDiagonal' fun k => TauCeti.jordanBlock (m k) (μ k) := by
  classical
  choose ι _ m b hm hb using exists_basis_maxGenEigenspace f
  -- Collect the bases of the generalized eigenspaces, and index the chains by `κ = Σ μ, ι μ`.
  let κ := Σ μ, ι μ
  let len : κ → ℕ := fun k => m k.1 k.2
  let B : Basis (Σ k : κ, Fin (len k)) K V :=
    ((isInternal_maxGenEigenspace f).collectedBasis b).reindex
      (Equiv.sigmaAssoc fun μ i => Fin (m μ i)).symm
  have : Finite κ := by
    have := Module.Finite.finite_basis B
    exact _root_.Finite.of_injective (β := Σ k : κ, Fin (len k)) (fun k => ⟨k, ⟨0, hm k.1 k.2⟩⟩)
      fun k k' h => congrArg Sigma.fst h
  let _ : Fintype κ := Fintype.ofFinite κ
  let σ := (Fintype.equivFin κ).symm
  -- `Equiv.sigmaAssoc` has no simp lemmas: its inverse regroups `⟨k, j⟩` as `⟨k.1, ⟨k.2, j⟩⟩`.
  have hB (k : κ) (j : Fin (len k)) : B ⟨k, j⟩ = (b k.1 ⟨k.2, j⟩ : V) := by
    simp [B, Equiv.sigmaAssoc]
  refine ⟨_, fun k => len (σ k), fun k => (σ k).1, B.reindex (Equiv.sigmaCongrLeft σ).symm,
    fun k => hm _ _, Basis.toMatrix_eq_blockDiagonal'_jordanBlock _ _ fun k j => ?_⟩
  simp only [Basis.reindex_apply, Equiv.symm_symm, Equiv.sigmaCongrLeft_apply, hB]
  exact hb (σ k).1 (σ k).2 j

end Module.End

namespace Matrix

variable {K n : Type*} [Field K] [IsAlgClosed K] [DecidableEq K] [Fintype n] [DecidableEq n]

/-- **The Jordan canonical form.** Over an algebraically closed field every square matrix `A` is
`Z J Z⁻¹` for an invertible `Z` and a block diagonal matrix `J` of Jordan blocks `J_{m k}(μ k)` of
positive orders. The index of each `ν` for `A` is the largest order of a block for `ν`, and `0`
when no block has `ν`. See Higham, *Functions of Matrices*, Def. 1.2, and Horn and Johnson,
*Matrix Analysis*, Thm. 3.1.11. -/
theorem exists_jordanForm (A : Matrix n n K) :
    ∃ (p : ℕ) (m : Fin p → ℕ) (μ : Fin p → K) (e : (Σ k, Fin (m k)) ≃ n) (Z : Matrix n n K),
      IsUnit Z ∧ (∀ k, 0 < m k) ∧
      A = Z * reindex e e (blockDiagonal' fun k => TauCeti.jordanBlock (m k) (μ k)) * Z⁻¹ ∧
      ∀ ν, TauCeti.jordanIndex A ν = (Finset.univ.filter fun k => μ k = ν).sup m := by
  obtain ⟨p, m, μ, b, hm, hb⟩ :=
    Module.End.exists_basis_toMatrix_eq_blockDiagonal'_jordanBlock A.mulVecLin
  let e := b.indexEquiv (Pi.basisFun K n)
  let b' := b.reindex e
  let Z := (Pi.basisFun K n).toMatrix b'
  have hZ : Z * b'.toMatrix (Pi.basisFun K n) = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
  refine ⟨p, m, μ, e, Z, (isUnit_iff_isUnit_det Z).2 (isUnit_det_of_right_inverse hZ), hm, ?_,
    fun ν => ?_⟩
  · have hb' : LinearMap.toMatrix b' b' A.mulVecLin =
        reindex e e (blockDiagonal' fun k => TauCeti.jordanBlock (m k) (μ k)) := by
      rw [← hb]
      ext i j
      simp [b', LinearMap.toMatrix_apply]
    rw [inv_eq_right_inv hZ, ← hb', basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix,
      LinearMap.toMatrix_eq_toMatrix', toMatrix'_mulVecLin]
  · rw [TauCeti.jordanIndex_def, ← minpoly_mulVecLin, ← LinearMap.minpoly_toMatrix b, hb,
      ← TauCeti.jordanIndex_def, TauCeti.jordanIndex_blockDiagonal'_jordanBlock]

omit [DecidableEq K] in
/-- Over an algebraically closed field each matrix `A` is conjugate to a matrix whose entries are
`0`, `1` or eigenvalues of `A`. -/
theorem exists_isConj_forall_mem_insert_spectrum (A : Matrix n n K) :
    ∃ B : Matrix n n K, IsConj B A ∧ ∀ i j, B i j ∈ insert 0 (insert 1 (spectrum K A)) := by
  classical
  obtain ⟨p, m, μ, e, Z, hZ, hm, hA, hi⟩ := exists_jordanForm A
  have hμ (k : Fin p) : μ k ∈ spectrum K A := by
    rw [← TauCeti.jordanIndex_pos_iff, hi]
    exact (hm k).trans_le (Finset.le_sup (f := m) (by simp))
  refine ⟨Matrix.reindex e e (blockDiagonal' fun k ↦ TauCeti.jordanBlock (m k) (μ k)),
    ⟨hZ.unit, ?_⟩, fun i j ↦ ?_⟩
  · rw [IsUnit.unit_spec, SemiconjBy, hA,
      nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det Z).mp hZ)]
  · rw [Matrix.reindex_apply, submatrix_apply, blockDiagonal'_apply]
    split_ifs with h
    · rw [TauCeti.jordanBlock_apply]
      split_ifs
      · exact .inr (.inr (hμ _))
      · exact .inr (.inl rfl)
      · exact .inl rfl
    · exact .inl rfl

end Matrix
