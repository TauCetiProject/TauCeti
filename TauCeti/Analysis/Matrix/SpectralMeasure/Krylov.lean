/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Support
public import TauCeti.LinearAlgebra.Matrix.Krylov
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Krylov spaces and the support of the scalar spectral measure

Let `A` be a Hermitian matrix, `b` a vector and `μ = hA.vectorSpectralMeasure b` the scalar
spectral measure of `A` at `b`. In the orthonormal eigenbasis of `A`, a polynomial `p` acts on
the coordinates of `b` by multiplication with its values at the eigenvalues
(`Matrix.IsHermitian.eigenvectorBasis_repr_aeval_mulVec`), so `p(A) b = 0` exactly when `p`
vanishes on the support of `μ` (`Matrix.IsHermitian.aeval_mulVec_eq_zero_iff`).

The Krylov space `K_k(A, b)` is the image of the polynomials of degree less than `k` under
`p ↦ p(A) b`, and the evaluation of these polynomials at the points of the support of `μ` has
the same kernel. The latter is a rectangular Vandermonde matrix of rank `min k |supp μ|`, so
`dim K_k(A, b) = min k |supp μ|` (`Matrix.IsHermitian.finrank_krylov`). In particular the grade
of `b`, the dimension of the largest Krylov space, is the number of atoms of `μ`
(`Matrix.IsHermitian.finrank_krylov_card`), and `b, A b, …, A ^ (k - 1) b` are linearly
independent exactly when `k` is at most this number
(`Matrix.IsHermitian.linearIndependent_pow_mulVec_iff`). This is how the number of steps of
the Lanczos process and of conjugate gradients is read off the spectral measure.

## Main results

* `Matrix.IsHermitian.integral_vectorSpectralMeasure_aeval_mulVec`: the scalar spectral measure of
  `A` at `p(A) b` integrates `f` to `∫ |p|² f dμ`.
* `Matrix.IsHermitian.aeval_mulVec_eq_zero_iff`: `p(A) b = 0` if and only if `p` vanishes on
  the support of `μ`.
* `Matrix.IsHermitian.ncard_support_vectorSpectralMeasure_le_natDegree`: a nonzero `p` with
  `p(A) b = 0` has degree at least `|supp μ|`.
* `Matrix.IsHermitian.ncard_support_vectorSpectralMeasure_le_of_sub_mem_krylov`: if
  `x₀ + K_k(A, b - A x₀)` contains a solution of `A x = b`, then `k` is at least the number of
  atoms of the scalar spectral measure of `A` at `b - A x₀`.
* `Matrix.IsHermitian.finrank_krylov`: `dim K_k(A, b) = min k |supp μ|`.
* `Matrix.IsHermitian.finrank_krylov_card`: the grade of `b` is `|supp μ|`.
* `Matrix.IsHermitian.isGreatest_finrank_krylov`: the largest grade over all starting vectors
  is the number of distinct eigenvalues.
* `Matrix.IsHermitian.linearIndependent_pow_mulVec_iff`: the first `k` Krylov vectors are
  linearly independent if and only if `k ≤ |supp μ|`.

## References

* J. Liesen, Z. Strakoš, *Krylov Subspace Methods: Principles and Analysis*, Oxford University
  Press, 2013, §2.2 and §3.1.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §6.2.
-/

public section

open MeasureTheory Module Polynomial

namespace Matrix.IsHermitian

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜}

/-- In the orthonormal eigenbasis of a Hermitian matrix `A`, the coordinates of `p(A) b` are
the coordinates of `b` multiplied by the values of `p` at the corresponding eigenvalues. -/
theorem eigenvectorBasis_repr_aeval_mulVec {R : Type*} [CommSemiring R] [Algebra R 𝕜]
    (hA : A.IsHermitian) (b : ι → 𝕜) (p : R[X]) (i : ι) :
    hA.eigenvectorBasis.repr (WithLp.toLp 2 (aeval A p *ᵥ b)) i =
      aeval (hA.eigenvalues i : 𝕜) p * hA.eigenvectorBasis.repr (WithLp.toLp 2 b) i := by
  rw [← aeval_map_algebraMap 𝕜 A p, ← aeval_map_algebraMap 𝕜 (hA.eigenvalues i : 𝕜) p,
    coe_aeval_eq_eval]
  set q := p.map (algebraMap R 𝕜)
  have hq : (aeval A q).toEuclideanLin = aeval A.toEuclideanLin q :=
    -- `toLinAlgEquiv` at the standard basis of `EuclideanSpace 𝕜 ι` is `toEuclideanLin`, so
    -- `aeval` commutes with `toEuclideanLin` as with any algebra homomorphism.
    (aeval_algHom_apply (toLinAlgEquiv (EuclideanSpace.basisFun ι 𝕜).toBasis) A q).symm
  have hb : WithLp.toLp 2 (aeval A q *ᵥ b) = (aeval A q).toEuclideanLin (WithLp.toLp 2 b) := by
    rw [toLpLin_apply]
  rw [hb, hq]
  exact hA.eigenvectorBasis.repr_apply_of_eigenbasis _
    (fun j ↦ Module.End.aeval_apply_of_mem_apply_eq_smul (hA.toEuclideanLin_eigenvectorBasis j))
    _ i

/-- Integrals against the scalar spectral measure of `A` at `p(A) b` are integrals against the one
at `b`, with the weight `|p|²`. -/
theorem integral_vectorSpectralMeasure_aeval_mulVec {R : Type*} [CommSemiring R] [Algebra R 𝕜]
    (hA : A.IsHermitian) (b : ι → 𝕜) (p : R[X]) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E) :
    ∫ t, f t ∂hA.vectorSpectralMeasure (aeval A p *ᵥ b) =
      ∫ t, ‖aeval (t : 𝕜) p‖ ^ 2 • f t ∂hA.vectorSpectralMeasure b := by
  simp only [hA.integral_vectorSpectralMeasure, hA.eigenvectorBasis_repr_aeval_mulVec, norm_mul,
    mul_pow, smul_smul, mul_comm]

/-- For a Hermitian matrix `A`, a polynomial `p` annihilates `b`, that is `p(A) b = 0`, if and
only if `p` vanishes on the support of the scalar spectral measure of `A` at `b`, the set of
eigenvalues of `A` whose eigenspaces are not orthogonal to `b`. -/
theorem aeval_mulVec_eq_zero_iff {R : Type*} [CommSemiring R] [Algebra R 𝕜]
    (hA : A.IsHermitian) (b : ι → 𝕜) {p : R[X]} :
    aeval A p *ᵥ b = 0 ↔ ∀ t ∈ (hA.vectorSpectralMeasure b).support, aeval (t : 𝕜) p = 0 := by
  simp_rw [hA.mem_support_vectorSpectralMeasure_iff_exists_eigenvectorBasis_repr_ne_zero]
  rw [← (WithLp.toLp_injective 2).eq_iff, WithLp.toLp_zero,
    ← hA.eigenvectorBasis.repr.injective.eq_iff, map_zero]
  simp only [PiLp.ext_iff, hA.eigenvectorBasis_repr_aeval_mulVec, PiLp.zero_apply, mul_eq_zero]
  constructor
  · rintro h t ⟨i, rfl, hi⟩
    exact (h i).resolve_right hi
  · intro h i
    by_cases hi : hA.eigenvectorBasis.repr (WithLp.toLp 2 b) i = 0
    · exact .inr hi
    · exact .inl (h _ ⟨i, rfl, hi⟩)

/-- For a Hermitian matrix `A`, a nonzero polynomial `p` with `p(A) b = 0` has degree at least
the number of atoms of the scalar spectral measure of `A` at `b`. -/
theorem ncard_support_vectorSpectralMeasure_le_natDegree {R : Type*} [CommRing R] [IsDomain R]
    [Algebra R 𝕜] [Module.IsTorsionFree R 𝕜] (hA : A.IsHermitian) (b : ι → 𝕜) {p : R[X]}
    (hp : p ≠ 0) (hpb : aeval A p *ᵥ b = 0) :
    (hA.vectorSpectralMeasure b).support.ncard ≤ p.natDegree :=
  -- every atom is a root of `p`, seen in `𝕜`
  (Set.ncard_le_ncard_of_injOn (fun t : ℝ ↦ (t : 𝕜))
    (fun t ht ↦ mem_rootSet.2 ⟨hp, (hA.aeval_mulVec_eq_zero_iff b).1 hpb t ht⟩)
    RCLike.ofReal_injective.injOn (rootSet_finite p 𝕜)).trans (ncard_rootSet_le p 𝕜)

/-- For a Hermitian matrix `A`, if the affine Krylov space `x₀ + K_k(A, b - A x₀)` contains a
solution of `A x = b`, then `k` is at least the number of atoms of the scalar spectral measure of
`A` at the initial residual `b - A x₀`. The matrix may be singular or indefinite. -/
theorem ncard_support_vectorSpectralMeasure_le_of_sub_mem_krylov (hA : A.IsHermitian)
    {b x₀ x : ι → 𝕜} {k : ℕ} (hx : x - x₀ ∈ krylov A (b - A *ᵥ x₀) k) (h : A *ᵥ x = b) :
    (hA.vectorSpectralMeasure (b - A *ᵥ x₀)).support.ncard ≤ k := by
  obtain ⟨p, hpk, hp0, hpx⟩ := exists_sub_mulVec_eq_aeval_mulVec hx
  -- the residual of the solution vanishes, so `p(A) (b - A x₀) = 0`
  rw [h, sub_self] at hpx
  exact (hA.ncard_support_vectorSpectralMeasure_le_natDegree _
    (fun h0 ↦ by simp [h0] at hp0) hpx.symm).trans hpk

/-- **The dimension of a Krylov space.** For a Hermitian matrix `A`, the Krylov space
`K_k(A, b) = span {b, A b, …, A ^ (k - 1) b}` has dimension `min k |supp μ|`, where `μ` is the
scalar spectral measure of `A` at `b` and `|supp μ|` the number of its atoms. -/
theorem finrank_krylov (hA : A.IsHermitian) (b : ι → 𝕜) (k : ℕ) :
    finrank 𝕜 (krylov A b k) = min k (hA.vectorSpectralMeasure b).support.ncard := by
  -- `ξ ↦ ∑ j, ξ j • A ^ j b` has range `K_k(A, b)` and the kernel of the Vandermonde matrix of
  -- the support, since `∑ j, ξ j • A ^ j b = p(A) b` for `p = ∑ j, ξ j X ^ j`.
  let L := Fintype.linearCombination 𝕜 fun j : Fin k ↦ (A ^ (j : ℕ)) *ᵥ b
  let V := rectVandermonde (fun t : (hA.vectorSpectralMeasure b).support ↦ ((t : ℝ) : 𝕜)) 1 k
  have hL (ξ : Fin k → 𝕜) : L ξ = aeval A (∑ j : Fin k, monomial (j : ℕ) (ξ j)) *ᵥ b := by
    simp only [L, Fintype.linearCombination_apply, map_sum, aeval_monomial, sum_mulVec,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec]
  have hker : LinearMap.ker L = LinearMap.ker V.mulVecLin := by
    ext ξ
    simp only [LinearMap.mem_ker, hL, hA.aeval_mulVec_eq_zero_iff, mulVecLin_apply, funext_iff,
      V, rectVandermonde_one_mulVec, Pi.zero_apply, Subtype.forall, coe_aeval_eq_eval,
      eval_finsetSum, eval_monomial]
  have h₁ := LinearMap.finrank_range_add_finrank_ker L
  have h₂ := LinearMap.finrank_range_add_finrank_ker V.mulVecLin
  rw [Fintype.range_linearCombination, ← krylov_def, hker] at h₁
  rw [finrank_range_mulVecLin] at h₂
  have hV := rank_rectVandermonde_one
    (v := fun t : (hA.vectorSpectralMeasure b).support ↦ ((t : ℝ) : 𝕜))
    (fun s t hst ↦ Subtype.ext (RCLike.ofReal_injective hst)) k
  rw [ENat.card_coe_set_eq, ← (hA.finite_support_vectorSpectralMeasure b).cast_ncard_eq] at hV
  have : V.rank = min k (hA.vectorSpectralMeasure b).support.ncard := by
    exact_mod_cast hV.trans Nat.mono_cast.map_min.symm
  omega

/-- **The grade is the number of atoms.** For a Hermitian matrix `A`, the grade of `b`, the
dimension of the Krylov space `K_n(A, b)` for `n` the size of `A`, is the number of atoms of the
scalar spectral measure of `A` at `b`. -/
theorem finrank_krylov_card (hA : A.IsHermitian) (b : ι → 𝕜) :
    finrank 𝕜 (krylov A b (Fintype.card ι)) = (hA.vectorSpectralMeasure b).support.ncard := by
  rw [hA.finrank_krylov, min_eq_right_iff]
  -- `K_g(A, b)` for `g = |supp μ|` has dimension `g` and lies in a space of dimension `n`
  have h := (krylov A b (hA.vectorSpectralMeasure b).support.ncard).finrank_le
  rwa [hA.finrank_krylov, min_self, finrank_fintype_fun_eq_card] at h

/-- The maximum grade of a vector for a Hermitian matrix is the number of distinct
eigenvalues. This counts each eigenspace once, regardless of its dimension. -/
theorem isGreatest_finrank_krylov (hA : A.IsHermitian) :
    IsGreatest (Set.range fun b ↦ finrank 𝕜 (krylov A b (Fintype.card ι)))
      (Set.range hA.eigenvalues).ncard := by
  constructor
  · -- Choose a vector with every eigenbasis coordinate equal to one.
    let v : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun _ ↦ 1)
    let b := (hA.eigenvectorBasis.repr.symm v).ofLp
    refine ⟨b, ?_⟩
    simp only [hA.finrank_krylov_card]
    refine congrArg Set.ncard (Set.Subset.antisymm
      (hA.support_vectorSpectralMeasure_subset_range_eigenvalues b) ?_)
    rintro _ ⟨i, rfl⟩
    apply (hA.mem_support_vectorSpectralMeasure_iff_exists_eigenvectorBasis_repr_ne_zero b).mpr
    exact ⟨i, rfl, by simp [b, v]⟩
  · rintro _ ⟨b, rfl⟩
    simp only [hA.finrank_krylov_card]
    exact Set.ncard_le_ncard (hA.support_vectorSpectralMeasure_subset_range_eigenvalues b)
      (Set.finite_range _)

/-- For a Hermitian matrix `A`, the vectors `b, A b, …, A ^ (k - 1) b` are linearly independent
if and only if `k` is at most the number of atoms of the scalar spectral measure of `A` at
`b`. -/
theorem linearIndependent_pow_mulVec_iff (hA : A.IsHermitian) (b : ι → 𝕜) {k : ℕ} :
    LinearIndependent 𝕜 (fun i : Fin k ↦ (A ^ (i : ℕ)) *ᵥ b) ↔
      k ≤ (hA.vectorSpectralMeasure b).support.ncard := by
  rw [Matrix.linearIndependent_pow_mulVec_iff, hA.finrank_krylov_card]

end Matrix.IsHermitian
