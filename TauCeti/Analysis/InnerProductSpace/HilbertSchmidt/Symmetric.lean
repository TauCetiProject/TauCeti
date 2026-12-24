/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.InnerProductSpace.Compression
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Parseval
import TauCeti.Analysis.InnerProductSpace.Spectral.CompactSequence

/-!
# The Hilbert–Schmidt energy of a symmetric operator

A finite orthonormal family `u₁, …, uₙ` diagonalizes a symmetric operator `T` on an inner product
space if `⟪T uₖ, uₗ⟫ = 0` for `k ≠ l`. This file shows that the Hilbert–Schmidt energy of `T` is
controlled by the diagonal sums `∑ₖ |⟪T uₖ, uₖ⟫|²` of such families alone.

Suppose that these sums are at most `K` for the diagonalizing families in a subspace `W`. Then
`∑ᵢ ∑ⱼ |⟪bⱼ, T bᵢ⟫|² ≤ K` for every finite orthonormal family `b` in `W`: compress `T` to the span
of `b` and take an orthonormal eigenbasis `u` of the compression. It diagonalizes `T`, and the two
sums are both the squared Frobenius norm of the compression. If some Hilbert basis consists of
vectors of `W` and of vectors of the kernel of `T`, it follows that `T` has Hilbert–Schmidt energy
at most `K`.

Conversely, a symmetric Hilbert–Schmidt operator on a separable Hilbert space is diagonal in an
orthonormal basis, padded by zeros to a sequence, and its eigenvalues are square summable.

## Main results

* `LinearMap.IsSymmetric.sum_sum_sq_norm_inner_le_of_forall_sum_sq_norm_inner_le`: the bound for
  the matrix coefficients in a finite orthonormal family.
* `LinearMap.IsSymmetric.hilbertSchmidtEnergy_le_of_forall_sum_sq_norm_inner_le`: the bound for the
  Hilbert–Schmidt energy. In particular `T` is then a Hilbert–Schmidt operator.
* `LinearMap.IsSymmetric.exists_seq_apply_eq_smul_and_summable_sq`: the spectral expansion of a
  symmetric Hilbert–Schmidt operator along a sequence.
-/

public section

open ContinuousLinearMap Module TauCeti
open scoped InnerProductSpace ENNReal

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {W : Submodule 𝕜 E} {K : ℝ}

/-- Let `T` be a symmetric operator such that `∑ₖ |⟪T uₖ, uₖ⟫|² ≤ K` for every finite orthonormal
family `u` in the subspace `W` with `⟪T uₖ, uₗ⟫ = 0` for `k ≠ l`. Then
`∑ᵢ ∑ⱼ |⟪bⱼ, T bᵢ⟫|² ≤ K` for every finite orthonormal family `b` in `W`. -/
theorem sum_sum_sq_norm_inner_le_of_forall_sum_sq_norm_inner_le {T : E →ₗ[𝕜] E}
    (hT : T.IsSymmetric)
    (hK : ∀ (n : ℕ) (u : Fin n → E), Orthonormal 𝕜 u → (∀ k, u k ∈ W) →
      (Pairwise fun k l ↦ ⟪T (u k), u l⟫_𝕜 = 0) → ∑ k, ‖⟪T (u k), u k⟫_𝕜‖ ^ 2 ≤ K)
    {κ : Type*} [Fintype κ] {b : κ → E} (hb : Orthonormal 𝕜 b) (hbW : ∀ i, b i ∈ W) :
    ∑ i, ∑ j, ‖⟪b j, T (b i)⟫_𝕜‖ ^ 2 ≤ K := by
  let V : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range b)
  have hVW : V ≤ W := Submodule.span_le.2 (Set.range_subset_iff.2 hbW)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range b)
  let c : OrthonormalBasis κ 𝕜 V := .mk (orthonormal_span hb)
    ((Submodule.span_range_subtype_eq_top_iff V fun i ↦ Submodule.subset_span ⟨i, rfl⟩).2 rfl).ge
  have hc (i : κ) : (c i : E) = b i := by simp [c]
  -- An orthonormal eigenbasis `u` of the compression `A` of `T` to the span `V` of the family.
  let A := V.orthogonalCompression T
  have hA : A.IsSymmetric := fun x y ↦ by
    rw [V.inner_orthogonalCompression_apply, ← inner_conj_symm,
      V.inner_orthogonalCompression_apply, inner_conj_symm, hT]
  let u := hA.eigenvectorBasis rfl
  have hAu (k l : Fin (finrank 𝕜 V)) : ⟪T (u k : E), u l⟫_𝕜 = ⟪A (u k), u l⟫_𝕜 := by
    rw [hA, V.inner_orthogonalCompression_apply, hT]
  have hdiag (k l : Fin (finrank 𝕜 V)) (hkl : k ≠ l) : ⟪T (u k : E), u l⟫_𝕜 = 0 := by
    rw [hAu, hA.apply_eigenvectorBasis, inner_smul_left, u.orthonormal.2 hkl, mul_zero]
  -- Both sides are the squared Frobenius norm of `A`.
  calc ∑ i, ∑ j, ‖⟪b j, T (b i)⟫_𝕜‖ ^ 2
      = UnitarilyInvariantSeminorm.frobenius 𝕜 V V A ^ 2 := by
        rw [UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq c c]
        simp only [A, V.inner_orthogonalCompression_apply, hc]
    _ = ∑ k, ‖⟪T (u k : E), u k⟫_𝕜‖ ^ 2 := by
        rw [UnitarilyInvariantSeminorm.sq_frobenius_apply u]
        simp [hAu, u, hA.apply_eigenvectorBasis, inner_smul_left, norm_smul]
    _ ≤ K := hK _ (fun k ↦ (u k : E)) (u.orthonormal.comp_linearIsometry V.subtypeₗᵢ)
        (fun k ↦ hVW (u k).property) hdiag

/-- Let `T` be a symmetric operator such that `∑ₖ |⟪T uₖ, uₖ⟫|² ≤ K` for every finite orthonormal
family `u` in the subspace `W` with `⟪T uₖ, uₗ⟫ = 0` for `k ≠ l`. If some Hilbert basis consists of
vectors in the kernel of `T` and vectors in `W`, then the Hilbert–Schmidt energy of `T` is at most
`K`. -/
theorem hilbertSchmidtEnergy_le_of_forall_sum_sq_norm_inner_le {T : E →L[𝕜] E}
    (hT : (T : E →ₗ[𝕜] E).IsSymmetric)
    (hK : ∀ (n : ℕ) (u : Fin n → E), Orthonormal 𝕜 u → (∀ k, u k ∈ W) →
      (Pairwise fun k l ↦ ⟪T (u k), u l⟫_𝕜 = 0) → ∑ k, ‖⟪T (u k), u k⟫_𝕜‖ ^ 2 ≤ K)
    {ι : Type*} (e : HilbertBasis ι 𝕜 E) (he : ∀ i, T (e i) = 0 ∨ e i ∈ W) :
    T.hilbertSchmidtEnergy e ≤ ENNReal.ofReal K := by
  classical
  have := e.completeSpace
  let f (p : ι × ι) : ℝ≥0∞ := ‖⟪e p.2, T (e p.1)⟫_𝕜‖ₑ ^ 2
  -- The coefficient at `(i, j)` vanishes when `e i` or `e j` lies in the kernel of `T`.
  have hf (p : ι × ι) (hp : f p ≠ 0) : T (e p.1) ≠ 0 ∧ T (e p.2) ≠ 0 := by
    refine ⟨fun h ↦ hp (by simp [f, h]), fun h ↦ hp ?_⟩
    have hsymm : ⟪T (e p.2), e p.1⟫_𝕜 = ⟪e p.2, T (e p.1)⟫_𝕜 := hT _ _
    simp [f, ← hsymm, h]
  rw [T.hilbertSchmidtEnergy_eq_tsum_tsum e e, ← tsum_prod (f := fun i j ↦ f (i, j)),
    tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  -- Bound the partial sum over `F` by the one over a square `U ×ˢ U` of basis vectors in `W`.
  let U := (F.image Prod.fst ∪ F.image Prod.snd).filter fun i ↦ T (e i) ≠ 0
  calc ∑ p ∈ F, f p ≤ ∑ p ∈ U ×ˢ U, f p := Finset.sum_le_sum_of_ne_zero fun p hp hp0 ↦ by
        simp only [U, Finset.mem_product, Finset.mem_filter, Finset.mem_union]
        exact ⟨⟨.inl (Finset.mem_image_of_mem _ hp), (hf p hp0).1⟩,
          .inr (Finset.mem_image_of_mem _ hp), (hf p hp0).2⟩
    _ = ENNReal.ofReal (∑ i : U, ∑ j : U, ‖⟪e j, T (e i)⟫_𝕜‖ ^ 2) := by
        rw [Finset.sum_product, ← Finset.sum_coe_sort U,
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_coe_sort U, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal <|
        hT.sum_sum_sq_norm_inner_le_of_forall_sum_sq_norm_inner_le hK
          (e.orthonormal.comp _ Subtype.val_injective)
          fun i ↦ (he i).resolve_left (Finset.mem_filter.1 i.property).2

/-- **The spectral expansion of a symmetric Hilbert–Schmidt operator.** On a separable Hilbert
space there are pairwise orthogonal vectors `eₙ`, each of norm `1` or equal to `0`, and real numbers
`tₙ` with `T eₙ = tₙ eₙ` and `∑ tₙ² < ∞`, such that Parseval's identity
`⟪x, y⟫ = ∑ₙ ⟪x, eₙ⟫ ⟪eₙ, y⟫` holds. The numbers `tₙ` at the zero vectors are `0`. -/
theorem exists_seq_apply_eq_smul_and_summable_sq [TopologicalSpace.SeparableSpace E]
    {T : E →L[𝕜] E} (hT : (T : E →ₗ[𝕜] E).IsSymmetric) {ι : Type*} {b : HilbertBasis ι 𝕜 E}
    (hHS : T.hilbertSchmidtEnergy b ≠ ∞) :
    ∃ (e : ℕ → E) (t : ℕ → ℝ), (∀ n, T (e n) = (t n : 𝕜) • e n) ∧
      (Pairwise fun m n ↦ ⟪e m, e n⟫_𝕜 = 0) ∧ (∀ n, ‖e n‖ = 1 ∨ e n = 0 ∧ t n = 0) ∧
        (Summable fun n ↦ t n ^ 2) ∧
          ∀ x y, HasSum (fun n ↦ ⟪x, e n⟫_𝕜 * ⟪e n, y⟫_𝕜) ⟪x, y⟫_𝕜 := by
  have := b.completeSpace
  obtain ⟨e, t, he, horth, hn, hpars⟩ := exists_seq_apply_eq_smul_and_hasSum_inner_mul_inner
    (isCompactOperator_of_hilbertSchmidtEnergy_ne_top hHS) hT
  have hsq (x : E) : HasSum (fun n ↦ ‖⟪e n, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2) := by
    rw [← RCLike.hasSum_ofReal 𝕜]
    convert hpars x x using 1
    · ext n
      rw [← inner_conj_symm x, RCLike.conj_mul, RCLike.ofReal_pow]
    · rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  refine ⟨e, t, he, horth, hn, ?_, hpars⟩
  refine (T.hasSum_sq_norm_apply_of_hasSum_sq_norm_inner b hHS hsq).summable.congr fun n ↦ ?_
  rcases hn n with h1 | ⟨h0, ht⟩
  · rw [he, norm_smul, h1, mul_one, RCLike.norm_ofReal, sq_abs]
  · simp [h0, ht]

end LinearMap.IsSymmetric
