/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.IntersectionMatrix
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.DistinctEigenvalues
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# The eigenvalues of a distance-regular graph

A distance-regular graph of diameter `d` has exactly `d + 1` distinct adjacency eigenvalues, and
they are the roots of the characteristic polynomial of its tridiagonal intersection matrix `T`;
in fact `χ_T = ∏_θ (X - θ)` over the distinct eigenvalues `θ`, so the roots of `χ_T` are real
and simple.

The two inclusions come from the matrix form `A A_j = ∑_i T_(ij) A_i` of the distance recurrence:

* if `A w = θ w`, then for every vertex `x` the vector `u_j = (A_j w)_x` satisfies `u T = θ u`,
  and `u_0 = w_x`, so `u` is a left eigenvector of `T` once `w_x ≠ 0`;
* if `T u = θ u`, then `M = ∑_j u_j A_j` satisfies `A M = θ M`, and `M` has the entry `u_j` at
  every pair at distance `j`, so a nonzero column of `M` is an eigenvector of `A`.

Hence the distinct eigenvalues of `A` are among the at most `d + 1` roots of `χ_T`, and there are
at least `d + 1` of them by the diameter bound
(`SimpleGraph.diam_add_one_le_card_adjSpectrum_toFinset`).

## Main results

* `SimpleGraph.IsDistanceRegular.vecMul_intersectionMatrix_eq_smul`: if `A w = θ w`, then
  `u_j = (A_j w)_x` satisfies `u T = θ u`, so it is a left eigenvector of `T` once `w_x ≠ 0`.
* `SimpleGraph.IsDistanceRegular.adjMatrix_mul_sum_smul_distAdjMatrix_eq_smul`: if `T u = θ u`,
  then `A (∑_j u_j A_j) = θ ∑_j u_j A_j`.
* `SimpleGraph.IsDistanceRegular.distAdjMatrix_mulVec_eq_smul`: on a distance-regular graph,
  work over an additively torsion-free commutative ring and let `k_j` be the sphere sizes.
  If `T u = θ u`, `u_0 = 1` and `A w = θ w`, then `A_j w = k_j u_j w`.
* `SimpleGraph.IsDistanceRegular.mem_adjSpectrum_iff_isRoot_charpoly`: `θ` is an adjacency
  eigenvalue exactly when it is a root of the characteristic polynomial of `T`.
* `SimpleGraph.IsDistanceRegular.card_adjSpectrum_toFinset`: there are exactly `diam + 1` distinct
  adjacency eigenvalues.
* `SimpleGraph.IsDistanceRegular.charpoly_intersectionMatrix_eq_prod`: `χ_T` is the product of
  `X - θ` over the distinct adjacency eigenvalues `θ`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §12.2,
  p. 178.
* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press,
  2022, §1.2, p. 18.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

namespace IsDistanceRegular

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {R : Type*}
  (hG : G.IsDistanceRegular)
include hG

/-- If `A w = θ w`, then for every vertex `x` the vector `u_j = (A_j w)_x` of the entries at `x`
of the distance matrices applied to `w` satisfies `u T = θ u` for the intersection matrix `T`.
Since `u_0 = w_x`, it is a left eigenvector of `T` once `w_x ≠ 0`. -/
theorem vecMul_intersectionMatrix_eq_smul [CommSemiring R] {w : V → R} {θ : R}
    (hw : G.adjMatrix R *ᵥ w = θ • w) (x : V) :
    (fun j : Fin (G.diam + 1) ↦ (G.distAdjMatrix R j *ᵥ w) x) ᵥ* G.intersectionMatrix R =
      θ • fun j : Fin (G.diam + 1) ↦ (G.distAdjMatrix R j *ᵥ w) x := by
  ext j
  -- Transposing `A A_j = ∑_i T_(ij) A_i` gives `A_j A = ∑_i T_(ij) A_i`, as all `A_i` are
  -- symmetric.
  have h := congrArg Matrix.transpose (hG.adjMatrix_mul_distAdjMatrix_eq_sum (R := R) j)
  simp only [transpose_mul, transpose_distAdjMatrix, transpose_adjMatrix, transpose_sum,
    transpose_smul] at h
  have h' := congrFun (congrArg (· *ᵥ w) h) x
  simp only [← mulVec_mulVec, hw, mulVec_smul, sum_mulVec, smul_mulVec, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at h'
  simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, h', mul_comm]

/-- If `T u = θ u`, the combination `M = ∑_j u_j A_j` of the distance matrices satisfies
`A M = θ M`. -/
theorem adjMatrix_mul_sum_smul_distAdjMatrix_eq_smul [CommSemiring R]
    {u : Fin (G.diam + 1) → R} {θ : R} (hu : G.intersectionMatrix R *ᵥ u = θ • u) :
    G.adjMatrix R * ∑ j, u j • G.distAdjMatrix R j = θ • ∑ j, u j • G.distAdjMatrix R j := by
  simp_rw [Matrix.mul_sum, Matrix.mul_smul, hG.adjMatrix_mul_distAdjMatrix_eq_sum,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  have := congrFun hu i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  rw [← this]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **The distance matrices on an eigenspace.** Let `k_j` be the sphere sizes of a distance-regular
graph. Over an additively torsion-free commutative ring, if `T u = θ u` with `u_0 = 1` for the
intersection matrix `T`, and `A w = θ w` for the adjacency matrix `A`, then the distance matrix
`A_j` acts on `w` as the scalar `k_j u_j`. -/
theorem distAdjMatrix_mulVec_eq_smul [CommRing R] [IsAddTorsionFree R]
    {u : Fin (G.diam + 1) → R} {θ : R} (hu : G.intersectionMatrix R *ᵥ u = θ • u)
    (hu0 : u 0 = 1) {w : V → R} (hw : G.adjMatrix R *ᵥ w = θ • w) (j : Fin (G.diam + 1)) :
    G.distAdjMatrix R j *ᵥ w = ((G.sphereCount j : R) * u j) • w := by
  ext x
  -- The vectors `j ↦ (A_j w)_x` and `w_x ℓ`, with `ℓ_j = k_j u_j`, satisfy `v T = θ v` and agree
  -- at `0`.
  have key := eq_zero_of_vecMul_intersectionMatrix_eq_smul (G := G)
    (v := (fun j : Fin (G.diam + 1) ↦ (G.distAdjMatrix R j *ᵥ w) x) -
      w x • fun j : Fin (G.diam + 1) ↦ (G.sphereCount j : R) * u j) (θ := θ) ?_ ?_
  · have := congrFun key j
    rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, Pi.smul_apply, smul_eq_mul] at this
    rw [this, Pi.smul_apply, smul_eq_mul, mul_comm]
  · rw [sub_vecMul, smul_vecMul, hG.vecMul_intersectionMatrix_eq_smul hw x,
      hG.sphereCount_mul_vecMul_intersectionMatrix_eq_smul hu, smul_sub, smul_comm]
  · classical
    simp [hG.connected.preconnected.distAdjMatrix_zero, hG.sphereCount_zero, hu0]

variable [DecidableEq V]

/-- **The eigenvalues of a distance-regular graph are the eigenvalues of `T`.** A real number is
an adjacency eigenvalue of a distance-regular graph exactly when it is a root of the
characteristic polynomial of the intersection matrix. -/
theorem mem_adjSpectrum_iff_isRoot_charpoly {θ : ℝ} :
    θ ∈ G.adjSpectrum ↔ (G.intersectionMatrix ℝ).charpoly.IsRoot θ := by
  rw [mem_adjSpectrum_iff, mem_spectrum_iff_exists_mulVec_eq_smul]
  constructor
  · rintro ⟨w, hw0, hw⟩
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hw0
    refine isRoot_charpoly_iff_exists_vecMul_eq_smul.2
      ⟨fun j : Fin (G.diam + 1) ↦ (G.distAdjMatrix ℝ j *ᵥ w) x, fun h ↦ hx ?_,
        hG.vecMul_intersectionMatrix_eq_smul hw x⟩
    -- The entry at `0` is `(A_0 w)_x = w_x`, since `A_0 = 1`.
    have h0 := congrFun h 0
    rwa [Fin.val_zero, hG.connected.preconnected.distAdjMatrix_zero, one_mulVec] at h0
  · rintro hθ
    obtain ⟨u, hu0, hu⟩ := isRoot_charpoly_iff_exists_mulVec_eq_smul.1 hθ
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hu0
    have := hG.connected.nonempty
    obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam (Nat.lt_succ_iff.1 j.isLt)
    -- The column of `M = ∑_j u_j A_j` at `y` is an eigenvector, nonzero at `x`.
    have hM : (∑ j, u j • G.distAdjMatrix ℝ j) x y = u j := by
      rw [sum_smul_distAdjMatrix_apply hG.ediam_ne_top, (distRel_eq_iff hG.ediam_ne_top).2 hxy]
    refine ⟨(∑ j, u j • G.distAdjMatrix ℝ j) *ᵥ Pi.single y 1, fun h ↦ hj ?_, ?_⟩
    · have := congrFun h x
      rwa [mulVec_single_one, col_apply, hM] at this
    · rw [mulVec_mulVec, hG.adjMatrix_mul_sum_smul_distAdjMatrix_eq_smul hu, smul_mulVec]

/-- **A distance-regular graph of diameter `d` has exactly `d + 1` distinct eigenvalues.** -/
theorem card_adjSpectrum_toFinset : G.adjSpectrum.toFinset.card = G.diam + 1 := by
  have := hG.connected.nonempty
  refine le_antisymm ?_ G.diam_add_one_le_card_adjSpectrum_toFinset
  have hT := (G.intersectionMatrix ℝ).charpoly_monic.ne_zero
  refine (card_le_degree_of_subset_roots (p := (G.intersectionMatrix ℝ).charpoly)
    fun θ hθ ↦ ?_).trans_eq (by rw [charpoly_natDegree_eq_dim, Fintype.card_fin])
  rw [mem_roots hT, ← hG.mem_adjSpectrum_iff_isRoot_charpoly]
  exact Multiset.mem_toFinset.1 hθ

/-- **The characteristic polynomial of `T`.** On a distance-regular graph, the characteristic
polynomial of the intersection matrix is `∏_θ (X - θ)` over the distinct adjacency eigenvalues
`θ`; in particular its roots are real and simple. -/
theorem charpoly_intersectionMatrix_eq_prod :
    (G.intersectionMatrix ℝ).charpoly = ∏ θ ∈ G.adjSpectrum.toFinset, (X - C θ) := by
  have hT := (G.intersectionMatrix ℝ).charpoly_monic
  have hP : (∏ θ ∈ G.adjSpectrum.toFinset, (X - C θ)).Monic :=
    monic_prod_of_monic _ _ fun θ _ ↦ monic_X_sub_C θ
  -- The product divides `χ_T`, since its roots are distinct roots of `χ_T`, and both are monic
  -- of degree `diam + 1`.
  refine eq_of_monic_of_dvd_of_natDegree_le hP hT ?_ ?_
  · rw [Finset.prod_eq_multiset_prod, Multiset.prod_X_sub_C_dvd_iff_le_roots hT.ne_zero]
    refine (Multiset.le_iff_subset G.adjSpectrum.toFinset.nodup).2 fun θ hθ ↦ ?_
    rw [mem_roots hT.ne_zero, ← hG.mem_adjSpectrum_iff_isRoot_charpoly]
    exact Multiset.mem_toFinset.1 hθ
  · rw [charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_prod_of_monic _ _
      fun θ _ ↦ monic_X_sub_C θ]
    simp [hG.card_adjSpectrum_toFinset]

end IsDistanceRegular

end SimpleGraph
