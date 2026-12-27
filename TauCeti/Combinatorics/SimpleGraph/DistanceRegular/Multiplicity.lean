/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Spectrum
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Biggs's multiplicity formula

Let `G` be a distance-regular graph of diameter `d` on `n` vertices, with adjacency matrix `A`,
distance matrices `A_0, …, A_d`, sphere sizes `k_0, …, k_d` and tridiagonal intersection matrix
`T`. If `T u = θ u` with `u_0 = 1`, then `θ` is an adjacency eigenvalue of multiplicity

  `m(θ) = n / ∑_i k_i u_i²`.

Since the multiplicities are integers, this is the source of the classical feasibility conditions
on intersection arrays, such as those behind the Feit–Higman theorem.

The proof works with the matrix `M = ∑_j u_j A_j`, which satisfies `A M = θ M`:

* `T` is a Jacobi matrix (`SimpleGraph.intersectionMatrix_eq_jacobiMatrix`) whose entries
  `c_1, …, c_d` below the diagonal are positive, so a left eigenvector of `T` is determined by its
  entry at `0`;
* `j ↦ k_j u_j` is a left eigenvector of `T`, because `k_i T_(ij) = k_j T_(ji)`; so is
  `j ↦ (A_j w)_x` for every `θ`-eigenvector `w` of `A` and every vertex `x`. Comparing the two
  gives `A_j w = k_j u_j w`: each distance matrix acts on the `θ`-eigenspace by a scalar;
* hence `M` acts on the `θ`-eigenspace as the scalar `s = ∑_j k_j u_j²`, which is at least
  `k_0 u_0² = 1`. Since the columns of `M` lie in that eigenspace, `M` maps onto it and
  `M² = s M`, so `tr M = s · m(θ)`; and `tr M = n u_0 = n`.

## Main results

* `SimpleGraph.intersectionMatrix_eq_jacobiMatrix`: `T` is the Jacobi matrix with superdiagonal
  `b_i`, diagonal `a_i` and subdiagonal `c_i`.
* `SimpleGraph.eq_zero_of_vecMul_intersectionMatrix_eq_smul`: a left eigenvector of `T` vanishing
  at `0` is zero.
* `SimpleGraph.IsDistanceRegular.sphereCount_mul_vecMul_intersectionMatrix_eq_smul`: if
  `T u = θ u`, then `j ↦ k_j u_j` is a left eigenvector of `T` for `θ`.
* `SimpleGraph.IsDistanceRegular.distAdjMatrix_mulVec_eq_smul`: if `T u = θ u` with `u_0 = 1`,
  then `A_j w = k_j u_j w` for every `θ`-eigenvector `w` of `A`.
* `SimpleGraph.IsDistanceRegular.count_adjSpectrum`: **Biggs's formula** `m(θ) = n / ∑_i k_i u_i²`.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press, 1993, Chapter 21.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §12.2,
  p. 178.
* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press,
  2022, Theorem 1.2.1, p. 18.
-/

public section

open Finset Matrix TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {R : Type*}

/-- The intersection matrix is the Jacobi matrix of order `diam + 1` with the entries `b_i`
above the diagonal, the diagonal `a_i` and the entries `c_i` below the diagonal. -/
theorem intersectionMatrix_eq_jacobiMatrix [CommRing R] :
    G.intersectionMatrix R = jacobiMatrix (fun k ↦ (G.intersectionB k : R))
      (fun k ↦ (G.intersectionA k : R)) (fun k ↦ (G.intersectionC k : R)) (G.diam + 1) := by
  ext i j
  obtain h | h | h | h : (i : ℕ) = j ∨ (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 ∨
      ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) := by omega
  · rw [Fin.ext h, intersectionMatrix_apply_self, jacobiMatrix_apply_self]
  · rw [intersectionMatrix_apply_of_eq_add_one h, jacobiMatrix_apply_superdiag _ _ _ h]
  · rw [intersectionMatrix_apply_of_add_one_eq h.symm, jacobiMatrix_apply_subdiag _ _ _ h]
  · rw [intersectionMatrix_apply_eq_zero h, jacobiMatrix_apply_eq_zero _ _ _ h]

/-- **A left eigenvector of the intersection matrix is determined by its entry at `0`.** For
every finite graph, over a domain of characteristic zero, a vector `v` with `v T = θ v` and
`v_0 = 0` is zero, since the entries `c_1, …, c_d` of `T` below the diagonal are positive. -/
theorem eq_zero_of_vecMul_intersectionMatrix_eq_smul [CommRing R] [IsDomain R] [CharZero R]
    {v : Fin (G.diam + 1) → R} {θ : R} (hv : v ᵥ* G.intersectionMatrix R = θ • v)
    (h0 : v 0 = 0) : v = 0 := by
  -- `v` is in the kernel of `Tᵀ - θ`, a Jacobi matrix with the entries `c_(i+1)` above the
  -- diagonal.
  have hT : (G.intersectionMatrix R)ᵀ - θ • 1 = jacobiMatrix
      (fun k ↦ (G.intersectionC (k + 1) : R)) (fun k ↦ (G.intersectionA k : R) - θ)
      (fun k ↦ (G.intersectionB (k - 1) : R)) (G.diam + 1) := by
    rw [intersectionMatrix_eq_jacobiMatrix, transpose_jacobiMatrix, jacobiMatrix_sub_smul_one]
  refine eq_zero_of_jacobiMatrix_mulVec_eq_zero (fun k ↦ (G.intersectionC (k + 1) : R))
    (fun k ↦ (G.intersectionA k : R) - θ) (fun k ↦ (G.intersectionB (k - 1) : R))
    (fun i hi ↦ Nat.cast_ne_zero.2 (intersectionC_pos i.succ_ne_zero hi).ne') ?_ h0
  rw [← hT, sub_mulVec, mulVec_transpose, hv, smul_mulVec, one_mulVec, sub_self]

namespace IsDistanceRegular

variable (hG : G.IsDistanceRegular)
include hG

/-- **A left eigenvector from a right eigenvector.** On a distance-regular graph, if `T u = θ u`,
then the vector `j ↦ k_j u_j` satisfies `(k u) T = θ (k u)`, because `k_i T_(ij) = k_j T_(ji)`. -/
theorem sphereCount_mul_vecMul_intersectionMatrix_eq_smul [CommSemiring R]
    {u : Fin (G.diam + 1) → R} {θ : R} (hu : G.intersectionMatrix R *ᵥ u = θ • u) :
    (fun j : Fin (G.diam + 1) ↦ (G.sphereCount j : R) * u j) ᵥ* G.intersectionMatrix R =
      θ • fun j : Fin (G.diam + 1) ↦ (G.sphereCount j : R) * u j := by
  ext j
  have hj := congrFun hu j
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hj
  simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
  calc ∑ i : Fin (G.diam + 1), (G.sphereCount i : R) * u i * G.intersectionMatrix R i j
      = (G.sphereCount j : R) * ∑ i, G.intersectionMatrix R j i * u i := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [mul_right_comm, hG.sphereCount_mul_intersectionMatrix_apply, mul_assoc]
    _ = θ * ((G.sphereCount j : R) * u j) := by rw [hj, mul_left_comm]

/-- **The distance matrices act on an eigenspace by scalars.** On a distance-regular graph, if
`T u = θ u` with `u_0 = 1`, then every distance matrix `A_j` acts on the `θ`-eigenspace of the
adjacency matrix as multiplication by `k_j u_j`. -/
theorem distAdjMatrix_mulVec_eq_smul [CommRing R] [IsDomain R] [CharZero R]
    {u : Fin (G.diam + 1) → R} {θ : R} (hu : G.intersectionMatrix R *ᵥ u = θ • u)
    (hu0 : u 0 = 1) {w : V → R} (hw : G.adjMatrix R *ᵥ w = θ • w) (j : Fin (G.diam + 1)) :
    G.distAdjMatrix R j *ᵥ w = ((G.sphereCount j : R) * u j) • w := by
  classical
  ext x
  -- Both `j ↦ (A_j w)_x` and `j ↦ w_x k_j u_j` are left eigenvectors of `T`, with entry `w_x`
  -- at `0`; so their difference vanishes.
  have h := eq_zero_of_vecMul_intersectionMatrix_eq_smul
    (v := (fun j : Fin (G.diam + 1) ↦ (G.distAdjMatrix R j *ᵥ w) x) -
      w x • fun j : Fin (G.diam + 1) ↦ (G.sphereCount j : R) * u j) (θ := θ)
    (by rw [sub_vecMul, smul_vecMul, hG.vecMul_intersectionMatrix_eq_smul hw,
      hG.sphereCount_mul_vecMul_intersectionMatrix_eq_smul hu, smul_comm, smul_sub])
    (by simp [hG.connected.preconnected.distAdjMatrix_zero, hG.sphereCount_zero, hu0])
  have hj := congrFun h j
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hj
  rw [hj, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- On a distance-regular graph, if `T u = θ u` with `u_0 = 1`, the matrix `∑_j u_j A_j` acts on
the `θ`-eigenspace of the adjacency matrix as multiplication by `∑_j k_j u_j²`. -/
private theorem sum_smul_distAdjMatrix_mulVec_eq_smul [CommRing R] [IsDomain R] [CharZero R]
    {u : Fin (G.diam + 1) → R} {θ : R} (hu : G.intersectionMatrix R *ᵥ u = θ • u)
    (hu0 : u 0 = 1) {w : V → R} (hw : G.adjMatrix R *ᵥ w = θ • w) :
    (∑ j, u j • G.distAdjMatrix R j) *ᵥ w =
      (∑ j : Fin (G.diam + 1), (G.sphereCount j : R) * u j ^ 2) • w := by
  simp only [sum_mulVec, smul_mulVec, hG.distAdjMatrix_mulVec_eq_smul hu hu0 hw, smul_smul,
    ← sum_smul]
  congr 1
  exact sum_congr rfl fun j _ ↦ by ring

variable [DecidableEq V]

/-- **Biggs's multiplicity formula.** On a distance-regular graph with `n` vertices, if the
intersection matrix has a right eigenvector `u` for `θ` with `u_0 = 1`, then `θ` is an adjacency
eigenvalue of multiplicity `n / ∑_i k_i u_i²`, where the `k_i` are the sphere sizes. -/
theorem count_adjSpectrum {θ : ℝ} {u : Fin (G.diam + 1) → ℝ}
    (hu : G.intersectionMatrix ℝ *ᵥ u = θ • u) (hu0 : u 0 = 1) :
    (G.adjSpectrum.count θ : ℝ) =
      Fintype.card V / ∑ i : Fin (G.diam + 1), (G.sphereCount i : ℝ) * u i ^ 2 := by
  set M := ∑ j, u j • G.distAdjMatrix ℝ j
  set s := ∑ i : Fin (G.diam + 1), (G.sphereCount i : ℝ) * u i ^ 2
  -- `s ≥ k_0 u_0² = 1`.
  have hs : 0 < s := by
    refine one_pos.trans_le ((le_of_eq ?_).trans
      (single_le_sum (fun i _ ↦ by positivity) (mem_univ (0 : Fin (G.diam + 1)))))
    simp [hG.sphereCount_zero, hu0]
  -- The columns of `M` are `θ`-eigenvectors of `A`, and `M` acts on them as `s`.
  have hAM (v : V → ℝ) : G.adjMatrix ℝ *ᵥ (M *ᵥ v) = θ • (M *ᵥ v) := by
    rw [mulVec_mulVec, hG.adjMatrix_mul_sum_smul_distAdjMatrix_eq_smul hu, smul_mulVec]
  have hrange : LinearMap.range M.mulVecLin =
      Module.End.eigenspace (toLin' (G.adjMatrix ℝ)) θ := by
    ext w
    rw [LinearMap.mem_range, Module.End.mem_eigenspace_iff, toLin'_apply', mulVecLin_apply]
    refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ hAM v, fun hw ↦ ⟨s⁻¹ • w, ?_⟩⟩
    rw [mulVecLin_apply, mulVec_smul, hG.sum_smul_distAdjMatrix_mulVec_eq_smul hu hu0 hw,
      smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hMM : M.mulVecLin * M.mulVecLin = s • M.mulVecLin := by
    refine LinearMap.ext fun v ↦ ?_
    rw [mul_apply_eq_comp, LinearMap.smul_apply, mulVecLin_apply, mulVecLin_apply,
      hG.sum_smul_distAdjMatrix_mulVec_eq_smul hu hu0 (hAM v)]
  -- The diagonal entries of `M` are `u_0 = 1`.
  have htr : M.trace = Fintype.card V := by
    simp [M, Matrix.trace, sum_smul_distAdjMatrix_apply hG.ediam_ne_top, hu0]
  have h := TauCeti.LinearMap.trace_eq_mul_finrank_range hMM
  rw [trace_mulVecLin_eq, htr, hrange, ← G.count_adjSpectrum θ] at h
  rw [h, mul_div_cancel_left₀ _ hs.ne']

end IsDistanceRegular

end SimpleGraph
