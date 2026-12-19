/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Spectrum
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Biggs's multiplicity formula

Let `G` be a distance-regular graph of diameter `d` with sphere sizes `k_i`, intersection matrix
`T` and distance matrices `A_0, …, A_d`. If `T u = θ u` with `u_0 = 1`, then `θ` is an adjacency
eigenvalue of multiplicity

  `m_θ = |V| / ∑_i k_i u_i²`.

This is *Biggs's formula*. The proof here does not use the eigenmatrices of the distance scheme:

* `k_i T_(ij) = k_j T_(ji)`, so `ℓ_j = k_j u_j` satisfies `ℓ T = θ ℓ`;
* a vector `v` with `v T = θ v` is determined by `v_0`, because `T` is tridiagonal with nonzero
  subdiagonal entries `c_1, …, c_d`;
* if `A w = θ w`, then for every vertex `x` the vector `j ↦ (A_j w)_x` satisfies the same
  equation and has entry `w_x` at `0`, so it is `w_x ℓ`; that is, `A_j w = k_j u_j w`;
* hence `M = ∑_j u_j A_j` acts on the `θ`-eigenspace of `A` as the scalar `α = ∑_j k_j u_j²`,
  and since `A M = θ M` its range lies in that eigenspace; so `M² = α M`, the range of `M` is
  the eigenspace, and `trace M = α m_θ`;
* finally `trace M = u_0 |V| = |V|`, as `A_0 = I` and `A_j` has zero diagonal for `j ≠ 0`.

## Main results

* `SimpleGraph.IsDistanceRegular.sphereCount_mul_vecMul_intersectionMatrix_eq_smul`: if
  `T u = θ u`, then `ℓ_j = k_j u_j` satisfies `ℓ T = θ ℓ`.
* `SimpleGraph.IsDistanceRegular.distAdjMatrix_mulVec_eq_smul`: if `T u = θ u`, `u_0 = 1` and
  `A w = θ w`, then `A_j w = k_j u_j w`.
* `SimpleGraph.IsDistanceRegular.count_adjSpectrum`: **Biggs's formula**
  `m_θ = |V| / ∑_i k_i u_i²`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §12.2,
  p. 178.
* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press,
  2022, Theorem 1.2.1, p. 18.
-/

public section

open Finset Matrix Module

namespace SimpleGraph

namespace IsDistanceRegular

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {R : Type*}
  (hG : G.IsDistanceRegular)
include hG

/-- If `T u = θ u` for the intersection matrix `T`, then `ℓ_j = k_j u_j` satisfies `ℓ T = θ ℓ`:
weighting by the sphere sizes turns right eigenvectors of `T` into left ones. -/
theorem sphereCount_mul_vecMul_intersectionMatrix_eq_smul [NonAssocSemiring R]
    {u : Fin (G.diam + 1) → R} {θ : R} (hu : G.intersectionMatrix R *ᵥ u = θ • u) :
    (fun j : Fin (G.diam + 1) ↦ (G.sphereCount j : R) * u j) ᵥ* G.intersectionMatrix R =
      θ • fun j : Fin (G.diam + 1) ↦ (G.sphereCount j : R) * u j := by
  ext j
  have h := congrFun hu j
  -- Products with natural numbers are written as `ℕ`-multiples, which associate and commute.
  simp only [mulVec, vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, intersectionMatrix_apply,
    ← nsmul_eq_mul, ← nsmul_eq_mul'] at h ⊢
  rw [mul_smul_comm, ← h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul, mul_comm, hG.sphereCount_mul_intersectionCount_comm]

/-- **The distance matrices on an eigenspace.** If `T u = θ u` with `u_0 = 1` for the
intersection matrix `T`, and `A w = θ w` for the adjacency matrix `A`, then the distance matrix
`A_j` acts on `w` as the scalar `k_j u_j`. -/
theorem distAdjMatrix_mulVec_eq_smul [CommRing R] [NoZeroDivisors R] [CharZero R]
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

/-- **Biggs's multiplicity formula.** If `T u = θ u` with `u_0 = 1` for the intersection matrix
`T` of a distance-regular graph with sphere sizes `k_i`, then `θ` is an adjacency eigenvalue of
multiplicity `|V| / ∑_i k_i u_i²`. -/
theorem count_adjSpectrum [DecidableEq V] {θ : ℝ} {u : Fin (G.diam + 1) → ℝ}
    (hu : G.intersectionMatrix ℝ *ᵥ u = θ • u) (hu0 : u 0 = 1) :
    (G.adjSpectrum.count θ : ℝ) =
      Fintype.card V / ∑ i : Fin (G.diam + 1), (G.sphereCount i : ℝ) * u i ^ 2 := by
  set M := ∑ j : Fin (G.diam + 1), u j • G.distAdjMatrix ℝ j
  set α := ∑ i : Fin (G.diam + 1), (G.sphereCount i : ℝ) * u i ^ 2
  have hα : α ≠ 0 := by
    refine (lt_of_lt_of_le one_pos ?_).ne'
    calc (1 : ℝ) = (G.sphereCount ((0 : Fin (G.diam + 1)) : ℕ) : ℝ) * u 0 ^ 2 := by
          simp [hG.sphereCount_zero, hu0]
      _ ≤ α := single_le_sum (f := fun i : Fin (G.diam + 1) ↦ (G.sphereCount i : ℝ) * u i ^ 2)
          (fun i _ ↦ by positivity) (mem_univ 0)
  -- `M` acts on the eigenspace of `A` at `θ` as the scalar `α`.
  have hM (w : V → ℝ) (hw : w ∈ End.eigenspace (toLin' (G.adjMatrix ℝ)) θ) : M *ᵥ w = α • w := by
    rw [End.mem_eigenspace_iff, toLin'_apply', mulVecLin_apply] at hw
    simp only [M, α, sum_mulVec, smul_mulVec, hG.distAdjMatrix_mulVec_eq_smul hu hu0 hw,
      smul_smul, ← Finset.sum_smul]
    exact congrArg (· • w) (Finset.sum_congr rfl fun j _ ↦ by ring)
  -- `A M = θ M`, so the range of `M` lies in the eigenspace of `A` at `θ`.
  have hrange (v : V → ℝ) : M *ᵥ v ∈ End.eigenspace (toLin' (G.adjMatrix ℝ)) θ := by
    rw [End.mem_eigenspace_iff, toLin'_apply', mulVecLin_apply, mulVec_mulVec,
      hG.adjMatrix_mul_sum_smul_distAdjMatrix_eq_smul hu, smul_mulVec]
  have hsq : M.mulVecLin * M.mulVecLin = α • M.mulVecLin :=
    LinearMap.ext fun v ↦ by
      simpa only [mul_apply_eq_comp, LinearMap.smul_apply, mulVecLin_apply]
        using hM _ (hrange v)
  have heq : LinearMap.range M.mulVecLin = End.eigenspace (toLin' (G.adjMatrix ℝ)) θ := by
    refine le_antisymm ?_ fun w hw ↦ ⟨α⁻¹ • w, ?_⟩
    · rintro _ ⟨v, rfl⟩
      rw [mulVecLin_apply]
      exact hrange v
    rw [mulVecLin_apply, mulVec_smul, hM w hw, smul_smul, inv_mul_cancel₀ hα, one_smul]
  -- The trace of `M` is `u_0 |V| = |V|`.
  have htr : M.trace = Fintype.card V := by
    simp only [M, trace_sum, trace_smul, trace_distAdjMatrix, Fin.val_eq_zero_iff, smul_ite,
      smul_zero, Finset.sum_ite_eq', mem_univ, ite_true, hu0, one_smul]
  have h := TauCeti.LinearMap.trace_eq_mul_finrank_range hsq
  rw [heq, ← SimpleGraph.count_adjSpectrum, trace_mulVecLin_eq, htr] at h
  rw [eq_div_iff hα, h, mul_comm]

end IsDistanceRegular

end SimpleGraph
