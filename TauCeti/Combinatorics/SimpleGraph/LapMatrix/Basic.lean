/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic

/-!
# Basic identities for graph Laplacians

For a regular graph, the Laplacian is the degree times the identity minus adjacency
(`SimpleGraph.IsRegularOfDegree.lapMatrix_eq`), using Mathlib's `IsRegularOfDegree.degMatrix_eq`.
Off the diagonal, the Laplacian is the negated adjacency matrix
(`SimpleGraph.lapMatrix_apply_of_ne`).
The Laplacian of an edge-disjoint union is the sum of the two Laplacians. In particular,
the Laplacians of a graph and its complement sum to the Laplacian of the complete graph, so the
Laplacian of the complement is `nI - J - L` (`SimpleGraph.lapMatrix_compl`).
For a regular graph, the kernel of the Laplacian is the adjacency eigenspace at the degree.
For a connected graph, the real Laplacian kernel is the line spanned by the all-ones vector
(`SimpleGraph.Connected.ker_mulVecLin_lapMatrix_eq_span`); so for a connected `k`-regular graph
the adjacency eigenspace at `k` is that line
(`SimpleGraph.Connected.eigenspace_adjMatrix_eq_span`).
For a preconnected graph, a symmetric real matrix `M` with `L M = 0` has all entries equal
(`SimpleGraph.Preconnected.eq_of_lapMatrix_mul_eq_zero`).
The trace of the Laplacian is twice the number of edges
(`SimpleGraph.trace_lapMatrix_eq_twice_card_edges`), which feeds the Laplacian eigenvalue sum.
The per-edge matrix `Sym2.edgeLapMatrix` is the outer product of the difference of the endpoint
coordinate vectors by `Sym2.edgeLapMatrix_mk`, and is positive semidefinite by
`Sym2.posSemidef_edgeLapMatrix`.

The trace identity for `(D + bA)²` is adapted from
`ASGT/LineSystemsAndSwitching/SpectralDetermination.lean` of the project `lean-ASGT`
(https://github.com/bjbraams/lean-ASGT).

Since the Laplacian is symmetric with `L 𝟙 = 0`, the all-ones vector is orthogonal to its range.
If `L f = θ f` and `f` vanishes at a vertex `z`, then `f` sums to `0` over the neighbours of `z`
(`SimpleGraph.sum_neighborFinset_eq_zero_of_lapMatrix_mulVec_eq_smul`).
-/

public section

open Finset Matrix

namespace Sym2

variable {V : Type*}

/-- The ordinary edge contribution is zero on diagonal pairs or outside the endpoints;
on a nondiagonal pair its supported entries are `1` on the diagonal and `-1` elsewhere. -/
noncomputable def edgeLapMatrix (e : Sym2 V) (R : Type*) [Zero R] [One R] [Neg R] : Matrix V V R :=
  open scoped Classical in
  Matrix.of fun i j ↦ if ¬ e.IsDiag ∧ i ∈ e ∧ j ∈ e then
    (if i = j then 1 else -1) else 0

/-- Entries of the ordinary edge contribution are guarded by endpoint membership. -/
@[simp]
theorem edgeLapMatrix_apply (e : Sym2 V) (R : Type*) [Zero R] [One R] [Neg R] (i j : V) :
    e.edgeLapMatrix R i j = (open scoped Classical in
      if ¬ e.IsDiag ∧ i ∈ e ∧ j ∈ e then (if i = j then 1 else -1) else 0) := by
  rfl

/-- The ordinary edge contribution vanishes on diagonal pairs. -/
@[simp]
theorem edgeLapMatrix_of_isDiag {e : Sym2 V} (R : Type*) [Zero R] [One R] [Neg R]
    (he : e.IsDiag) : e.edgeLapMatrix R = 0 :=
  Matrix.ext fun i j ↦ by simp [he]

/-- The edge Laplacian of `s(x, y)` is the outer product of `eₓ - eᵧ` with itself. -/
@[simp]
theorem edgeLapMatrix_mk [DecidableEq V] (R : Type*) [AddGroup R] [MulOneClass R]
    [RightDistribClass R] (x y : V) :
    (s(x, y) : Sym2 V).edgeLapMatrix R =
      vecMulVec (Pi.single x 1 - Pi.single y 1) (Pi.single x 1 - Pi.single y 1) := by
  classical
  have hzero (a : R) : 0 * a = 0 := by
    have h : 0 * a + 0 = 0 * a + 0 * a := by
      rw [add_zero, ← add_mul, add_zero]
    exact (add_left_cancel h).symm
  have hneg (a : R) : (-1 : R) * a = -a := by
    apply eq_neg_of_add_eq_zero_left
    calc
      (-1 : R) * a + a = (-1 : R) * a + 1 * a := by rw [one_mul]
      _ = 0 := by rw [← add_mul, neg_add_cancel, hzero]
  rcases eq_or_ne x y with rfl | hxy
  · ext i j
    simp [mk_isDiag_iff, vecMulVec_apply, hzero]
  · ext i j
    by_cases hix : i = x <;> by_cases hiy : i = y <;>
      by_cases hjx : j = x <;> by_cases hjy : j = y <;>
      simp [mk_isDiag_iff, mem_iff, vecMulVec_apply, Pi.sub_apply,
        hzero, hneg, hxy, hix, hiy, hjx, hjy, eq_comm]

/-- Every ordinary edge contribution is positive semidefinite over a star-ordered ring. -/
theorem posSemidef_edgeLapMatrix (e : Sym2 V) (R : Type*) [Ring R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] : (e.edgeLapMatrix R).PosSemidef := by
  classical
  induction e using Sym2.ind with | _ x y =>
    rw [edgeLapMatrix_mk]
    have h := posSemidef_vecMulVec_self_star (Pi.single x 1 - Pi.single y 1 : V → R)
    simpa only [star_sub, Pi.star_single, star_one] using h

end Sym2

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a regular graph, the adjacency eigenspace at the degree is the Laplacian kernel. -/
theorem IsRegularOfDegree.eigenspace_adjMatrix_eq_ker_lapMatrix
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (h : G.IsRegularOfDegree k)
    (R : Type*) [CommRing R] :
    Module.End.eigenspace (G.adjMatrix R).mulVecLin (k : R) =
      (G.lapMatrix R).mulVecLin.ker := by
  ext x
  simp only [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, mulVecLin_apply,
    lapMatrix, h.degMatrix_eq R, sub_mulVec, natCast_mulVec, sub_eq_zero, eq_comm]

/-- The kernel of the real Laplacian of a connected graph is the line spanned by the all-ones
vector. -/
theorem Connected.ker_mulVecLin_lapMatrix_eq_span {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) : LinearMap.ker (G.lapMatrix ℝ).mulVecLin = ℝ ∙ (1 : V → ℝ) := by
  ext x
  rw [LinearMap.mem_ker, mulVecLin_apply, lapMatrix_mulVec_eq_zero_iff_forall_reachable,
    Submodule.mem_span_singleton]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨v⟩ := hG.nonempty
    exact ⟨x v, funext fun w ↦ by simp [h v w (hG.preconnected v w)]⟩
  · rintro ⟨c, rfl⟩ i j -
    simp

omit [DecidableEq V] in
/-- In a connected `k`-regular graph, the real adjacency eigenspace at `k` is the line spanned
by the all-ones vector. -/
theorem Connected.eigenspace_adjMatrix_eq_span {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {k : ℕ} (hk : G.IsRegularOfDegree k) :
    Module.End.eigenspace (G.adjMatrix ℝ).mulVecLin (k : ℝ) = ℝ ∙ (1 : V → ℝ) := by
  classical
  rw [hk.eigenspace_adjMatrix_eq_ker_lapMatrix, hG.ker_mulVecLin_lapMatrix_eq_span]

/-- A symmetric real matrix annihilated on the left by a preconnected graph's Laplacian
has equal entries. -/
theorem Preconnected.eq_of_lapMatrix_mul_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Preconnected) {M : Matrix V V ℝ} (hM : M.IsSymm) (h : G.lapMatrix ℝ * M = 0)
    (u v x y : V) : M u v = M x y := by
  -- Each column of `M` is in the kernel of `L`, hence constant; symmetry makes the rows constant.
  have hcol (i j w : V) : M i w = M j w := by
    have hw := congrArg (fun N ↦ N.col w) h
    simp only [col_mul_eq_mulVec_col, col_zero, Pi.zero_apply] at hw
    simpa only [col_apply] using
      (lapMatrix_mulVec_eq_zero_iff_forall_reachable G).1 hw i j (hG i j)
  rw [hcol u x v, ← hM.apply x v, hcol v y x, hM.apply]

/-- For a `d`-regular graph, the Laplacian is `d` times the identity minus adjacency. -/
theorem IsRegularOfDegree.lapMatrix_eq (R : Type*) [AddGroupWithOne R]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    G.lapMatrix R = (d : Matrix V V R) - G.adjMatrix R := by
  rw [lapMatrix, hd.degMatrix_eq R]

/-- Each diagonal entry of the Laplacian is the degree of its vertex. -/
@[simp]
theorem lapMatrix_apply_self (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*}
    [AddGroupWithOne R] (i : V) : G.lapMatrix R i i = G.degree i := by
  simp [lapMatrix, degMatrix]

/-- Off the diagonal, the Laplacian is the negated adjacency matrix. -/
@[simp]
theorem lapMatrix_apply_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*}
    [AddGroupWithOne R] {i j : V} (h : i ≠ j) : G.lapMatrix R i j = -G.adjMatrix R i j := by
  simp [lapMatrix, degMatrix, h]

/-- The trace of the Laplacian is twice the number of edges, by the graph degree-sum identity. -/
theorem trace_lapMatrix_eq_twice_card_edges (R : Type*) [NonAssocRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix R).trace = 2 * (G.edgeFinset.card : R) := by
  rw [lapMatrix, trace_sub, trace_adjMatrix, sub_zero]
  rw [degMatrix, trace_diagonal, ← Nat.cast_sum]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : R)) G.sum_degrees_eq_twice_card_edges

/-- The trace of `(D + bA)²`, for the degree matrix `D` and the adjacency matrix `A`, is
`∑ᵥ dᵥ² + 2b²m`, where `m` is the number of edges. -/
theorem trace_sq_degMatrix_add_smul_adjMatrix (R : Type*) [CommSemiring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : R) :
    ((G.degMatrix R + b • G.adjMatrix R) ^ 2).trace =
      ∑ v, (G.degree v : R) ^ 2 + b ^ 2 * (2 * #G.edgeFinset) := by
  have hd : (G.degMatrix R * G.degMatrix R).trace = ∑ v, (G.degree v : R) ^ 2 := by
    simp [degMatrix, diagonal_mul_diagonal, trace_diagonal, sq]
  have hda : (G.degMatrix R * G.adjMatrix R).trace = 0 := by
    simp only [degMatrix, Matrix.trace, diag_apply, diagonal_mul]
    simp
  have had : (G.adjMatrix R * G.degMatrix R).trace = 0 := (trace_mul_comm _ _).trans hda
  have ha : (G.adjMatrix R * G.adjMatrix R).trace = 2 * #G.edgeFinset := by
    simp only [Matrix.trace, diag_apply, adjMatrix_mul_self_apply_self]
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : R)) G.sum_degrees_eq_twice_card_edges
  simp only [sq, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, trace_add,
    trace_smul, hd, hda, had, ha, smul_eq_mul]
  ring

/-- The Laplacians of a graph and its complement sum to the vertex count times the identity
minus the all-ones matrix. -/
theorem lapMatrix_add_lapMatrix_compl (R : Type*) [AddGroupWithOne R] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.lapMatrix R + Gᶜ.lapMatrix R = (Fintype.card V : Matrix V V R) - Matrix.of 1 := by
  have htop : (G ⊔ Gᶜ).lapMatrix R = (⊤ : SimpleGraph V).lapMatrix R := by
    congr 1
    exact sup_compl_eq_top
  rw [← lapMatrix_sup_of_disjoint R disjoint_compl_right, htop, lapMatrix_top]

/-- The Laplacian of the complement is `nI - J - L`, where `n` is the number of vertices, `J` the
all-ones matrix and `L` the Laplacian of the graph. -/
theorem lapMatrix_compl (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [NonAssocRing R] :
    Gᶜ.lapMatrix R = (Fintype.card V : R) • (1 : Matrix V V R) - Matrix.of (fun _ _ ↦ 1) -
      G.lapMatrix R := by
  rw [eq_sub_iff_add_eq, add_comm, lapMatrix_add_lapMatrix_compl]
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.natCast_apply]

/-- The all-ones vector is orthogonal to the range of the Laplacian: `𝟙 ⬝ᵥ (L *ᵥ y) = 0`. -/
theorem one_dotProduct_mulVec_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*}
    [NonAssocRing R] (y : V → R) : 1 ⬝ᵥ (G.lapMatrix R *ᵥ y) = 0 := by
  -- Exchange the sums; each column of `L` sums to `0` since `L` is symmetric and `L 𝟙 = 0`.
  rw [one_dotProduct]
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  have h := congrFun (G.lapMatrix_mulVec_one_eq_zero (R := R)) z
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at h
  rw [← Finset.sum_mul, Finset.sum_congr rfl fun x _ ↦ (isSymm_lapMatrix R G).apply z x, h,
    zero_mul]

/-- If `L f = θ f` and `f` vanishes at `z`, then `f` sums to `0` over the neighbours of `z`. -/
theorem sum_neighborFinset_eq_zero_of_lapMatrix_mulVec_eq_smul {G : SimpleGraph V}
    [DecidableRel G.Adj] {R : Type*} [NonAssocRing R] {θ : R} {f : V → R}
    (hf : G.lapMatrix R *ᵥ f = θ • f) {z : V} (hz : f z = 0) :
    ∑ u ∈ G.neighborFinset z, f u = 0 := by
  have h := congrFun hf z
  rw [lapMatrix_mulVec_apply', Pi.smul_apply, hz, smul_zero] at h
  simpa [Finset.sum_neg_distrib] using h

variable {W : Type*} [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- An isomorphism carries the degree matrix to the degree matrix. -/
theorem Iso.reindex_degMatrix {R : Type*} [AddMonoidWithOne R] (e : G ≃g H) :
    (G.degMatrix R).reindex e e = H.degMatrix R := by
  have hdeg (i : W) : G.degree ((e : V ≃ W).symm i) = H.degree i :=
    e.symm.degree_eq i
  ext i j
  simp [degMatrix, diagonal_apply, hdeg]

/-- An isomorphism carries the Laplacian to the Laplacian. -/
theorem Iso.reindex_lapMatrix {R : Type*} [AddGroupWithOne R] (e : G ≃g H) :
    (G.lapMatrix R).reindex e e = H.lapMatrix R := by
  rw [lapMatrix, lapMatrix, ← e.reindex_degMatrix, ← e.reindex_adjMatrix R]
  ext i j
  simp

/-- Along an isomorphism `e`, the Laplacian of `H` applied to `v ∘ e.symm` is the Laplacian of `G`
applied to `v`, composed with `e.symm`. -/
theorem Iso.lapMatrix_mulVec_comp_symm {R : Type*} [NonAssocRing R] (e : G ≃g H) (v : V → R) :
    H.lapMatrix R *ᵥ (v ∘ e.symm) = (G.lapMatrix R *ᵥ v) ∘ e.symm := by
  rw [← e.reindex_lapMatrix, reindex_apply, submatrix_mulVec_equiv]
  congr 2
  ext x
  simp

end SimpleGraph
