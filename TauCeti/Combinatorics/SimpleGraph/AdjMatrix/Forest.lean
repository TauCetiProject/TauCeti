/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Analysis.Matrix.MulVecNorm
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.ComponentRoot
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Adjacency eigenvalues of forests of bounded degree

If every vertex of a finite forest has degree at most `d` and `d ≥ 2`, every eigenvalue `μ` of its
adjacency matrix, over any normed field, satisfies `‖μ‖ ≤ 2 √(d - 1)`
(`SimpleGraph.IsAcyclic.norm_le_of_adjMatrix_mulVec_eq_smul`). The bound `2 √(d - 1)` is the
spectral radius of the infinite `d`-regular tree, which every finite forest of maximum degree `d`
embeds into. Through the path tree, this bound on trees is what bounds the roots of the matching
polynomial of an arbitrary graph of maximum degree `d`.

The hypothesis `d ≥ 2` cannot be dropped: a single edge has maximum degree `1` and eigenvalues
`±1`, while `2 √(1 - 1) = 0`.

The proof chooses a root in each component and weights a vertex at distance `h` from its root by
`(√(d - 1))⁻¹ ^ h`. A vertex has at most one neighbour closer to its root, weighted `√(d - 1)` times
its own weight, and its other neighbours are weighted `(√(d - 1))⁻¹` times it, so the adjacency
matrix maps the weight vector to at most `2 √(d - 1)` times itself. The Collatz–Wielandt bound
`Matrix.le_of_smul_le_mulVec` then bounds every eigenvalue. Written with the diagonal matrix of
weights, this is Gershgorin's theorem for the conjugated matrix `D A D⁻¹`.

## References

* D. A. Spielman, *Spectral Graph Theory*, Lecture 26, *Matching polynomials of graphs* (2018),
  Lemma 26.2.1 and Theorem 26.2.2.
* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families I: bipartite Ramanujan graphs
  of all degrees*, Ann. of Math. 182 (2015), Theorem 3.2.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- For `d ≥ 2`, the weight ratio `√(d - 1)` is positive. -/
private theorem sqrt_sub_one_pos {d : ℕ} (hd : 2 ≤ d) : 0 < √((d : ℝ) - 1) :=
  Real.sqrt_pos.2 <| sub_pos.2 <| by exact_mod_cast hd

/-- For `s = √(d - 1)` with `d ≥ 2`, if `p ≤ 1` and `p + q ≤ d` then `p s + q s⁻¹ ≤ 2 s`: this is
`p (d - 1) + q ≤ 2 (d - 1)` after multiplying by `s`. -/
private theorem add_mul_sqrt_inv_le {d p q : ℕ} (hd : 2 ≤ d) (hp : p ≤ 1) (hpq : p + q ≤ d) :
    p * √((d : ℝ) - 1) + q * (√((d : ℝ) - 1))⁻¹ ≤ 2 * √((d : ℝ) - 1) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp' : (p : ℝ) ≤ 1 := by exact_mod_cast hp
  have hpq' : (p : ℝ) + q ≤ d := by exact_mod_cast hpq
  have hs : 0 < √((d : ℝ) - 1) := sqrt_sub_one_pos hd
  have hs2 : √((d : ℝ) - 1) ^ 2 = d - 1 := Real.sq_sqrt (by linarith)
  rw [← sub_nonneg]
  have key : 0 ≤ 2 * (d - 1) - p * (d - 1) - (q : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hp') (sub_nonneg.2 hd')]
  have : 2 * √((d : ℝ) - 1) - (p * √((d : ℝ) - 1) + q * (√((d : ℝ) - 1))⁻¹) =
      (2 * (d - 1) - p * (d - 1) - q) / √((d : ℝ) - 1) := by
    have hinv : √((d : ℝ) - 1) * (√((d : ℝ) - 1))⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    rw [eq_div_iff hs.ne']
    linear_combination (2 - (p : ℝ)) * hs2 - (q : ℝ) * hinv
  rw [this]
  exact div_nonneg key hs.le

/-- In a forest whose degrees are at most `d`, with `d ≥ 2`, weight each vertex by
`(√(d - 1))⁻¹ ^ h`, where `h` is its distance to the root of its component. The adjacency matrix
maps this weight vector to at most `2 √(d - 1)` times itself. -/
private theorem IsAcyclic.adjMatrix_mulVec_weight_le (hG : G.IsAcyclic) {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d) :
    G.adjMatrix ℝ *ᵥ (fun v ↦ (√((d : ℝ) - 1))⁻¹ ^ G.dist (G.componentRoot v) v) ≤
      (2 * √((d : ℝ) - 1)) • fun v ↦ (√((d : ℝ) - 1))⁻¹ ^ G.dist (G.componentRoot v) v := by
  intro v
  set s := √((d : ℝ) - 1)
  set r := G.componentRoot v
  have hs : 0 < s := sqrt_sub_one_pos hd
  have hreach : G.Reachable r v := G.reachable_componentRoot v
  have hroot {w : V} (hvw : G.Adj v w) : G.componentRoot w = r :=
    ((G.componentRoot_eq_componentRoot_iff).2 hvw.reachable).symm
  -- Each neighbour is one step closer to the root or one step farther from it.
  have hstep {w : V} (hvw : G.Adj v w) :
      G.dist r v = G.dist r w + 1 ∨ G.dist r w = G.dist r v + 1 :=
    hG.dist_eq_dist_add_one_of_adj_of_reachable r hvw hreach
  set P := {w ∈ G.neighborFinset v | G.dist r w < G.dist r v}
  set C := {w ∈ G.neighborFinset v | ¬G.dist r w < G.dist r v}
  have hP (w : V) (hw : w ∈ P) : s⁻¹ ^ G.dist (G.componentRoot w) w =
      s * s⁻¹ ^ G.dist r v := by
    obtain ⟨hvw, hlt⟩ := by simpa [P] using hw
    rw [hroot hvw, (hstep hvw).resolve_right (by omega), pow_succ]
    field_simp
  have hC (w : V) (hw : w ∈ C) : s⁻¹ ^ G.dist (G.componentRoot w) w =
      s⁻¹ * s⁻¹ ^ G.dist r v := by
    obtain ⟨hvw, hle⟩ := by simpa [C] using hw
    rw [hroot hvw, (hstep hvw).resolve_left (by omega), pow_succ']
  -- At most one neighbour is closer to the root: none if `v` is the root, and its parent if not.
  have hP1 : #P ≤ 1 := by
    refine card_le_one.2 fun a ha b hb ↦ ?_
    simp only [P, mem_filter, mem_neighborFinset] at ha hb
    by_cases hvr : v = r
    · simp [← hvr] at ha
    · exact (hG.existsUnique_adj_dist_lt hreach hvr).unique ha hb
  have hcard : #P + #C = G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact card_filter_add_card_filter_not _
  rw [adjMatrix_mulVec_apply, ← sum_filter_add_sum_filter_not _
    (fun w ↦ G.dist r w < G.dist r v), sum_congr rfl hP, sum_congr rfl hC]
  simp only [sum_const, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
  calc _ = (#P * s + #C * s⁻¹) * s⁻¹ ^ G.dist r v := by ring
    _ ≤ 2 * s * s⁻¹ ^ G.dist r v := mul_le_mul_of_nonneg_right
        (add_mul_sqrt_inv_le hd hP1 (hcard.trans_le (hdeg v))) (by positivity)

/-- **The eigenvalue bound for forests.** If every vertex of a finite forest has degree at most
`d` and `d ≥ 2`, every eigenvalue `μ` of its adjacency matrix over a normed field satisfies
`‖μ‖ ≤ 2 √(d - 1)`. -/
theorem IsAcyclic.norm_le_of_adjMatrix_mulVec_eq_smul {𝕜 : Type*} [NormedField 𝕜]
    (hG : G.IsAcyclic) {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) {μ : 𝕜} {z : V → 𝕜}
    (hz : z ≠ 0) (hAz : G.adjMatrix 𝕜 *ᵥ z = μ • z) : ‖μ‖ ≤ 2 * √((d : ℝ) - 1) := by
  have hs : 0 < √((d : ℝ) - 1) := sqrt_sub_one_pos hd
  refine le_of_smul_le_mulVec adjMatrix_apply_nonneg (fun v ↦ by positivity)
    (hG.adjMatrix_mulVec_weight_le hd hdeg) (fun _ ↦ norm_nonneg _)
    (fun h ↦ hz (funext fun v ↦ norm_eq_zero.1 (congrFun h v)))
    (norm_smul_le_mulVec_norm_of_norm_le (fun v w ↦ ?_) hAz)
  by_cases hvw : G.Adj v w <;> simp [hvw]

end SimpleGraph
