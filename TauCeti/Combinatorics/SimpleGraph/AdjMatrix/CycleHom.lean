/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.WalkFrom

/-!
# Homomorphisms of cycles and powers of the adjacency matrix

A homomorphism from the cycle `cycleGraph k` to a graph `G` is a closed walk of length `k` in `G`,
recorded by its sequence of vertices. For `k ≥ 2` the closed walks of length `k` are counted by
the trace of the `k`-th power of the adjacency matrix, and hence by the sum of the `k`-th powers
of the adjacency eigenvalues.

## Main results

* `SimpleGraph.forall_cycleGraph_adj_imp_iff`: a map `ψ : Fin (n + 2) → V` maps the edges of the
  cycle to edges of `G` exactly when `ψ 0, ψ 1, …, ψ (n + 1), ψ 0` is a closed walk.
* `SimpleGraph.card_hom_cycleGraph_eq_trace_adjMatrix_pow`: for `k ≥ 2`, the number of
  homomorphisms `cycleGraph k →g G` is the trace of `A ^ k`.
* `SimpleGraph.card_hom_cycleGraph_eq_sum_pow`: for `k ≥ 2`, it is `∑ᵢ λᵢ ^ k`, the sum of the
  `k`-th powers of the adjacency eigenvalues.

The bound `k ≥ 2` is needed: `cycleGraph 1` is one vertex without edges, with `n` homomorphisms
into a graph on `n` vertices, while the trace of `A` is `0`.

## References

* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, Remark 3.1.18, p. 98.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A map `ψ : Fin (n + 2) → V` maps the edges of the cycle `cycleGraph (n + 2)` to edges of `G`
exactly when `ψ 0, ψ 1, …, ψ (n + 1), ψ 0` is a closed walk in `G`. -/
theorem forall_cycleGraph_adj_imp_iff {n : ℕ} {ψ : Fin (n + 2) → V} :
    (∀ a b, (cycleGraph (n + 2)).Adj a b → G.Adj (ψ a) (ψ b)) ↔
      (∀ i : Fin (n + 1), G.Adj (ψ i.castSucc) (ψ i.succ)) ∧
        G.Adj (ψ (Fin.last (n + 1))) (ψ 0) := by
  refine ⟨fun h ↦ ⟨fun i ↦ h _ _ (cycleGraph_adj.2 (Or.inr ?_)),
    h _ _ (cycleGraph_adj.2 (Or.inr ?_))⟩, fun ⟨h, hl⟩ a b hab ↦ ?_⟩
  · rw [← Fin.coeSucc_eq_succ, add_sub_cancel_left]
  · rw [← Fin.last_add_one, add_sub_cancel_left]
  -- every `x` is adjacent to `x + 1` along `ψ`
  have hstep (x : Fin (n + 2)) : G.Adj (ψ x) (ψ (x + 1)) := by
    induction x using Fin.lastCases with
    | last => rwa [Fin.last_add_one]
    | cast i => rw [Fin.coeSucc_eq_succ]; exact h i
  rcases cycleGraph_adj.1 hab with hab | hab
  · rw [sub_eq_iff_eq_add'] at hab
    rw [hab]
    exact (hstep b).symm
  · rw [sub_eq_iff_eq_add'] at hab
    rw [hab]
    exact hstep a

variable [Fintype V] [DecidableEq V] (G) [DecidableRel G.Adj]

/-- For `k ≥ 2`, the number of homomorphisms from the `k`-cycle to `G`, that is of closed walks
of length `k` in `G`, is the trace of the `k`-th power of the adjacency matrix, over any
semiring. -/
theorem card_hom_cycleGraph_eq_trace_adjMatrix_pow {k : ℕ} (hk : 2 ≤ k) (α : Type*)
    [Semiring α] : (Nat.card (cycleGraph k →g G) : α) = (G.adjMatrix α ^ k).trace := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hcast (v : V) : (G.adjMatrix α ^ (n + 2)) v v = ((G.adjMatrix ℕ ^ (n + 2)) v v : α) := by
    rw [adjMatrix_pow_apply_eq_card_walk, adjMatrix_pow_apply_eq_card_walk, Nat.cast_id]
  simp only [Matrix.trace, Matrix.diag_apply, hcast]
  rw [← Nat.cast_sum]
  congr 1
  rw [card_hom_eq_card_adjPreservingMaps, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.subtypeEquivRight fun ψ ↦ forall_cycleGraph_adj_imp_iff),
    Fintype.card_subtype, card_filter]
  simp_rw [pow_succ (G.adjMatrix ℕ) (n + 1), Matrix.mul_apply,
    ← card_isWalkFrom_eq_adjMatrix_pow_apply, Fintype.card_subtype, card_filter, adjMatrix_apply,
    sum_mul, ite_mul, one_mul, zero_mul, isWalkFrom_iff, ite_and]
  -- sum out the last vertex `u` and then the first vertex `v` of the walk
  calc _ = ∑ s : Fin (n + 2) → V, ∑ v, if s 0 = v then
        (if ∀ i : Fin (n + 1), G.Adj (s i.castSucc) (s i.succ) then
          if G.Adj (s (Fin.last (n + 1))) v then 1 else 0 else 0) else 0 := by
        refine sum_congr rfl fun s _ ↦ ?_
        rw [Fintype.sum_ite_eq]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun v _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun s _ ↦ ?_
        split_ifs <;> simp [*]

/-- **The trace formula.** For `k ≥ 2`, the number of homomorphisms from the `k`-cycle to `G`,
that is of closed walks of length `k` in `G`, is the sum `∑ᵢ λᵢ ^ k` of the `k`-th powers of the
adjacency eigenvalues. -/
theorem card_hom_cycleGraph_eq_sum_pow {k : ℕ} (hk : 2 ≤ k) :
    (Nat.card (cycleGraph k →g G) : ℝ) = ∑ i, G.adjEigenvalues i ^ k := by
  rw [card_hom_cycleGraph_eq_trace_adjMatrix_pow G hk ℝ, adjEigenvalues_def,
    (G.isHermitian_adjMatrix ℝ).sum_eigenvalues₀_pow_eq_re_trace_pow, RCLike.re_to_real]

end SimpleGraph
