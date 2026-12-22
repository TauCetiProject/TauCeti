/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Weighted

/-!
# Hoffman's ratio bound

Let `G` be a `d`-regular graph on `n` vertices with smallest adjacency eigenvalue `λₙ`
(`SimpleGraph.smallestEigenvalue`). **Hoffman's ratio bound** says that the independence number
`α` of `G` satisfies `α (d - λₙ) ≤ n (-λₙ)`; for `d ≥ 1` this is `α ≤ n (-λₙ) / (d - λₙ)`, and for
`d = 0` both sides vanish. If an independent set `S` attains the bound, every vertex outside `S`
has exactly `-λₙ` neighbours in `S`.

These are the adjacency-matrix cases of the ratio bound for weighted adjacency matrices with
constant row sums (`SimpleGraph.IsWeightedAdjMatrix.card_mul_le_of_rowSum` and
`SimpleGraph.IsWeightedAdjMatrix.sum_apply_eq_of_card_mul_eq`), with the row sums `d` and the
lower Rayleigh bound `λₙ ‖x‖² ≤ xᵀ A x` (`SimpleGraph.le_dotProduct_mulVec_adjMatrix`). The bound
is stated multiplied out, so that it needs no hypothesis on `d`. Combined with the spectrum of a
strongly regular graph it gives, for instance, the `√q` bound on the independence number of the
Paley graph of order `q`.

## Main statements

* `SimpleGraph.indepNum_mul_le`: Hoffman's ratio bound `α (d - λₙ) ≤ n (-λₙ)`.
* `SimpleGraph.card_neighbor_inter_eq_of_eq`: an independent set attaining the bound meets the
  neighbourhood of every vertex outside it in exactly `-λₙ` vertices.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Theorem 3.5.2, p. 39.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Hoffman's ratio bound.** The independence number `α` of a `d`-regular graph on `n`
vertices with smallest adjacency eigenvalue `λₙ` satisfies `α (d - λₙ) ≤ n (-λₙ)`
(Brouwer–Haemers, Theorem 3.5.2). -/
theorem indepNum_mul_le [Nonempty V] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    (G.indepNum : ℝ) * (d - G.smallestEigenvalue) ≤ Fintype.card V * -G.smallestEigenvalue := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  exact (isWeightedAdjMatrix_adjMatrix G).card_mul_le_of_rowSum hd.sum_adjMatrix_apply
    G.le_dotProduct_mulVec_adjMatrix hs.isIndepSet

/-- **Equality in Hoffman's ratio bound.** If an independent set `S` of a `d`-regular graph on `n`
vertices with smallest adjacency eigenvalue `λₙ` satisfies `|S| (d - λₙ) = n (-λₙ)`, then every
vertex outside `S` has exactly `-λₙ` neighbours in `S` (Brouwer–Haemers, Theorem 3.5.2). -/
theorem card_neighbor_inter_eq_of_eq [Nonempty V] {d : ℕ} (hd : G.IsRegularOfDegree d)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V))
    (heq : (#S : ℝ) * (d - G.smallestEigenvalue) = Fintype.card V * -G.smallestEigenvalue)
    {v : V} (hv : v ∉ S) :
    (#(G.neighborFinset v ∩ S) : ℝ) = -G.smallestEigenvalue := by
  rw [← (isWeightedAdjMatrix_adjMatrix G).sum_apply_eq_of_card_mul_eq hd.sum_adjMatrix_apply
    G.le_dotProduct_mulVec_adjMatrix hS heq hv]
  simp only [adjMatrix_apply, sum_boole, Nat.cast_inj]
  congr 1
  ext u
  simp [and_comm]

end SimpleGraph
