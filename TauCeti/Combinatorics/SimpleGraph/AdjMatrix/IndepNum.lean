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
# Spectral bounds on the independence number

**Cvetković's inertia bound** says that the independence number `α` of a finite simple graph `G`
is at most the number of nonnegative adjacency eigenvalues of `G`, and at most the number of
nonpositive ones, counted with multiplicity. It needs no hypothesis on `G`; on the empty vertex
type all three numbers are `0`. Zero eigenvalues must be counted: the star `K_(1,4)` has
eigenvalues `2, 0, 0, 0, -2` and `α = 4`, so both bounds are attained there, while it has only
one positive eigenvalue. This is the adjacency-matrix case of the weighted inertia bound
`SimpleGraph.IsWeightedAdjMatrix.indepNum_le`, read off the sorted list
`SimpleGraph.adjEigenvalues`.

Let `G` be a `d`-regular graph on `n` vertices with smallest adjacency eigenvalue `λₙ`
(`SimpleGraph.smallestEigenvalue`). **Hoffman's ratio bound** says that the independence number
`α` of `G` satisfies `α (d - λₙ) ≤ n (-λₙ)`; for `d ≥ 1` this is `α ≤ n (-λₙ) / (d - λₙ)`, and for
`d = 0` both sides vanish. If an independent set `S` attains the bound, then `n 𝟙_S - |S| 𝟙` is an
eigenvector for `λₙ` (or zero), and every vertex outside `S` has exactly `-λₙ` neighbours in `S`.

These are the adjacency-matrix cases of the ratio bound for weighted adjacency matrices with
constant row sums (`SimpleGraph.IsWeightedAdjMatrix.card_mul_le_of_rowSum`,
`SimpleGraph.IsWeightedAdjMatrix.mulVec_eq_smul_of_card_mul_eq` and
`SimpleGraph.IsWeightedAdjMatrix.sum_apply_eq_of_card_mul_eq`), with the row sums `d` and the
lower Rayleigh bound `λₙ ‖x‖² ≤ xᵀ A x` (`SimpleGraph.le_dotProduct_mulVec_adjMatrix`). The bound
is stated multiplied out, so that it needs no hypothesis on `d`. Combined with the spectrum of a
strongly regular graph it gives, for instance, the `√q` bound on the independence number of the
Paley graph of order `q`.

## Main statements

* `SimpleGraph.indepNum_le_card_nonneg`, `SimpleGraph.indepNum_le_card_nonpos`: Cvetković's inertia
  bound `α ≤ #{i | 0 ≤ λᵢ}` and `α ≤ #{i | λᵢ ≤ 0}`.
* `SimpleGraph.indepNum_mul_le`: Hoffman's ratio bound `α (d - λₙ) ≤ n (-λₙ)`.
* `SimpleGraph.adjMatrix_mulVec_eq_smallestEigenvalue_smul_of_eq`: an independent set `S` attaining
  the bound gives the eigenvector `n 𝟙_S - |S| 𝟙` for `λₙ`.
* `SimpleGraph.card_neighbor_inter_eq_of_eq`: an independent set attaining the bound meets the
  neighbourhood of every vertex outside it in exactly `-λₙ` vertices.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Theorems 3.5.1 and 3.5.2, p. 39.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- **Cvetković's inertia bound**, nonnegative half. The independence number of `G` is at most
the number of nonnegative adjacency eigenvalues of `G`, counted with multiplicity
(Brouwer–Haemers, Theorem 3.5.1). -/
theorem indepNum_le_card_nonneg : G.indepNum ≤ #{i | 0 ≤ G.adjEigenvalues i} := by
  simpa only [adjEigenvalues_def] using (isWeightedAdjMatrix_adjMatrix G).indepNum_le.1

variable (G) in
/-- **Cvetković's inertia bound**, nonpositive half. The independence number of `G` is at most
the number of nonpositive adjacency eigenvalues of `G`, counted with multiplicity
(Brouwer–Haemers, Theorem 3.5.1). -/
theorem indepNum_le_card_nonpos : G.indepNum ≤ #{i | G.adjEigenvalues i ≤ 0} := by
  simpa only [adjEigenvalues_def] using (isWeightedAdjMatrix_adjMatrix G).indepNum_le.2

/-- **Hoffman's ratio bound.** The independence number `α` of a `d`-regular graph on `n`
vertices with smallest adjacency eigenvalue `λₙ` satisfies `α (d - λₙ) ≤ n (-λₙ)`
(Brouwer–Haemers, Theorem 3.5.2). -/
theorem indepNum_mul_le [Nonempty V] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    (G.indepNum : ℝ) * (d - G.smallestEigenvalue) ≤ Fintype.card V * -G.smallestEigenvalue := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  exact (isWeightedAdjMatrix_adjMatrix G).card_mul_le_of_rowSum hd.sum_adjMatrix_apply
    G.le_dotProduct_mulVec_adjMatrix hs.isIndepSet

/-- **Eigenvector of an independent set attaining Hoffman's ratio bound.** If an independent set `S`
of a `d`-regular graph on `n` vertices with smallest adjacency eigenvalue `λₙ` satisfies
`|S| (d - λₙ) = n (-λₙ)`, then `n 𝟙_S - |S| 𝟙` is an eigenvector of the adjacency matrix for `λₙ`,
or zero. -/
theorem adjMatrix_mulVec_eq_smallestEigenvalue_smul_of_eq [Nonempty V] {d : ℕ}
    (hd : G.IsRegularOfDegree d) {S : Finset V} (hS : G.IsIndepSet (S : Set V))
    (heq : (#S : ℝ) * (d - G.smallestEigenvalue) = Fintype.card V * -G.smallestEigenvalue) :
    G.adjMatrix ℝ *ᵥ ((Fintype.card V : ℝ) • (S : Set V).indicator 1 - (#S : ℝ) • 1) =
      G.smallestEigenvalue •
        ((Fintype.card V : ℝ) • (S : Set V).indicator 1 - (#S : ℝ) • 1) :=
  (isWeightedAdjMatrix_adjMatrix G).mulVec_eq_smul_of_card_mul_eq hd.sum_adjMatrix_apply
    G.le_dotProduct_mulVec_adjMatrix hS heq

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
