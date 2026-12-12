/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Tournament.Basic
public import TauCeti.Combinatorics.Digraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.RowCol
import TauCeti.Combinatorics.Digraph.Tournament.MinorConvolution
import TauCeti.LinearAlgebra.Matrix.Minor.Cycle

/-!
# The single-cycle sum of a tournament

For the dominance matrix `A` of a nonempty finite tournament, replace each column in turn
by ones, expand over transitive permutations, and sum the resulting weights. The result is
one in characteristic two. Complementary principal minors evaluate the sum, while toggling
an orbit cancels every permutation with several cycles.

The surviving terms are the cyclic orders with one arc omitted. This is the single-cycle
part of J. W. Moon, *Topics on Tournaments* (1968), proof of Theorem 14, pp. 28–31.
-/

public section

open Finset Matrix Equiv

namespace Digraph.IsTournament

variable {V R : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [CommRing R] [CharP R 2] {T : Digraph V} [DecidableRel T.Adj]

open Classical in
/-- The column-replacement sum over transitive permutations of a tournament's dominance
matrix is one in characteristic two. The identity on a singleton contributes one. -/
theorem sum_sum_isCycleOn_univ_prod_updateCol_eq_one (hT : T.IsTournament) :
    (∑ k, ∑ σ : Perm V with σ.IsCycleOn Set.univ,
      ∏ x, ((T.adjMatrix R).updateCol k (fun _ => 1)) (σ x) x) = 1 := by
  classical
  let v : V := Classical.choice inferInstance
  calc
    _ = ∑ k, ∑ s : Finset V with v ∈ s,
        ((T.adjMatrix R).updateCol k (fun _ => 1)).principalMinor s *
          ((T.adjMatrix R).updateCol k (fun _ => 1)).principalMinor sᶜ := by
      exact sum_congr rfl fun k _ =>
        (sum_filter_mem_principalMinor_mul_compl_eq_sum_isCycleOn_univ _ v).symm
    _ = 1 := hT.sum_sum_principalMinor_updateCol_mul_compl_eq_one v

end Digraph.IsTournament
