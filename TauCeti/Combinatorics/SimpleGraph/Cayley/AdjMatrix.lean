/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Cayley
import TauCeti.Combinatorics.SimpleGraph.Cayley.Basic

/-!
# Adjacency matrices of Cayley graphs

For a symmetric connection set avoiding the identity, the adjacency matrix is the group
matrix of its indicator function.

## Main results

* `TauCeti.adjMatrix_mulCayley`: the adjacency matrix of the Cayley graph of `S` has the entry `1`
  at `(x, y)` when `x⁻¹ * y ∈ S` and `0` otherwise.
* `TauCeti.adjMatrix_addCayley`: the additive formula tests `-x + y ∈ S`.
-/

public section

open SimpleGraph
open scoped Pointwise

namespace TauCeti

variable {Γ : Type*} [Group Γ] {S : Set Γ} [DecidablePred (· ∈ S)]

/-- For a symmetric `S` avoiding `1`, the adjacency matrix of the Cayley graph is the group matrix
of the indicator function of `S`. -/
@[to_additive (dont_translate := R) /-- For a symmetric `S` avoiding `0`, the additive Cayley graph
has adjacency matrix entry `1` at `(x, y)` when `-x + y ∈ S`, and `0` otherwise. -/]
theorem adjMatrix_mulCayley (R : Type*) [Zero R] [One R]
    [DecidableRel (mulCayley S).Adj] (hS : S⁻¹ = S) (h1 : (1 : Γ) ∉ S) :
    (mulCayley S).adjMatrix R = .of fun x y ↦ if x⁻¹ * y ∈ S then 1 else 0 := by
  ext x y
  simp [adjMatrix_apply, mulCayley_adj_iff_of_inv_eq hS h1]

end TauCeti
