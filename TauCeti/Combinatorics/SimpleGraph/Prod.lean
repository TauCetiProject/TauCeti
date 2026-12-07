/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Decidable adjacency in the box product

Mathlib's box product `G □ H` (`SimpleGraph.boxProd`) comes without a `DecidableRel` instance for
its adjacency. This file provides one, so that adjacency matrices, degrees and counts of common
neighbours of a box product of finite graphs, such as the lattice graph `K_m □ K_m`, can be
formed.
-/

public section

namespace SimpleGraph

variable {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β)

/-- Adjacency in `G □ H` is decidable when adjacency and equality are decidable in both
factors. -/
instance instDecidableRelBoxProd [DecidableEq α] [DecidableEq β] [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    DecidableRel (G □ H).Adj :=
  fun _ _ ↦ decidable_of_iff' _ boxProd_adj

end SimpleGraph
