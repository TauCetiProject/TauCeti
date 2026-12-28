/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Op

/-!
# Reversal of the faces of a standard simplex

The isomorphism `SSet.stdSimplex.opIso` reversing the vertices of a standard simplex exchanges
the coface `i` with the coface `i.rev`. This is the case of a coface in
`SSet.stdSimplex.map_comp_opIso_inv`.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.stdSimplex

/-- Reversing the vertices of a standard simplex exchanges the coface `i` with the coface
`i.rev`. -/
@[reassoc]
lemma δ_comp_opIso_inv {n : ℕ} (i : Fin (n + 2)) :
    stdSimplex.{u}.δ i ≫ (stdSimplex.opIso ⦋n + 1⦌).inv =
      (stdSimplex.opIso ⦋n⦌).inv ≫ opFunctor.map (stdSimplex.δ i.rev) := by
  simpa only [CosimplicialObject.δ, SimplexCategory.rev_map_δ] using
    map_comp_opIso_inv.{u} (SimplexCategory.δ i)

end SSet.stdSimplex
