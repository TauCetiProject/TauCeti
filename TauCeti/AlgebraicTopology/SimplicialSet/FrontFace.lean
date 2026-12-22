/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import TauCeti.AlgebraicTopology.SimplexCategory.RestrictFront

/-!
# Front faces of simplices

The front face `0, …, j` of an `n`-simplex `x` of a simplicial set `X` is its image under
`SimplexCategory.subinterval 0 j : ⦋j⦌ ⟶ ⦋n⦌`. This file gives the action of the simplicial
operators on front faces, from the identities in the simplex category.

## Main results

* `SSet.map_subinterval_self`: the front face of full dimension is the simplex.
* `SSet.map_subinterval_eq_δ_last`: the front face of codimension one is the last face.
* `SSet.map_subinterval_map_subinterval`: a front face of a front face is a front face.
* `SSet.map_restrictFront_map_subinterval`: the front faces of the reindexing of a simplex.
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet

variable (X : SSet.{u})

/-- The front face of full dimension of a simplex is the simplex. -/
lemma map_subinterval_self {n : ℕ} (x : X _⦋n⦌) :
    X.map (SimplexCategory.subinterval 0 n (Nat.zero_add n).le).op x = x := by
  rw [TauCeti.SimplexCategory.subinterval_zero_eq_id, op_id, Functor.map_id_apply]

/-- The front face of codimension one of a simplex is its last face. -/
lemma map_subinterval_eq_δ_last {n : ℕ} (x : X _⦋n + 1⦌) :
    X.map (SimplexCategory.subinterval 0 n ((Nat.zero_add n).trans_le n.le_succ)).op x =
      X.δ (Fin.last (n + 1)) x := by
  rw [← TauCeti.SimplexCategory.δ_last_comp_subinterval (j := 0) (Nat.zero_add _).le,
    TauCeti.SimplexCategory.subinterval_zero_eq_id, Category.comp_id]
  rfl

/-- A front face of a front face is a front face. -/
lemma map_subinterval_map_subinterval {i j n : ℕ} (h : 0 + i ≤ j) (h' : 0 + j ≤ n) (x : X _⦋n⦌) :
    X.map (SimplexCategory.subinterval 0 i h).op (X.map (SimplexCategory.subinterval 0 j h').op x) =
      X.map (SimplexCategory.subinterval 0 i (by omega)).op x := by
  rw [← Functor.map_comp_apply, ← op_comp,
    TauCeti.SimplexCategory.subinterval_comp_subinterval 0 i 0 0 h h' rfl]

/-- The front face at `j` of the reindexing of a simplex along `f` is the reindexing of the front
face at `f j`. -/
lemma map_restrictFront_map_subinterval {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (m + 1)) (x : X _⦋n⦌) :
    X.map (SimplexCategory.restrictFront f j).op (X.map (SimplexCategory.subinterval 0
      (f.toOrderHom j) ((Nat.zero_add _).trans_le (f.toOrderHom j).is_le)).op x) =
      X.map (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)).op
        (X.map f.op x) := by
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
    SimplexCategory.restrictFront_comp_subinterval]

end SSet
