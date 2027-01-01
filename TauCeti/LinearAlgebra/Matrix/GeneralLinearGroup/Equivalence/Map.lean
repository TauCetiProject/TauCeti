/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence

/-!
# Relabelling invertible matrices and change of rings

The isomorphism `Equiv.reindexGL` between general linear groups, which relabels rows and columns
along an equivalence of index types, commutes with the maps induced by ring homomorphisms.

## Main results

* `Matrix.GeneralLinearGroup.map_reindexGL`: ring homomorphisms commute with relabelling.
-/

public section

namespace Matrix

variable {R S m n : Type*} [CommRing R] [CommRing S] [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- Applying a ring homomorphism to the entries of an invertible matrix commutes with relabelling
its rows and columns along an equivalence `e`. This is `Matrix.GeneralLinearGroup.reindex_map` for
`Equiv.reindexGL` instead of `Matrix.GeneralLinearGroup.reindex`. -/
@[simp]
theorem GeneralLinearGroup.map_reindexGL (f : R →+* S) (e : m ≃ n) (u : GL m R) :
    map f (e.reindexGL R u) = e.reindexGL S (map f u) := by
  -- the body of `Equiv.reindexGL` is not exposed, so `reindex_map` does not apply
  ext
  simp

end Matrix
