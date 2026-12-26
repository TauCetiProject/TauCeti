/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Trace

/-!
# The characteristic polynomial of an endomorphism in rank one

An endomorphism of a free module of rank one is multiplication by its trace, so its
characteristic polynomial is `X - tr f`.

## Main results

* `LinearMap.charpoly_of_finrank_eq_one`: in rank one, `f.charpoly = X - C (trace f)`.
-/

public section

open Module Polynomial

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- The characteristic polynomial of an endomorphism of a free module of rank one is
`X - tr f`. -/
theorem charpoly_of_finrank_eq_one (h : finrank R M = 1) (f : End R M) :
    f.charpoly = X - C (trace R M f) := by
  nontriviality R
  let b := finBasisOfFinrankEq R M h
  rw [← charpoly_toMatrix f b, trace_eq_matrix_trace R b f, Matrix.charpoly, Matrix.det_fin_one,
    Matrix.charmatrix_apply_eq, Matrix.trace_fin_one]

end LinearMap
