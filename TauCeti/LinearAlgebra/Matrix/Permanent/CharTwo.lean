/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
import TauCeti.LinearAlgebra.Matrix.LeibnizPart
public import Mathlib.Algebra.CharP.Two

/-!
# Determinants in characteristic two

In characteristic two all permutation signs act trivially, so the determinant equals the
permanent. This allows unsigned counting arguments to use determinant identities.
-/

public section

namespace Matrix

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] [CharP R 2]

/-- The determinant equals the permanent in characteristic two. -/
theorem det_eq_permanent_of_charTwo (A : Matrix V V R) : A.det = A.permanent := by
  rw [← leibnizPart_one_sub_leibnizPart_neg_one,
    ← leibnizPart_one_add_leibnizPart_neg_one, CharTwo.sub_eq_add]

end Matrix
