/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Symmetrizable

/-!
# Indices with equal symmetrizer

If the entries `a i j` and `a j i` of a symmetrizable generalized Cartan matrix are equal and not
zero, then `d i = d j`. An example is a pair of indices of type `A₂`, with `a i j = a j i = -1`.

## Main results

* `TauCeti.SymmetrizableDatum.symmetrizer_eq_of_cartan_eq`: the equality `d i = d j`.
-/

public section

namespace TauCeti.SymmetrizableDatum

variable {I : Type*} (A : SymmetrizableDatum I)

/-- If `a i j = a j i ≠ 0`, then `d i = d j`. -/
theorem symmetrizer_eq_of_cartan_eq {i j : I} (h : A.cartan i j = A.cartan j i)
    (h0 : A.cartan i j ≠ 0) : A.symmetrizer i = A.symmetrizer j := by
  have hs := A.symmetrizes i j
  rw [← h] at hs
  exact_mod_cast mul_right_cancel₀ h0 hs

end TauCeti.SymmetrizableDatum
