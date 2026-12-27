/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Conjugate transpose and entrywise maps

An additive map `f` commuting with `star`, applied to the entries of a square matrix, commutes with
`A ↦ A + Aᴴ`.

## Main results

* `Matrix.map_add_conjTranspose_self`: `(A + Aᴴ).map f = A.map f + (A.map f)ᴴ`.
-/

public section

namespace Matrix

/-- An additive map `f` commuting with `star`, applied to the entries, takes `A + Aᴴ` to
`A.map f + (A.map f)ᴴ`. -/
theorem map_add_conjTranspose_self {n α β F : Type*} [Add α] [Star α] [Add β] [Star β]
    [FunLike F α β] [AddHomClass F α β] (f : F) (hf : Function.Semiconj f star star)
    (A : Matrix n n α) : (A + Aᴴ).map f = A.map f + (A.map f)ᴴ := by
  rw [Matrix.map_add _ (map_add f), conjTranspose_map f hf]

end Matrix
