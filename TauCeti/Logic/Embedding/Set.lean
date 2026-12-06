/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Embedding.Set

/-!
# Ranges of composite embeddings

The range of the composite embedding `g.trans f` is the image under `f` of the range of `g`.

## Main statements

* `Function.Embedding.range_trans`: `Set.range (g.trans f) = f '' Set.range g`.
-/

public section

namespace Function.Embedding

/-- The range of a composite embedding `g.trans f` is the image under `f` of the range of `g`. -/
theorem range_trans {α β γ : Type*} (g : α ↪ β) (f : β ↪ γ) :
    Set.range (g.trans f) = f '' Set.range g := by
  rw [coe_trans, Set.range_comp]

end Function.Embedding
