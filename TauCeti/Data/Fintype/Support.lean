/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Finset.Image

/-!
# Finite supports of functions

Under extension by zero along an embedding of finite types, the finite support is the image of
the original finite support (`Function.Embedding.toFinset_support_extend_zero`).
-/

public section

namespace Function.Embedding

/-- The finite support of a weight function extended by zero is the image of its support. -/
theorem toFinset_support_extend_zero {α β M : Type*} [Fintype α] [Fintype β] [Zero M]
    (f : α ↪ β) (w : α → M) [DecidablePred (· ∈ support w)]
    [DecidablePred (· ∈ support (extend f w 0))] :
    (support (extend f w 0)).toFinset = (support w).toFinset.map f := by
  ext j
  simpa only [Set.mem_toFinset, Finset.mem_map, Set.mem_image, mem_support] using
    Set.ext_iff.mp (support_extend_zero (g := w) f.injective) j

end Function.Embedding
