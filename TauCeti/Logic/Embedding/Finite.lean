/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# Extending embeddings from finite types

* `Function.Embedding.exists_trans_eq_of_nonempty_embedding` extends an embedding of a finite type
  along another embedding whenever the latter codomain embeds into the former.
-/

public section

namespace Function.Embedding

/-- If `M` is finite and `P` embeds into `N`, an embedding `f : M ↪ N` extends
along an embedding `g : M ↪ P`. -/
theorem exists_trans_eq_of_nonempty_embedding {M N P : Type*} [Finite M] (f : M ↪ N) (g : M ↪ P)
    (h : Nonempty (P ↪ N)) : ∃ k : P ↪ N, g.trans k = f := by
  obtain ⟨k⟩ := h
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (k ∘ g) f
    (k.injective.comp g.injective) f.injective
  exact ⟨k.trans σ.toEmbedding, Function.Embedding.ext hσ⟩

end Function.Embedding
