/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Logic.Small.Basic

/-!
# Smallness of embedding types

The type of embeddings `α ↪ β` injects into `α → β`, or directly into functions via `DFunLike.coe`,
so it is `w`-small whenever both `α` and `β` are `w`-small.

## Main results

* `TauCeti.small_embedding`: the instance `Small.{w} (α ↪ β)` for `w`-small types `α` and `β`.
-/

public section

universe w u v

namespace TauCeti

/-- If `α` and `β` are `w`-small, so is the type of embeddings `α ↪ β`. -/
instance small_embedding {α : Type u} {β : Type v} [Small.{w} α] [Small.{w} β] :
    Small.{w} (α ↪ β) :=
  small_of_injective DFunLike.coe_injective

end TauCeti
