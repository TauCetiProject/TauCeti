/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Cofinal

/-!
# Coinitial sets

A set `s` in a preorder is coinitial when every element lies above some member of `s`. This file
supplies the order-dual counterpart of Mathlib's `IsCofinal.univ`.

## Main results

* `IsCoinitial.univ`: the whole preorder is coinitial in itself.
-/

public section

open Set

variable {α : Type*} [Preorder α]

/-- The whole preorder is coinitial in itself. -/
@[simp]
theorem IsCoinitial.univ : IsCoinitial (@univ α) :=
  fun a ↦ ⟨a, ⟨⟩, le_rfl⟩
