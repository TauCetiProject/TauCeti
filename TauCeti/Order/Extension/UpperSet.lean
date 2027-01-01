/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Order.Extension.Linear

/-!
# Linear extensions preserving an upper set

An upper set of a partial order can be made a final segment of a linear extension.
In that extension every element of the complement precedes every element of the upper set.
-/

public section

open TauCeti

/-- Every upper set remains upper in some linear extension on the same type. -/
theorem IsUpperSet.exists_linearOrder_extension {α : Type*} [r : PartialOrder α] {s : Set α}
    (hs : IsUpperSet s) :
    ∃ t : LinearOrder α, r.le ≤ t.le ∧ (letI := t.toLE; IsUpperSet s) := by
  let := Prop.linearOrder
  -- Compare membership first, breaking ties by a linear extension of the original order.
  let f (a : α) := toLex (a ∈ s, linearExtensionEquiv a)
  have hf : Function.Injective f := fun _ _ h ↦
    linearExtensionEquiv.injective (congrArg Prod.snd (toLex.injective h))
  refine ⟨LinearOrder.lift' f hf, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · exact Prod.Lex.toLex_mono (Prod.mk_le_mk.mpr ⟨hs hab, monotone_linearExtensionEquiv hab⟩)
  · exact Prod.Lex.monotone_fst (f a) (f b) hab
