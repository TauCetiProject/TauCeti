/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.Image

/-!
# Monotone functions on intervals

A function monotone on `[a, b]` maps the part `[t, b]` of the interval to the right of a point `t`
into `[f t, ∞)`, and the part `[a, t]` to the left of `t` into `(-∞, f t]`. This complements
`MonotoneOn.mapsTo_Icc` and `StrictMonoOn.mapsTo_Ico` in `Mathlib.Order.Interval.Set.Image`.

* `MonotoneOn.mapsTo_Icc_Ici`: the part to the right of `t`.
* `MonotoneOn.mapsTo_Icc_Iic`: the part to the left of `t`.
-/

public section

open Set

variable {α β : Type*} [Preorder α] [Preorder β] {f : α → β} {a b t : α}

/-- A function monotone on `[a, b]` maps the part `[t, b]` of the interval to the right of
`t ∈ [a, b]` into `[f t, ∞)`. -/
theorem MonotoneOn.mapsTo_Icc_Ici (h : MonotoneOn f (Icc a b)) (ht : t ∈ Icc a b) :
    MapsTo f (Icc t b) (Ici (f t)) := fun _ hs ↦
  h ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1

/-- A function monotone on `[a, b]` maps the part `[a, t]` of the interval to the left of
`t ∈ [a, b]` into `(-∞, f t]`. -/
theorem MonotoneOn.mapsTo_Icc_Iic (h : MonotoneOn f (Icc a b)) (ht : t ∈ Icc a b) :
    MapsTo f (Icc a t) (Iic (f t)) := fun _ hs ↦
  h ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2
