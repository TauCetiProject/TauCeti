/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Basic

/-!
# Order structure of binary products

For the componentwise order on `α × β`, `Prod.exists_le_le_iff` says that two pairs have a common
lower bound exactly when their first components do and their second components do.
-/

public section

/-- Two pairs have a common lower bound exactly when their first components do and their second
components do. -/
theorem Prod.exists_le_le_iff {α β : Type*} [LE α] [LE β] {x y : α × β} :
    (∃ r, r ≤ x ∧ r ≤ y) ↔ (∃ p, p ≤ x.1 ∧ p ≤ y.1) ∧ ∃ q, q ≤ x.2 ∧ q ≤ y.2 :=
  ⟨fun ⟨r, hrx, hry⟩ ↦ ⟨⟨r.1, hrx.1, hry.1⟩, r.2, hrx.2, hry.2⟩,
    fun ⟨⟨p, hpx, hpy⟩, q, hqx, hqy⟩ ↦ ⟨(p, q), ⟨hpx, hqx⟩, ⟨hpy, hqy⟩⟩⟩
