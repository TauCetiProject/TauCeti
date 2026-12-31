/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

import TauCeti.Data.Set.Classification

/-!
# One-way preservation of allowed data does not suffice

In `TauCeti.and_iff_exists_transport_eq_smul`, a datum with a transport to an allowed catalogue
entry has to be allowed. The example shows that this cannot be replaced by the condition that
transports preserve allowed data in the forward direction. There are two data, `false` and `true`,
of which only `true` is allowed and in the catalogue, with one transport from each of them to
`true`. The objects are trivial. All other hypotheses hold, but the conclusion fails at `false`.
-/

example :
    let Allowed : Bool → Prop := fun d ↦ d = true
    let W : Bool → Bool → Type := fun _ e ↦ PLift (e = true)
    let catalogue : Unit → Bool := fun _ ↦ true
    (∀ i, Allowed (catalogue i)) ∧ (∀ d, Allowed d → ∃ i, Nonempty (W d (catalogue i))) ∧
      (∀ d e, W d e → Allowed d → Allowed e) ∧
      ¬ (Allowed false ↔ ∃ i, Nonempty (W false (catalogue i))) := by
  refine ⟨fun _ ↦ rfl, fun _ _ ↦ ⟨(), ⟨⟨rfl⟩⟩⟩, fun _ _ w _ ↦ w.down, fun h ↦ ?_⟩
  exact Bool.false_ne_true (h.2 ⟨(), ⟨⟨rfl⟩⟩⟩)
