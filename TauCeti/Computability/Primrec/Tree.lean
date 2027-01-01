/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Primrec.List
public import TauCeti.SetTheory.Descriptive.WellFoundedTree

/-!
# Primitive-recursive initial segments of sequences

For a primitive-recursive family of sequences `f : α → ℕ → β`, the finite initial segment
`Descriptive.Tree.initialSegment (f a) n` is primitive recursive in `(a, n)`.
-/

public section

namespace Primrec₂

/-- Initial segments `Descriptive.Tree.initialSegment (f a) n` of a primitive-recursive family of
sequences are primitive recursive in `(a, n)`. -/
theorem initialSegment {α β : Type*} [Primcodable α] [Primcodable β] {f : α → ℕ → β}
    (hf : Primrec₂ f) :
    Primrec₂ fun (a : α) (n : ℕ) => Descriptive.Tree.initialSegment (f a) n :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    (hf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂.of_eq fun a n => by
    rw [Descriptive.Tree.initialSegment_def, ← List.map_coe_finRange_eq_range,
      List.map_map, ← List.ofFn_eq_map]
    rfl

end Primrec₂
