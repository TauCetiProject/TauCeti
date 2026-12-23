/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Krein

/-!
# Cometric association schemes

The cometric condition is the dual of the intersection-number criterion for metric schemes.
It depends on the order of the primitive idempotents.
-/

public section

namespace TauCeti

/-- A scheme is cometric for the given order of its primitive idempotents if multiplication
by the first nontrivial idempotent under the entrywise product raises the index by at most
one and the coefficient at the next index is nonzero (Martin–Tanaka, §4).
When there is only one class both conditions are vacuous. -/
@[expose] def IsCometric {X : Type*} [Fintype X] {d : ℕ} (rel : X → X → Fin (d + 1))
    (E : Fin (d + 1) → Matrix X X ℝ) : Prop :=
  (∀ j k : Fin (d + 1), (j : ℕ) + 1 < k → kreinParam rel E 1 j k = 0) ∧
    ∀ j k : Fin (d + 1), (k : ℕ) = j + 1 → kreinParam rel E 1 j k ≠ 0

end TauCeti
