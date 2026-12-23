/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sigma.Basic
import Mathlib.Basic.Unique

/-!
# Subsingleton dependent sums

When every fibre is a subsingleton, the first projection is injective. Hence a
subsingleton index type makes the entire dependent sum a subsingleton.
-/

public section

namespace TauCeti

/-- A dependent sum of subsingletons over a subsingleton is a subsingleton. -/
instance {α : Type*} {β : α → Type*} [Subsingleton α] [∀ a, Subsingleton (β a)] :
    Subsingleton (Σ a, β a) :=
  Sigma.fst_injective.subsingleton

end TauCeti
