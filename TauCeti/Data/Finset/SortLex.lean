/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort

/-!
# Enumerating a finset in lexicographic order

For a type `α` whose lexicographic synonym `Lex α` is linearly ordered, such as functions
`Fin N → ℕ` or finitely supported functions `σ →₀ ℕ` over a linearly ordered `σ`, a finset
`s : Finset α` is enumerated by `Fin s.card` in increasing lexicographic order:
`Finset.lexEquivOfFin s`. It is `Finset.orderIsoOfFin` applied to the image of `s` in `Lex α`,
followed by `ofLex`, and it is increasing for the lexicographic order
(`Finset.strictMono_lexEquivOfFin`).
-/

public section

namespace Finset

variable {α : Type*} [LinearOrder (Lex α)]

/-- The increasing enumeration of a finset `s` in the lexicographic order of `Lex α`
(`Finset.strictMono_lexEquivOfFin`). -/
noncomputable def lexEquivOfFin (s : Finset α) : Fin s.card ≃ s :=
  ((s.map toLex.toEmbedding).orderIsoOfFin (card_map _)).toEquiv.trans
    (Equiv.subtypeEquiv ofLex fun x ↦ by simp)

/-- The lexicographic enumeration of a finset is increasing for the lexicographic order. -/
theorem strictMono_lexEquivOfFin (s : Finset α) :
    StrictMono fun i ↦ toLex (s.lexEquivOfFin i : α) :=
  -- The enumeration is `orderIsoOfFin` followed by `ofLex`, and `toLex ∘ ofLex` is the identity
  -- by definition, so the order isomorphism's monotonicity is the claim.
  ((s.map toLex.toEmbedding).orderIsoOfFin (card_map _)).strictMono

end Finset
