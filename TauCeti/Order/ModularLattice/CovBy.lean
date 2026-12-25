/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Cover
public import Mathlib.Order.ModularLattice

/-!
# Covering pairs in modular lattices

## Main results

* `CovBy.inf_sup_eq`: in a modular lattice, if `a ⋖ b`, `x ≤ b`, `c ≤ x`, and `¬c ≤ a`, then
  `x ⊓ a ⊔ c = x`.
-/

public section

/-- In a modular lattice, if `b` covers `a`, then every `x ≤ b` is the supremum of `x ⊓ a` and any
`c ≤ x` that is not below `a`.

Generalized from `New.inf_sup_span_singleton_of_covBy` in
`grh/src/Lib/General/Combinatorics.lean` of [grh-lean](https://github.com/lsernau/grh-lean) at
revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC), which treats subspaces. -/
theorem CovBy.inf_sup_eq {α : Type*} [Lattice α] [IsModularLattice α] {a b c x : α}
    (hab : a ⋖ b) (hxb : x ≤ b) (hcx : c ≤ x) (hca : ¬c ≤ a) : x ⊓ a ⊔ c = x := by
  have hlt : a < a ⊔ c := left_lt_sup.mpr hca
  have hsup : a ⊔ c = b :=
    (hab.eq_or_eq hlt.le (sup_le hab.le (hcx.trans hxb))).resolve_left hlt.ne'
  rw [inf_sup_assoc_of_le _ hcx, hsup, inf_of_le_left hxb]
