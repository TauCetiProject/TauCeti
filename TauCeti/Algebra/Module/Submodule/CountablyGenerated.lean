/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Defs
public import TauCeti.Order.CompactlyGenerated

import Mathlib.RingTheory.Finiteness.Basic

/-!
# Countably generated submodules

In the lattice of submodules, the countably generated elements in the sense of
`TauCeti.IsCountablyGeneratedElement` are exactly the submodules spanned by countable sets
(`Submodule.isCountablyGeneratedElement_iff`).
-/

public section

namespace Submodule

open TauCeti

/-- A submodule is a countably generated element of the lattice of submodules exactly when it is
spanned by a countable set. -/
theorem isCountablyGeneratedElement_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (N : Submodule R M) :
    IsCountablyGeneratedElement N ↔ ∃ s : Set M, s.Countable ∧ span R s = N := by
  rw [TauCeti.isCountablyGeneratedElement_iff]
  constructor
  · rintro ⟨s, hs, hc, rfl⟩
    have := hs.to_subtype
    choose F hF using fun c : s ↦ (fg_iff_compact c.val).2 (hc c.val c.property)
    refine ⟨⋃ c, (F c : Set M), Set.countable_iUnion fun c ↦ (F c).countable_toSet, ?_⟩
    rw [span_iUnion, sSup_eq_iSup']
    exact iSup_congr hF
  · rintro ⟨s, hs, rfl⟩
    rw [span_eq_iSup_of_singleton_spans, ← TauCeti.isCountablyGeneratedElement_iff]
    exact isCountablyGeneratedElement_biSup hs fun x _ ↦
      (singleton_span_isCompactElement x).isCountablyGeneratedElement

end Submodule
