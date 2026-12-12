/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Membership in symmetric sets

For a set closed under negation, negating an element preserves membership in both directions.
-/

public section

namespace Set

variable {M : Type*}

/-- In a symmetric set, `-x` lies in the set exactly when `x` does. -/
theorem neg_mem_iff_of_forall_neg_mem [InvolutiveNeg M] {s : Set M} (hneg : ∀ x ∈ s, -x ∈ s)
    {x : M} : -x ∈ s ↔ x ∈ s :=
  ⟨fun h ↦ neg_neg x ▸ hneg _ h, hneg x⟩

end Set
