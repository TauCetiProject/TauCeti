/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Order.Group.End

/-!
# Relation automorphisms as permutations

Mathlib makes the relation automorphisms `r ≃r r` a group, with multiplication given by
composition. This file records that forgetting to the underlying permutation, `RelIso.toEquiv`,
preserves the identity (`RelIso.toEquiv_one`) and multiplication (`RelIso.toEquiv_mul`). Together
with `RelIso.toEquiv_injective`, this turns an identity between the underlying permutations into
an identity between the automorphisms.
-/

public section

namespace RelIso

variable {α : Type*} {r : α → α → Prop}

/-- The permutation underlying the identity automorphism is the identity permutation. -/
@[simp]
theorem toEquiv_one : (1 : r ≃r r).toEquiv = (1 : Equiv.Perm α) :=
  rfl

/-- The permutation underlying a product of automorphisms is the product of their permutations. -/
@[simp]
theorem toEquiv_mul (e₁ e₂ : r ≃r r) :
    (e₁ * e₂).toEquiv = (e₁.toEquiv * e₂.toEquiv : Equiv.Perm α) :=
  rfl

end RelIso
