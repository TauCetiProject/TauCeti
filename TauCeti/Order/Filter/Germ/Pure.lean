/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Germ.Basic

/-!
# Germs at a point

Along the principal filter `pure j`, a germ is determined by the value of a representative at
`j`, so every germ is constant (`Filter.Germ.const_pure_surjective`).
-/

public section

/-- Every germ at the pure filter at `j` is the constant germ at the value of its representative
at `j`. -/
theorem Filter.Germ.const_pure_surjective {ι M : Type*} (j : ι) :
    Function.Surjective (Filter.Germ.const : M → Filter.Germ (pure j) M) := by
  intro g
  induction g using Quotient.inductionOn with
  | _ f =>
    exact ⟨f j, Filter.Germ.coe_eq.mpr (Filter.eventually_pure.mpr rfl)⟩
