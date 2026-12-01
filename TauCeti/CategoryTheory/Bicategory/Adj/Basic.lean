/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj

/-!
# Extensionality for specified adjunction arrows

An arrow of `Bicategory.Adj` retains both adjoints and its specified unit and counit.
Equality of all four pieces therefore determines the arrow, even when the adjoints
are given only up to equality. The triangle identities are proof fields.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory.Adj

variable {B : Type u} [Bicategory.{w, v} B]

/-- Specified adjunctions are determined by both adjoints and their unit and counit. -/
@[ext]
theorem Hom.ext {a b : B} {f g : Hom a b}
    (hl : f.l = g.l) (hr : f.r = g.r)
    (hu : f.adj.unit ≍ g.adj.unit) (hc : f.adj.counit ≍ g.adj.counit) : f = g := by
  cases f with | mk f =>
    cases g with | mk g =>
      cases hl
      cases hr
      congr 1
      exact Adjunction.ext (eq_of_heq hu) (eq_of_heq hc)

end CategoryTheory.Bicategory.Adj
