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
are given only up to equality. The triangle identities are proof fields. Conjugate pairs
with identified endpoints are determined by their left components. We also record
the left and right components of equality 2-cells `eqToHom` in `Bicategory.Adj`.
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

/-- Conjugate pairs with identified source and target adjunctions are determined by
heterogeneous equality of their left components. -/
theorem hom₂_hext {a b : Adj B} {f g f' g' : a ⟶ b}
    (hf : f = f') (hg : g = g') {α : f ⟶ g} {β : f' ⟶ g'}
    (hl : HEq α.τl β.τl) : HEq α β := by
  subst hf hg
  exact heq_of_eq (hom₂_ext (eq_of_heq hl))

/-- The left component of an equality 2-cell in `Adj B` is the equality 2-cell on left
adjoints. -/
@[simp]
theorem eqToHom_τl {x y : Adj B} {f g : x ⟶ y} (e : f = g) :
    (eqToHom e).τl = eqToHom (congrArg Adj.Hom.l e) := by
  subst e
  rfl

/-- The right component of an equality 2-cell in `Adj B` is the opposite equality 2-cell on
right adjoints. -/
@[simp]
theorem eqToHom_τr {x y : Adj B} {f g : x ⟶ y} (e : f = g) :
    (eqToHom e).τr = eqToHom (congrArg Adj.Hom.r e.symm) := by
  subst e
  rfl

end CategoryTheory.Bicategory.Adj
