/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Retract

/-!
# Retracts

This module extends `Mathlib.CategoryTheory.Retract` with
`CategoryTheory.Retract.r_comp_i_idempotent`, the ambient idempotence equation of a retract, and
`CategoryTheory.Functor.FullyFaithful.preimageRetract`, the reflection of retracts along a fully
faithful functor.
-/

public section

open CategoryTheory

/-- The projection followed by the inclusion of a `Retract` is idempotent. -/
theorem CategoryTheory.Retract.r_comp_i_idempotent {C : Type*} [Category* C] {X Y : C}
    (e : Retract X Y) : (e.r ≫ e.i) ≫ (e.r ≫ e.i) = e.r ≫ e.i := by
  simp only [Category.assoc, Retract.retract_assoc]

namespace CategoryTheory.Functor.FullyFaithful

/-- A fully faithful functor reflects retracts: if `G.obj X` is a retract of `G.obj Y`, then `X`
is a retract of `Y`, through the preimages of the two morphisms. -/
@[expose, simps]
def preimageRetract {D E : Type*} [Category* D] [Category* E] {G : D ⥤ E}
    (hG : G.FullyFaithful) {X Y : D} (r : Retract (G.obj X) (G.obj Y)) : Retract X Y where
  i := hG.preimage r.i
  r := hG.preimage r.r
  retract := hG.map_injective (by simp)

end CategoryTheory.Functor.FullyFaithful
