/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.CategoryTheory.HomCongr

/-!
# Arrows in a groupoid

In a groupoid, an arrow `f : a ⟶ b` identifies the arrows `a ⟶ b` with the automorphisms of `b`,
by composing with the inverse of `f`. So every hom-set of a groupoid is empty or in bijection with
an automorphism group of its target.

Two parallel arrows `a` and `b` give the loop `a ≫ b⁻¹` in the endomorphism group of their source,
and exchanging the arrows inverts the loop.

## Main results

* `CategoryTheory.Groupoid.natCard_hom_eq_natCard_aut`: if there is an arrow `a ⟶ b`, there are
  as many arrows `a ⟶ b` as automorphisms of `b`.
* `CategoryTheory.Groupoid.finite_hom`: in a groupoid whose automorphism groups are finite, every
  hom-set is finite.
* `CategoryTheory.Groupoid.inv_endOf_comp_inv`: the inverse of the loop `a ≫ b⁻¹` is `b ≫ a⁻¹`.
-/

public section

namespace CategoryTheory.Groupoid

variable {D : Type*} [Groupoid D]

/-- In a groupoid, an arrow `f : a ⟶ b` puts the arrows `a ⟶ b` in bijection with the
automorphisms of `b`, so they have the same cardinality. -/
theorem natCard_hom_eq_natCard_aut {a b : D} (f : a ⟶ b) : Nat.card (a ⟶ b) = Nat.card (Aut b) :=
  Nat.card_congr ((Aut.isoEquiv.trans (isoEquivHom b b)).trans
    ((asIso f).homCongr (.refl b)).symm).symm

/-- In a groupoid whose automorphism groups are finite, every hom-set is finite: it is empty or
in bijection with the automorphisms of its target. -/
instance finite_hom [∀ y : D, Finite (Aut y)] (a b : D) : Finite (a ⟶ b) := by
  rcases isEmpty_or_nonempty (a ⟶ b) with h | ⟨⟨f⟩⟩
  · infer_instance
  · exact Nat.finite_of_card_ne_zero (by rw [natCard_hom_eq_natCard_aut f]; exact Nat.card_pos.ne')

/-- For parallel arrows `a` and `b` of a groupoid, the loop along `b` and back along `a` is the
inverse of the loop along `a` and back along `b`. -/
theorem inv_endOf_comp_inv {x y : D} (a b : x ⟶ y) :
    (End.of (a ≫ Groupoid.inv b))⁻¹ = End.of (b ≫ Groupoid.inv a) :=
  inv_eq_of_mul_eq_one_left (End.ext (by simp))

end CategoryTheory.Groupoid
