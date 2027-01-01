/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.CategoryTheory.HomCongr

/-!
# Arrows in a groupoid

In a groupoid, an arrow `f : a ⟶ b` identifies the arrows `a ⟶ b` with the automorphisms of `b`,
by composing with the inverse of `f`. So every hom-set of a groupoid is empty or in bijection with
an automorphism group of its target.

Two parallel arrows `a` and `b` give the loop `a ≫ b⁻¹` in the endomorphism group of their source,
and exchanging the arrows inverts the loop.

A class of arrows of a groupoid which contains the identities and is closed under composition and
inverses is a groupoid with the same objects.

## Main results

* `CategoryTheory.Groupoid.natCard_hom_eq_natCard_aut`: if there is an arrow `a ⟶ b`, there are
  as many arrows `a ⟶ b` as automorphisms of `b`.
* `CategoryTheory.Groupoid.finite_hom`: in a groupoid whose automorphism groups are finite, every
  hom-set is finite.
* `CategoryTheory.Groupoid.inv_endOf_comp_inv`: the inverse of the loop `a ≫ b⁻¹` is `b ≫ a⁻¹`.
* `CategoryTheory.Groupoid.autMulEquivEnd`: in a groupoid, automorphisms and endomorphisms agree.
* `CategoryTheory.MorphismProperty.StableUnderInverse.isGroupoid_wideSubcategory`: a wide
  subcategory of a groupoid which is closed under inverses is a groupoid.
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

section IsGroupoid

variable {C : Type*} [Category* C] [IsGroupoid C]

/-- In a groupoid every endomorphism is an automorphism. -/
noncomputable def autMulEquivEnd (x : C) : Aut x ≃* End x :=
  .ofBijective Aut.toEnd
    ⟨fun _ _ h ↦ Aut.ext (Iso.ext (congrArg End.asHom h)), fun f ↦ ⟨.of (asIso f.asHom), rfl⟩⟩

@[simp]
theorem autMulEquivEnd_apply {x : C} (e : Aut x) : autMulEquivEnd x e = .of e.asIso.hom :=
  (rfl)

@[simp]
theorem autMulEquivEnd_symm_apply_hom {x : C} (f : End x) :
    ((autMulEquivEnd x).symm f).asIso.hom = f.asHom :=
  congrArg End.asHom ((autMulEquivEnd x).apply_symm_apply f)

end IsGroupoid

end CategoryTheory.Groupoid

/-- A wide subcategory of a groupoid whose arrows are closed under inverses is a groupoid. -/
theorem CategoryTheory.MorphismProperty.StableUnderInverse.isGroupoid_wideSubcategory
    {C : Type*} [Category* C] [IsGroupoid C] {P : MorphismProperty C} [P.IsMultiplicative]
    (hP : P.StableUnderInverse) : IsGroupoid (WideSubcategory P) where
  all_isIso f := (WideSubcategory.isoMk (asIso f.hom) f.property
    (hP (asIso f.hom) f.property)).isIso_hom
