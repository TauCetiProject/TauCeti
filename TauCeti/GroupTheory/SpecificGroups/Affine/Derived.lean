/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Derived subgroup of the affine group

Every commutator over a commutative ring is a translation. If a multiplier `a` has
`a - 1` invertible, every translation is a commutator of dilation by `a` with
another translation. Thus the derived subgroup is the translation subgroup, in
particular over a field with a nonidentity unit, including a prime field of order at least three.

## Main results

* `AffineGroup.commutator_le_affineTranslationSubgroup`: the inclusion over a commutative ring.
* `AffineGroup.commutator_eq_affineTranslationSubgroup_of_isUnit_sub_one`: equality when a unit
  differs from `1` by a unit.
* `AffineGroup.commutator_eq_affineTranslationSubgroup`: equality over a field with a nonidentity
  unit.
* `AffineGroup.commutator_eq_affineTranslationSubgroup_zmod`: equality over a prime field of
  order at least three.
-/

public section

namespace TauCeti

open scoped commutatorElement
open SemidirectProduct Multiplicative

/-- Over any commutative ring, the derived subgroup of the affine group is contained in the
translation subgroup. -/
theorem AffineGroup.commutator_le_affineTranslationSubgroup {R : Type*} [CommRing R] :
    commutator (AffineGroup R) ≤ affineTranslationSubgroup R := by
  rw [commutator_def, Subgroup.commutator_le]
  intro g _ h _
  rw [commutatorElement_eq_inl, mem_affineTranslationSubgroup_iff, right_inl]

/-- If a dilation differs from the identity by a unit, the derived subgroup of the affine
group is its translation subgroup. -/
theorem AffineGroup.commutator_eq_affineTranslationSubgroup_of_isUnit_sub_one {R : Type*}
    [CommRing R] (a : Rˣ) (ha : IsUnit ((a : R) - 1)) :
    commutator (AffineGroup R) = affineTranslationSubgroup R := by
  apply le_antisymm commutator_le_affineTranslationSubgroup
  obtain ⟨u, hu⟩ := ha
  intro g hg
  obtain ⟨b, rfl⟩ : ∃ b, (inl b : AffineGroup R) = g :=
    ⟨g.left, inl_left_of_right_eq_one ((mem_affineTranslationSubgroup_iff g).mp hg)⟩
  have hprod : ((a : R) - 1) * ((↑u⁻¹ : R) * b.toAdd) = b.toAdd := by
    simp [← hu, ← mul_assoc]
  let x : AffineGroup R := inr a
  let y : AffineGroup R := inl (ofAdd ((↑u⁻¹ : R) * b.toAdd))
  have hc : ⁅x, y⁆ = (inl b : AffineGroup R) := by
    rw [commutatorElement_eq_inl]
    congr 1
    apply Multiplicative.toAdd.injective
    simp [x, y]
    linear_combination hprod
  rw [← hc, commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Over a field with a nonidentity unit, the derived subgroup consists of all translations. -/
theorem AffineGroup.commutator_eq_affineTranslationSubgroup {F : Type*}
    [Field F] [Nontrivial Fˣ] :
    commutator (AffineGroup F) = affineTranslationSubgroup F := by
  obtain ⟨a, ha⟩ := exists_ne (1 : Fˣ)
  exact commutator_eq_affineTranslationSubgroup_of_isUnit_sub_one a <|
    isUnit_iff_ne_zero.mpr fun h ↦ ha (Units.ext (sub_eq_zero.mp h))

/-- The derived subgroup of an affine group over a prime field of order at least three consists
of all translations. -/
theorem AffineGroup.commutator_eq_affineTranslationSubgroup_zmod {q : ℕ} [Fact q.Prime]
    (hq : 3 ≤ q) : commutator (AffineGroup (ZMod q)) = affineTranslationSubgroup (ZMod q) := by
  have : Fact (2 < q) := ⟨hq⟩
  have : Nontrivial (ZMod q)ˣ := ⟨⟨-1, 1, fun h ↦ ZMod.neg_one_ne_one
    (by simpa only [Units.val_neg, Units.val_one] using congrArg Units.val h)⟩⟩
  exact commutator_eq_affineTranslationSubgroup

end TauCeti
