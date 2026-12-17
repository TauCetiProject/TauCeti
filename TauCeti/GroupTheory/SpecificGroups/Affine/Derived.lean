/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

/-!
# Derived subgroup of the affine group

Every commutator over a commutative ring is a translation. If a multiplier `a` has
`a - 1` invertible, every translation is a commutator of dilation by `a` with
another translation. Thus the derived subgroup is the translation subgroup, in
particular over a field with a nonidentity unit.
-/

public section

namespace TauCeti

open scoped commutatorElement
open SemidirectProduct Multiplicative

/-- If a dilation differs from the identity by a unit, the derived subgroup of the affine
group is its translation subgroup. -/
theorem AffineGroup.commutator_eq_affineTranslationSubgroup_of_isUnit_sub_one {R : Type*}
    [CommRing R] (a : Rˣ) (ha : IsUnit ((a : R) - 1)) :
    commutator (AffineGroup R) = affineTranslationSubgroup R := by
  apply le_antisymm
  · rw [commutator_def, Subgroup.commutator_le]
    intro g _ h _
    rw [commutatorElement_eq_inl, mem_affineTranslationSubgroup_iff, right_inl]
  · obtain ⟨u, hu⟩ := ha
    intro g hg
    obtain ⟨b, rfl⟩ : ∃ b, (inl b : AffineGroup R) = g :=
      ⟨g.left, inl_left_of_right_eq_one ((mem_affineTranslationSubgroup_iff g).mp hg)⟩
    have hprod : ((a : R) - 1) * ((↑u⁻¹ : R) * b.toAdd) = b.toAdd := by
      simp [← hu, ← mul_assoc]
    let x : AffineGroup R := inr a
    let y : AffineGroup R := inl (ofAdd ((↑u⁻¹ : R) * b.toAdd))
    have hc : ⁅x, y⁆ = (inl b : AffineGroup R) := by
      rw [commutatorElement_eq_inl]
      simp only [x, y, right_inl, Units.val_one, sub_self, zero_mul, zero_sub, right_inr,
        left_inl, toAdd_ofAdd, ← neg_mul, neg_sub, hprod, ofAdd_toAdd]
    rw [← hc, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Over a field with a nonidentity unit, the derived subgroup consists of all translations. -/
theorem AffineGroup.commutator_eq_affineTranslationSubgroup {F : Type*}
    [Field F] [Nontrivial Fˣ] :
    commutator (AffineGroup F) = affineTranslationSubgroup F := by
  obtain ⟨a, ha⟩ := exists_ne (1 : Fˣ)
  exact commutator_eq_affineTranslationSubgroup_of_isUnit_sub_one a <|
    isUnit_iff_ne_zero.mpr fun h ↦ ha (Units.ext (sub_eq_zero.mp h))

end TauCeti
