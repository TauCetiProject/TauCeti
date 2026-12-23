/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Orthogonality of stalks and vanishing of positive Ext

For two objects of an abelian category, vanishing of all positive Ext groups
is equivalent to orthogonality of their stalks in all nonzero degrees.
In particular, this orthogonality holds for a projective source.
-/

public section

namespace CategoryTheory.Abelian

open DerivedCategory

universe u v w w'

/-- The stalk of `X` has no nonzero maps to nonzero shifts of the stalk of `Y`
exactly when all positive extensions of `X` by `Y` vanish. -/
theorem subsingleton_singleFunctor_shift_iff {C : Type u} [Category.{v} C] [Abelian C]
    [HasExt.{w} C] [HasDerivedCategory.{w'} C] (X Y : C) :
    (∀ n : ℤ, n ≠ 0 → Subsingleton ((singleFunctor C 0).obj X ⟶
      ((singleFunctor C 0).obj Y)⟦n⟧)) ↔
    ∀ i : ℕ, Subsingleton (Ext.{w} X Y (i + 1)) := by
  have cmp (i : ℕ) := (Ext.homEquiv.{w', w} (X := X) (Y := Y) (n := i + 1)).subsingleton_congr
  constructor
  · intro h i
    exact (cmp i).mpr (h ((i + 1 : ℕ) : ℤ) (by lia))
  · intro h n hn
    obtain hneg | hpos := lt_or_ge n 0
    · have := TStructure.t.isGE_shift ((singleFunctor C 0).obj Y) 0 n (-n)
      exact ⟨fun f g ↦ (TStructure.t.zero f 0 (-n)).trans (TStructure.t.zero g 0 (-n)).symm⟩
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by lia)
      exact (cmp i).mp (h i)

/-- A projective stalk in degree zero has no nonzero maps to a nonzero shift of
any stalk in degree zero. -/
theorem subsingleton_singleFunctor_shift_of_projective {C : Type u} [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{w'} C] (P Y : C) [Projective P] (i : ℤ) (hi : i ≠ 0) :
    Subsingleton ((singleFunctor C 0).obj P ⟶ ((singleFunctor C 0).obj Y)⟦i⟧) :=
  have := hasExt_of_hasDerivedCategory C
  (subsingleton_singleFunctor_shift_iff P Y).mpr (Ext.subsingleton_of_projective P Y) i hi

end CategoryTheory.Abelian
