/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.AlmostSplit.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Approximation
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Restricting almost split morphisms by approximation

A right almost split morphism ending in a full subcategory induces a right almost split
morphism there by precomposition with a right approximation of its source. Dually, use a
left approximation of the target for a left almost split morphism. Only the indicated
approximation is needed. The composite need not be minimal.

## References

* M. Auslander and S. O. Smalø, *Almost split sequences in subcategories*, Journal of
  Algebra 69 (1981), 426–454, §2.
-/

public section

open CategoryTheory

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C]

variable {P : ObjectProperty C} {X Y : P.FullSubcategory} {E : C}

/-- Precomposing a right almost split morphism with a right approximation gives a right
almost split morphism in the full subcategory. -/
theorem IsRightAlmostSplit.of_isRightApproximation {g : E ⟶ Y.obj} (hg : IsRightAlmostSplit g)
    {a : X.obj ⟶ E} (ha : P.IsRightApproximation a) :
    IsRightAlmostSplit (ObjectProperty.homMk (X := X) (Y := Y) (a ≫ g)) := by
  rw [isRightAlmostSplit_iff]
  refine ⟨fun h ↦ ?_, fun Z f hf ↦ ?_⟩
  · have : IsSplitEpi (a ≫ g) := (P.ι.isSplitEpi_iff _).2 h
    exact hg.not_isSplitEpi (isSplitEpi_of_isSplitEpi_comp a g)
  · obtain ⟨b, hb⟩ := hg.factors Z.obj f.hom (mt (P.ι.isSplitEpi_iff f).1 hf)
    obtain ⟨c, hc⟩ := ha.factors Z.property b
    exact ⟨ObjectProperty.homMk c, P.hom_ext ((Category.assoc c a g).symm.trans
      (by rw [hc, hb]))⟩

/-- Postcomposing a left almost split morphism with a left approximation gives a left
almost split morphism in the full subcategory. -/
theorem IsLeftAlmostSplit.of_isLeftApproximation {g : X.obj ⟶ E} (hg : IsLeftAlmostSplit g)
    {a : E ⟶ Y.obj} (ha : P.IsLeftApproximation a) :
    IsLeftAlmostSplit (ObjectProperty.homMk (X := X) (Y := Y) (g ≫ a)) := by
  rw [isLeftAlmostSplit_iff]
  refine ⟨fun h ↦ ?_, fun Z f hf ↦ ?_⟩
  · have : IsSplitMono (g ≫ a) := (P.ι.isSplitMono_iff _).2 h
    exact hg.not_isSplitMono (isSplitMono_of_isSplitMono_comp g a)
  · obtain ⟨b, hb⟩ := hg.factors Z.obj f.hom (mt (P.ι.isSplitMono_iff f).1 hf)
    obtain ⟨c, hc⟩ := ha.factors Z.property b
    exact ⟨ObjectProperty.homMk c, P.hom_ext ((Category.assoc g a c).trans
      (by rw [hc, hb]))⟩

end TauCeti
