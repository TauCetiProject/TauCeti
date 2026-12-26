/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Minimal
public import TauCeti.CategoryTheory.AlmostSplit.Approximation
import TauCeti.CategoryTheory.ObjectProperty.Retract

/-!
# Minimal almost split morphisms in subcategories of finitely generated modules

Given an ambient right almost split map and a right approximation of its source, remove
redundant summands from their composite inside a retract-closed full subcategory. The
finite-length assumption concerns only the approximating module. The dual construction
starts with a left almost split map.

The resulting maps are independent of both choices up to isomorphism over the target or
under the source by `TauCeti.IsRightAlmostSplit.exists_iso_of_minimal` and
`TauCeti.IsLeftAlmostSplit.exists_iso_of_minimal`.

## References

* M. Auslander and S. O. Smalø, *Almost split sequences in subcategories*, Journal of
  Algebra 69 (1981), 426–454, §2.
-/

public section

namespace FGModuleCat

open CategoryTheory TauCeti

universe u v

variable {A : Type u} [Ring A] {P : ObjectProperty (FGModuleCat.{v} A)}
  [P.IsStableUnderRetracts] {X Y : P.FullSubcategory} {E : FGModuleCat.{v} A}

/-- A right approximation followed by a right almost split morphism restricts to a
minimal right almost split morphism on a summand of the approximating module. The
original composite factors through this restriction in the full subcategory. -/
theorem exists_isRightAlmostSplit_isRightMinimal_of_isRightApproximation
    {g : E ⟶ Y.obj} (hg : IsRightAlmostSplit g) {a : X.obj ⟶ E}
    (ha : P.IsRightApproximation a) (hX : IsFiniteLength A X.obj.obj) :
    let f : X ⟶ Y := ObjectProperty.homMk (a ≫ g)
    ∃ (Z : P.FullSubcategory) (s : Retract Z X),
      s.r ≫ s.i ≫ f = f ∧ IsRightAlmostSplit (s.i ≫ f) ∧ IsRightMinimal (s.i ≫ f) := by
  intro f
  obtain ⟨Z, r, hr, hm⟩ := exists_retract_right_minimal f.hom hX
  let s := P.liftRetract (X := X) r (P.prop_of_retract r X.property)
  have hs : s.r ≫ s.i ≫ f = f := P.hom_ext (by simpa [s] using hr)
  have hf : IsRightAlmostSplit f := hg.of_isRightApproximation ha
  exact ⟨_, s, hs, hf.retract_i_comp s hs, P.ι.isRightMinimal_of_map _
    (by simpa [s] using hm)⟩

/-- A left almost split morphism followed by a left approximation corestricts to a
minimal left almost split morphism on a summand of the approximating module. The
original composite factors through this corestriction in the full subcategory. -/
theorem exists_isLeftAlmostSplit_isLeftMinimal_of_isLeftApproximation
    {g : X.obj ⟶ E} (hg : IsLeftAlmostSplit g) {a : E ⟶ Y.obj}
    (ha : P.IsLeftApproximation a) (hY : IsFiniteLength A Y.obj.obj) :
    let f : X ⟶ Y := ObjectProperty.homMk (g ≫ a)
    ∃ (Z : P.FullSubcategory) (s : Retract Z Y),
      f ≫ s.r ≫ s.i = f ∧ IsLeftAlmostSplit (f ≫ s.r) ∧ IsLeftMinimal (f ≫ s.r) := by
  intro f
  obtain ⟨Z, r, hr, hm⟩ := exists_retract_left_minimal f.hom hY
  let s := P.liftRetract (X := Y) r (P.prop_of_retract r Y.property)
  have hs : f ≫ s.r ≫ s.i = f := P.hom_ext (by simpa [s] using hr)
  have hf : IsLeftAlmostSplit f := hg.of_isLeftApproximation ha
  exact ⟨_, s, hs, hf.comp_retract_r s hs, P.ι.isLeftMinimal_of_map _
    (by simpa [s] using hm)⟩

end FGModuleCat
