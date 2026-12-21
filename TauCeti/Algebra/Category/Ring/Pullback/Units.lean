/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import TauCeti.Algebra.Category.MonCat.Pullback
import Mathlib.Algebra.Category.Ring.Adjunctions
import Mathlib.Algebra.Category.MonCat.Limits
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Units in pullbacks of commutative rings

A pair of compatible units lifts uniquely. The product map is therefore injective
and its image is the kernel of the quotient of the two restriction maps.
-/

public section

universe u

open CategoryTheory MonoidHom

namespace CategoryTheory.IsPullback

variable {A B C D : CommRingCat.{u}} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}

/-- Compatible units lift uniquely through a pullback of commutative rings. -/
theorem existsUnique_unit_of_commRingCat (h : IsPullback f g i j)
    (x : Bˣ) (y : Cˣ) (hxy : i.hom x.val = j.hom y.val) :
    ∃! r : Aˣ, f.hom r.val = x.val ∧ g.hom r.val = y.val := by
  let F := forget₂ CommRingCat CommMonCat ⋙ forget₂ CommMonCat MonCat
  have H := (F.map_isPullback h).existsUnique_unit x y
  simp only [F, Functor.comp_map, CommMonCat.hom_forget₂_map, CommRingCat.commMon_forget₂_map,
    ConcreteCategory.hom_ofHom] at H
  exact H hxy

/-- A unit of a pullback ring is determined by its two images. -/
theorem unitsMapProd_injective_of_commRingCat (h : IsPullback f g i j) :
    Function.Injective (unitsMapProd f.hom.toMonoidHom g.hom.toMonoidHom) := by
  let F := forget₂ CommRingCat CommMonCat ⋙ forget₂ CommMonCat MonCat
  simpa only [F, Functor.comp_map, CommMonCat.hom_forget₂_map,
    CommRingCat.commMon_forget₂_map, ConcreteCategory.hom_ofHom, RingHom.toMonoidHom_eq_coe] using
    (F.map_isPullback h).unitsMapProd_injective

/-- The two units come from the pullback ring precisely when their images agree. -/
theorem mem_range_unitsMapProd_iff_of_commRingCat (h : IsPullback f g i j) (p : Bˣ × Cˣ) :
    p ∈ Set.range (unitsMapProd f.hom.toMonoidHom g.hom.toMonoidHom) ↔
      unitsDivHom i.hom.toMonoidHom j.hom.toMonoidHom p = 1 := by
  simpa only [CommRingCat.commMon_forget₂_map, ConcreteCategory.hom_ofHom,
    RingHom.toMonoidHom_eq_coe] using
    ((forget₂ CommRingCat CommMonCat).map_isPullback h).mem_range_unitsMapProd_iff p

end CategoryTheory.IsPullback
