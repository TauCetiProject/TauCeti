/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Category.MonCat.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import TauCeti.Algebra.Group.Units.Prod
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.MonCat.Limits
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Units of a pullback of monoids

A pair of units with equal images lifts uniquely. For commutative monoids, the image of the product
map on units is the kernel of the quotient map.
-/

public section

universe u

open CategoryTheory Limits

namespace CategoryTheory.IsPullback

/-- In a pullback square of monoids, a pair of units in `B` and `C` with equal images in `D`
lifts to a unique unit of `A` mapping to the given pair. -/
theorem existsUnique_unit {A B C D : MonCat.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {p : B ⟶ D} {q : C ⟶ D} (hp : IsPullback f g p q)
    (x : Bˣ) (y : Cˣ) (hxy : p.hom x.val = q.hom y.val) :
    ∃! r : Aˣ, f.hom r.val = x.val ∧ g.hom r.val = y.val := by
  let F := MonCat.units.{u} ⋙ forget GrpCat
  have H := (F).map_isPullback hp
  -- The composite forgetful functor acts on units by applying the monoid map to their values.
  obtain ⟨r, hr, hs⟩ := Types.exists_of_isPullback H x y (Units.ext hxy)
  refine ⟨r, ⟨congrArg Units.val hr, congrArg Units.val hs⟩, fun s h ↦ ?_⟩
  exact Types.ext_of_isPullback H ((Units.ext h.1).trans hr.symm) ((Units.ext h.2).trans hs.symm)

end CategoryTheory.IsPullback

section Units

variable {A B C D : MonCat.{u}} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}

open MonoidHom

namespace CategoryTheory.IsPullback

/-- The pullback map `Aˣ → Bˣ × Cˣ` is injective. -/
theorem unitsMapProd_injective
    (h : IsPullback f g i j) :
    Function.Injective (unitsMapProd f.hom g.hom) := by
  intro u v hu
  have hf := congrArg (fun p ↦ p.1.val) hu
  have hg := congrArg (fun p ↦ p.2.val) hu
  simp only [unitsMapProd_apply, Units.coe_map] at hf hg
  exact (h.existsUnique_unit (Units.map f.hom u) (Units.map g.hom u)
    (ConcreteCategory.congr_hom h.w u.val)).unique ⟨rfl, rfl⟩ ⟨hf.symm, hg.symm⟩

end CategoryTheory.IsPullback

end Units

section Units

variable {A B C D : CommMonCat.{u}} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}

open MonoidHom

local notation "F" => forget₂ CommMonCat MonCat

/-- Agreement of the two composites on monoid maps makes the unit quotient trivial. -/
theorem CategoryTheory.CommSq.unitsDivHom_unitsMapProd_eq_one
    (h : CommSq f g i j) (u : Aˣ) :
    unitsDivHom i.hom j.hom (unitsMapProd f.hom g.hom u) = 1 := by
  simp only [unitsMapProd_apply, unitsDivHom_apply, div_eq_one]
  exact Units.ext (ConcreteCategory.congr_hom h.w u.val)

namespace CategoryTheory.IsPullback

/-- A pair of units in `B` and `C` descends to `A` if and only if they have equal images in `D`. -/
theorem mem_range_unitsMapProd_iff
    (h : IsPullback f g i j)
    (p : Bˣ × Cˣ) :
    p ∈ Set.range (unitsMapProd f.hom g.hom) ↔
      unitsDivHom i.hom j.hom p = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact h.toCommSq.unitsDivHom_unitsMapProd_eq_one u
  · intro hp
    rw [unitsDivHom_apply, div_eq_one] at hp
    obtain ⟨u, ⟨huX, huY⟩, -⟩ :=
      ((F).map_isPullback h).existsUnique_unit p.1 p.2 (by
        simpa only [CommMonCat.hom_forget₂_map, Units.coe_map] using congrArg Units.val hp)
    simp only [CommMonCat.hom_forget₂_map] at huX huY
    refine ⟨u, ?_⟩
    rw [unitsMapProd_apply]
    exact Prod.ext (Units.ext huX) (Units.ext huY)

/-- The units sequence of a pullback of commutative monoids is exact at the middle term. -/
theorem mulExact_unitsMapProd_unitsDivHom (h : IsPullback f g i j) :
    Function.MulExact (unitsMapProd f.hom g.hom) (unitsDivHom i.hom j.hom) :=
  fun p ↦ (h.mem_range_unitsMapProd_iff p).symm

end CategoryTheory.IsPullback

end Units
