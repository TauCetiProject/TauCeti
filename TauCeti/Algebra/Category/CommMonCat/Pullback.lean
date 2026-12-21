/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Category.MonCat.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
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

/-- Extracting the unique unit of a pullback square of monoids. -/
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

namespace MonoidHom

variable {M N P T : Type*} [Monoid M] [Monoid N] [Monoid P] [CommMonoid T]

/-- The product of two maps on units with a common source. -/
def unitsPullbackProdHom (f : M →* N) (g : M →* P) : Mˣ →* Nˣ × Pˣ :=
  (Units.map f).prod (Units.map g)

@[simp] theorem unitsPullbackProdHom_apply (f : M →* N) (g : M →* P) (u : Mˣ) :
    unitsPullbackProdHom f g u = (Units.map f u, Units.map g u) := (rfl)

/-- The quotient of the images of two units with common commutative target. -/
def unitsDivHom (i : N →* T) (j : P →* T) : Nˣ × Pˣ →* Tˣ :=
  (Units.map i).coprod (Units.map j)⁻¹

@[simp] theorem unitsDivHom_apply (i : N →* T) (j : P →* T) (p : Nˣ × Pˣ) :
    unitsDivHom i j p = Units.map i p.1 / Units.map j p.2 := by
  simp only [unitsDivHom, MonoidHom.coprod_apply, MonoidHom.inv_apply, div_eq_mul_inv]

end MonoidHom

open MonoidHom

namespace CategoryTheory.IsPullback

/-- The pullback map `Aˣ → Bˣ × Cˣ` is injective. -/
theorem unitsPullbackProdHom_injective
    (h : IsPullback f g i j) :
    Function.Injective (unitsPullbackProdHom f.hom g.hom) := by
  intro u v hu
  refine Units.ext (Types.ext_of_isPullback ((forget MonCat.{u}).map_isPullback h) ?_ ?_)
  · simpa only [MonCat.forget_map, TypeCat.ofHom_apply, unitsPullbackProdHom_apply,
      Units.coe_map] using congrArg (fun p ↦ p.1.val) hu
  · simpa only [MonCat.forget_map, TypeCat.ofHom_apply, unitsPullbackProdHom_apply,
      Units.coe_map] using congrArg (fun p ↦ p.2.val) hu

end CategoryTheory.IsPullback

end Units

section Units

variable {A B C D : CommMonCat.{u}} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}

open MonoidHom

local notation "F" => forget₂ CommMonCat MonCat

/-- Agreement of the two composites on monoid maps makes the unit quotient trivial. -/
theorem CategoryTheory.CommSq.unitsDivHom_unitsPullbackProdHom
    (h : CommSq f g i j) (u : Aˣ) :
    unitsDivHom i.hom j.hom (unitsPullbackProdHom f.hom g.hom u) = 1 := by
  simp only [unitsPullbackProdHom_apply, unitsDivHom_apply, div_eq_one]
  exact Units.ext (ConcreteCategory.congr_hom h.w u.val)

namespace CategoryTheory.IsPullback

/-- A pair of units in `B` and `C` descends to `A` if and only if they have equal images in `D`. -/
theorem mem_range_unitsPullbackProdHom_iff
    (h : IsPullback f g i j)
    (p : Bˣ × Cˣ) :
    p ∈ Set.range (unitsPullbackProdHom f.hom g.hom) ↔
      unitsDivHom i.hom j.hom p = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact h.toCommSq.unitsDivHom_unitsPullbackProdHom u
  · intro hp
    rw [unitsDivHom_apply, div_eq_one] at hp
    obtain ⟨u, ⟨huX, huY⟩, -⟩ :=
      ((F).map_isPullback h).existsUnique_unit p.1 p.2 (by
        simpa only [CommMonCat.hom_forget₂_map, Units.coe_map] using congrArg Units.val hp)
    simp only [CommMonCat.hom_forget₂_map] at huX huY
    exact ⟨u, Prod.ext (Units.ext huX) (Units.ext huY)⟩

/-- The units sequence of a pullback of commutative monoids is exact at the middle term. -/
theorem mulExact_unitsPullbackProdHom_unitsDivHom (h : IsPullback f g i j) :
    Function.MulExact (unitsPullbackProdHom f.hom g.hom) (unitsDivHom i.hom j.hom) :=
  fun p ↦ (h.mem_range_unitsPullbackProdHom_iff p).symm

end CategoryTheory.IsPullback

end Units
