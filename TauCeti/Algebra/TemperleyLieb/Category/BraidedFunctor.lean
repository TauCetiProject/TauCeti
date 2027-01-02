/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.Algebra.TemperleyLieb.Category.Monoidal
import TauCeti.Algebra.TemperleyLieb.Category.TensorPow
import TauCeti.CategoryTheory.Monoidal.Braided.Generators

/-!
# Braided functors out of the Temperley–Lieb category

Let `F` be a strong monoidal functor from the Temperley–Lieb category `TauCeti.TLCat R δ`, with any
braiding, to a braided category. If `F` sends the braiding of one strand with itself to the braiding
of the image of one strand with itself, then `F` is braided.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace TauCeti.TLCat

universe w v u

variable {R : Type w} [CommRing R] {δ : R} [BraidedCategory (TLCat R δ)] {D : Type u}
  [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] {F : TLCat R δ ⥤ D} [F.Monoidal]

/-- **A strong monoidal functor from the Temperley–Lieb category respects the braiding** if it does
so for one strand with itself. -/
@[reassoc]
theorem μ_comp_map_braiding_hom (h : μ F (of 1) (of 1) ≫ F.map (β_ (of 1 : TLCat R δ) (of 1)).hom =
      (β_ (F.obj (of 1)) (F.obj (of 1))).hom ≫ μ F (of 1) (of 1)) (X Y : TLCat R δ) :
    μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X := by
  obtain ⟨_, ⟨r⟩⟩ := exists_retract_projectObj X
  obtain ⟨_, ⟨s⟩⟩ := exists_retract_projectObj Y
  exact Functor.Monoidal.μ_comp_map_braiding_hom_of_retract_projectObj (fun _ _ ↦ h) r s

/-- A strong monoidal functor from the Temperley–Lieb category which respects the braiding of one
strand with itself is braided. -/
@[expose, instance_reducible]
def braidedOfOne (h : μ F (of 1) (of 1) ≫ F.map (β_ (of 1 : TLCat R δ) (of 1)).hom =
      (β_ (F.obj (of 1)) (F.obj (of 1))).hom ≫ μ F (of 1) (of 1)) : F.Braided where
  toMonoidal := inferInstance
  braided X Y := μ_comp_map_braiding_hom h X Y

/-- The monoidal structure of `braidedOfOne` is the given one. -/
@[simp]
theorem braidedOfOne_toMonoidal
    (h : μ F (of 1) (of 1) ≫ F.map (β_ (of 1 : TLCat R δ) (of 1)).hom =
      (β_ (F.obj (of 1)) (F.obj (of 1))).hom ≫ μ F (of 1) (of 1)) :
    (braidedOfOne h).toMonoidal = ‹F.Monoidal› :=
  (rfl)

end TauCeti.TLCat
