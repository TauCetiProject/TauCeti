/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Braided.TensorClosure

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
  have h1 (n : ℕ) : μ F (of 1) (of n) ≫ F.map (β_ (of 1 : TLCat R δ) (of n)).hom =
      (β_ (F.obj (of 1)) (F.obj (of n))).hom ≫ μ F (of n) (of 1) := by
    -- `of 0` is the unit and `of (n + 1)` is `of n ⊗ of 1`, by definition
    -- (`TLCat.tensorUnit_eq` and `TLCat.tensorObj_of`).
    induction n with
    | zero => exact Functor.Monoidal.μ_comp_map_braiding_tensorUnit_right_hom F (of 1)
    | succ n ih => exact Functor.Monoidal.μ_comp_map_braiding_tensor_right_hom (Y := of n) ih h
  -- As above, and `Y` is `of Y.as` by structure eta.
  obtain ⟨n⟩ := X
  induction n with
  | zero => exact Functor.Monoidal.μ_comp_map_braiding_tensorUnit_left_hom F Y
  | succ n ih => exact Functor.Monoidal.μ_comp_map_braiding_tensor_left_hom (X := of n) ih (h1 Y.as)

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
