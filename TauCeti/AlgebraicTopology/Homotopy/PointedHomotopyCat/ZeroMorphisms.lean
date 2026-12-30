/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat

/-!
# Zero morphisms in the pointed homotopy category

The constant map to the target basepoint is the zero morphism of based spaces.
Its pointed homotopy class is the zero morphism in the pointed homotopy category.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.BasedTopologicalSpace

instance : HasZeroMorphisms BasedTopologicalSpace.{u} where
  zero X Y := ⟨⟨.const X.carrier Y.basepoint, rfl⟩⟩
  comp_zero f _ := Hom.ext (by rw [comp_eq_hom_comp, Hom.toContinuousMap_comp]; rfl)
  zero_comp _ := fun f ↦ Hom.ext (ContinuousMap.ext fun x ↦ by
    rw [comp_eq_hom_comp, Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
    exact f.map_basepoint)

@[simp]
theorem zero_toContinuousMap (X Y : BasedTopologicalSpace.{u}) :
    (0 : X ⟶ Y).toContinuousMap = .const X.carrier Y.basepoint := (rfl)

@[simp]
theorem zero_apply {X Y : BasedTopologicalSpace.{u}} (x : X.carrier) :
    DFunLike.coe (F := Hom X Y) (0 : X ⟶ Y) x = Y.basepoint := (rfl)

end TauCeti.BasedTopologicalSpace

namespace TauCeti.PointedHomotopyCat

instance : HasZeroMorphisms PointedHomotopyCat.{u} where
  zero X Y := ⟨quotient.map (0 : X.as ⟶ Y.as)⟩
  comp_zero := by
    rintro ⟨X⟩ ⟨Y⟩ f ⟨Z⟩
    obtain ⟨f, rfl⟩ := quotient.map_surjective f
    -- The zero fields of the instance under construction are classes of based zero maps.
    change quotient.map f ≫ quotient.map (0 : Y ⟶ Z) = quotient.map (0 : X ⟶ Z)
    rw [← quotient.map_comp, comp_zero]
  zero_comp := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩ f
    obtain ⟨f, rfl⟩ := quotient.map_surjective f
    -- Here the zero fields again reduce to the displayed representatives.
    change quotient.map (0 : X ⟶ Y) ≫ quotient.map f = quotient.map (0 : X ⟶ Z)
    rw [← quotient.map_comp, zero_comp]

instance : quotient.{u}.PreservesZeroMorphisms where
  map_zero _ _ := (rfl)

end TauCeti.PointedHomotopyCat
