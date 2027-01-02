/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Composition

/-!
# Composition of rational maps over a base

Composing rational maps over a base gives a rational map over that base. Only the first
map needs to be dominant, to ensure that the preimage of the second map's domain is dense.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

variable {X Y Z S : Scheme.{u}} {sX : X ⟶ S} {sY : Y ⟶ S} {sZ : Z ⟶ S}
  [PreirreducibleSpace X] [Nonempty Y]

/-- The composition of relative partial maps is relative. -/
theorem PartialMap.isOver_comp (f : X.PartialMap Y) [IsDominant f.hom]
    (g : Y.PartialMap Z) [f.IsOver sX sY] [g.IsOver sY sZ] : (f.comp g).IsOver sX sZ where
  over := by
    simp only [PartialMap.comp_hom, PartialMap.comp_domain, Category.assoc, g.over sY sZ,
      morphismRestrict_ι_assoc, f.over sX sY, Hom.isoImage_inv_ι_assoc]

/-- The composition of two relative rational maps is relative whenever the first is dominant. -/
theorem RationalMap.isOver_comp_of_isDominant (f : X ⤏ Y) [f.IsDominant]
    (g : Y ⤏ Z) [f.IsOver sX sY] [g.IsOver sY sZ] : (f.comp g).IsOver sX sZ := by
  obtain ⟨F, hF, rfl⟩ := f.exists_partialMap_over sX sY
  obtain ⟨G, hG, rfl⟩ := g.exists_partialMap_over sY sZ
  have : IsDominant F.hom := F.isDominant_toRationalMap_iff.mp inferInstance
  rw [RationalMap.toRationalMap_comp]
  have : (F.comp G).IsOver sX sZ := F.isOver_comp (sY := sY) G
  infer_instance

end AlgebraicGeometry.Scheme
