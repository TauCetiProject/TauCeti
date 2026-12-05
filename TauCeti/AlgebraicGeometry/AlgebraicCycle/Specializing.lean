/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Basic
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.Topology.KrullDimension.Basic

/-!
# Composition of cycle pushforwards along specializing maps

A specializing map lifts specialization chains, so the dimension of a point closure can
only decrease. Thus a composite preserves that dimension precisely when both stages do.
This gives functoriality of the height-weighted cycle pushforward along proper morphisms
even when the schemes have no common base field.
-/

public section

open CategoryTheory Order

namespace AlgebraicGeometry.AlgebraicCycle

/-- Height-weighted pushforwards compose along quasi-compact specializing morphisms. -/
lemma map_height_comp_of_specializingMap {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [QuasiCompact f] [QuasiCompact g] (hf : SpecializingMap f) (hg : SpecializingMap g)
    {R : Type*} [Semiring R] (c : AlgebraicCycle X R) :
    map (f ≫ g) height height c = map g height height (map f height height c) := by
  apply map_comp
  intro x
  have h₁ := hf.height_apply_le_height x
  have h₂ := hg.height_apply_le_height (f x)
  simp only [mapCoeff, Scheme.Hom.comp_apply, Scheme.Hom.residueDegree_comp]
  split_ifs <;> grind

end AlgebraicGeometry.AlgebraicCycle
