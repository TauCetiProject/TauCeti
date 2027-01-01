/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LinearTangent.Conjugation
public import TauCeti.MeasureTheory.Group.Translation.Stabilizer

/-!
# Tangent spaces of measure stabilizers

If translation by `g` sends one measure to another, conjugation by `g` transports
the stabilizers. In a linear representation, the same rule holds for tangent vectors.
-/

public section

open Subgroup

namespace MeasureTheory.MeasurePreserving

/-- If translation by `g` sends `μ` to `ν`, the tangent space of the new stabilizer
is the image of the original tangent space under linear conjugation by `ρ g`. -/
theorem linearTangent_smulStabilizer_eq_map
    {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
    {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
    {ρ : G →* Eˣ} {g : G} {μ ν : Measure X} (hg : MeasurePreserving (g • ·) μ ν) :
    linearTangent ρ (ν.smulStabilizer G) =
      (linearTangent ρ (μ.smulStabilizer G)).map (Units.conjLinear ℝ (ρ g)) := by
  rw [hg.smulStabilizer_eq_map_conj, linearTangent_map_conj]

end MeasureTheory.MeasurePreserving
