/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# The inverted affine chart of the projective line

The complement of zero in `OnePoint 𝕜` is analytically diffeomorphic to `𝕜`
via the inverted chart. The diffeomorphism takes infinity to zero and sends a
nonzero finite point to its multiplicative inverse.
-/

public noncomputable section

open scoped ContDiff Manifold

namespace OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]

/-- The complement of `0` in the projective line `OnePoint 𝕜`, corresponding to `ℙ¹ \ {0}`. -/
abbrev complZero (𝕜 : Type*) [NontriviallyNormedField 𝕜] [ProperSpace 𝕜] :
    TopologicalSpace.Opens (OnePoint 𝕜) :=
  ⟨OnePoint.invChart.source, OnePoint.invChart.open_source⟩

/-- Membership in the inverted affine chart means the point is different from zero. -/
theorem mem_complZero_iff {x : OnePoint 𝕜} : x ∈ complZero 𝕜 ↔ x ≠ ((0 : 𝕜) : OnePoint 𝕜) := by
  simp

/-- The point at infinity in `complZero 𝕜`. -/
def inftyComplZero : complZero 𝕜 := ⟨∞, mem_complZero_iff.2 (OnePoint.infty_ne_coe 0)⟩

@[simp]
theorem coe_inftyComplZero :
    ((inftyComplZero (𝕜 := 𝕜)) : OnePoint 𝕜) = (∞ : OnePoint 𝕜) := (rfl)

/-- Embed a nonzero field element into `complZero 𝕜`. -/
def unitsToComplZero (z : 𝕜ˣ) : complZero 𝕜 :=
  ⟨((z : 𝕜) : OnePoint 𝕜), mem_complZero_iff.2 fun h ↦ z.ne_zero (OnePoint.coe_injective h)⟩

@[simp]
theorem coe_unitsToComplZero (z : 𝕜ˣ) : (unitsToComplZero z : OnePoint 𝕜) = (z : 𝕜) := (rfl)

/-- The inverted chart identifies `complZero 𝕜` analytically with the field `𝕜`. -/
def invChartDiffeomorph : Diffeomorph 𝓘(𝕜) 𝓘(𝕜) (complZero 𝕜) 𝕜 (⊤ : ℕ∞) :=
  ((OnePoint.invChart (𝕜 := 𝕜)).toDiffeomorphSourceTarget (I := 𝓘(𝕜)) (n := (⊤ : ℕ∞))
    OnePoint.invChart_mem_maximalAtlas).trans
      (Diffeomorph.ofTop _ (SetLike.coe_injective OnePoint.invChart_target))

@[simp]
theorem invChartDiffeomorph_apply (x : complZero 𝕜) :
    invChartDiffeomorph x = OnePoint.invChart x.val := by
  rw [invChartDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.ofTop_apply, OpenPartialHomeomorph.toDiffeomorphSourceTarget_apply_coe]

@[simp]
theorem invChartDiffeomorph_symm_val (w : 𝕜) :
    (invChartDiffeomorph.symm w).val = OnePoint.invChart.symm w := by
  rw [invChartDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.coe_trans, Function.comp_apply,
    OpenPartialHomeomorph.toDiffeomorphSourceTarget_symm_apply_coe,
    Diffeomorph.coe_ofTop_symm_apply]

theorem invChartDiffeomorph_inftyComplZero : invChartDiffeomorph (inftyComplZero (𝕜 := 𝕜)) = 0 := by
  simp [invChartDiffeomorph_apply]

theorem invChartDiffeomorph_unitsToComplZero (z : 𝕜ˣ) :
    invChartDiffeomorph (unitsToComplZero z) = (z⁻¹ : 𝕜ˣ) := by
  simp [unitsToComplZero, OnePoint.invChart_coe]

@[simp]
theorem invChartDiffeomorph_symm_zero : invChartDiffeomorph.symm (0 : 𝕜) = inftyComplZero := by
  apply invChartDiffeomorph.injective; simp

@[simp]
theorem invChartDiffeomorph_symm_units (w : 𝕜ˣ) :
    invChartDiffeomorph.symm (w : 𝕜) = unitsToComplZero w⁻¹ := by
  apply invChartDiffeomorph.injective; simp

/-- `complZero 𝕜` is connected as the homeomorphic image of `𝕜`. -/
instance [ConnectedSpace 𝕜] : ConnectedSpace (complZero 𝕜) :=
  invChartDiffeomorph.toHomeomorph.symm.surjective.connectedSpace
    invChartDiffeomorph.toHomeomorph.symm.continuous

end OnePoint
