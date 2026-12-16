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

The complement of zero in `OnePoint 𝕜` is `C^n` diffeomorphic to `𝕜` for every regularity `n : ℕ∞ω`
via the inverted chart (in particular analytic for `n = ω` and smooth for `n = (⊤ : ℕ∞)`). The
diffeomorphism takes infinity to zero and sends a nonzero finite point to its multiplicative
inverse.
-/

public noncomputable section

open Filter
open scoped ContDiff Manifold Topology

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

/-- The inverted chart identifies `complZero 𝕜` as a `C^n` diffeomorphism with the field `𝕜`
(analytic for `n = ω`, smooth for `n = (⊤ : ℕ∞)`). -/
def invChartDiffeomorph (n : ℕ∞ω) : Diffeomorph 𝓘(𝕜) 𝓘(𝕜) (complZero 𝕜) 𝕜 n :=
  ((OnePoint.invChart (𝕜 := 𝕜)).toDiffeomorphSourceTarget (I := 𝓘(𝕜)) (n := n)
    OnePoint.invChart_mem_maximalAtlas).trans
      (Diffeomorph.ofTop _ (SetLike.coe_injective OnePoint.invChart_target))

@[simp]
theorem invChartDiffeomorph_apply (n : ℕ∞ω) (x : complZero 𝕜) :
    invChartDiffeomorph n x = OnePoint.invChart x.val := by
  rw [invChartDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.ofTop_apply, OpenPartialHomeomorph.toDiffeomorphSourceTarget_apply_coe]

@[simp]
theorem invChartDiffeomorph_symm_val (n : ℕ∞ω) (w : 𝕜) :
    ((invChartDiffeomorph n).symm w).val = OnePoint.invChart.symm w := by
  rw [invChartDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.coe_trans, Function.comp_apply,
    OpenPartialHomeomorph.toDiffeomorphSourceTarget_symm_apply_coe,
    Diffeomorph.coe_ofTop_symm_apply]

theorem invChartDiffeomorph_inftyComplZero (n : ℕ∞ω) :
    invChartDiffeomorph n (inftyComplZero (𝕜 := 𝕜)) = 0 := by
  simp [invChartDiffeomorph_apply]

theorem invChartDiffeomorph_unitsToComplZero (n : ℕ∞ω) (z : 𝕜ˣ) :
    invChartDiffeomorph n (unitsToComplZero z) = (z⁻¹ : 𝕜ˣ) := by
  simp [unitsToComplZero, OnePoint.invChart_coe]

@[simp]
theorem invChartDiffeomorph_symm_zero (n : ℕ∞ω) :
    (invChartDiffeomorph n).symm (0 : 𝕜) = inftyComplZero := by
  apply (invChartDiffeomorph n).injective; simp

@[simp]
theorem invChartDiffeomorph_symm_coe_units (n : ℕ∞ω) (w : 𝕜ˣ) :
    (invChartDiffeomorph n).symm (w : 𝕜) = unitsToComplZero w⁻¹ := by
  apply (invChartDiffeomorph n).injective; simp

/-- The preferred chart on `complZero 𝕜` at infinity sends infinity to `0`. -/
@[simp]
theorem chartAt_inftyComplZero :
    chartAt 𝕜 (inftyComplZero (𝕜 := 𝕜)) inftyComplZero = 0 := by
  -- The open-subset chart is the restriction of the sphere chart and agrees at its centre.
  change chartAt 𝕜 (inftyComplZero (𝕜 := 𝕜)).val inftyComplZero.val = 0
  simp

/-- Near `0`, the inverse of the preferred chart on `complZero 𝕜` at infinity agrees with the
inverse of `invChartDiffeomorph n`. -/
theorem chartAt_inftyComplZero_symm_eventuallyEq (n : ℕ∞ω) :
    (chartAt 𝕜 (inftyComplZero (𝕜 := 𝕜))).symm =ᶠ[𝓝 (0 : 𝕜)]
      (invChartDiffeomorph (𝕜 := 𝕜) n).symm := by
  have hev := (complZero 𝕜).chartAt_subtypeVal_symm_eventuallyEq
    (H := 𝕜) (x := inftyComplZero)
  have hc : chartAt 𝕜 (∞ : OnePoint 𝕜) ∞ = 0 := by simp
  rw [coe_inftyComplZero, hc] at hev
  filter_upwards [hev] with w hw
  apply Subtype.ext
  rw [invChartDiffeomorph_symm_val]
  simpa only [OnePoint.chartAt_infty, Function.comp_apply] using hw.symm

/-- `complZero 𝕜` is connected as the homeomorphic image of `𝕜`. -/
instance [ConnectedSpace 𝕜] : ConnectedSpace (complZero 𝕜) :=
  (invChartDiffeomorph ω).toHomeomorph.symm.surjective.connectedSpace
    (invChartDiffeomorph ω).toHomeomorph.symm.continuous

end OnePoint
