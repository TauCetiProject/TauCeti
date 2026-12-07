/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Manifold.DeRham.MappingTorus.FiberPeriod
public import TauCeti.Examples.Geometry.Manifold.DeRham.MappingTorus.FluxTransgression
public import TauCeti.Geometry.Manifold.DeRham.MappingTorus.PeriodCharacter

/-!
# Examples: the period character on the torus

The period character of loops of seamed paths (`TauCeti.SmoothMappingTorus.periodCharacter`) is
evaluated here for the identity of the torus `T² = ℝ² / ℤ²` with its area form `dx ∧ dy`
(`TauCeti.Examples.SeamedArea.areaForm`), on the torus class `A` swept out by the loop of loops
`γ_s(t) = ([t], [s])` (`TauCeti.Examples.SeamedArea.horizontalLoop`), which projects onto `T²` by
the identity in the orientation `dt ∧ ds`.

* Without a vector field, `X = 0`, the period character is `P_0(A) = -⟨[dx ∧ dy], A⟩ = -1`, so the
  Novikov character `N_0 = -P_0` is positive on `A`
  (`TauCeti.Examples.SeamedPeriod.periodCharacter_zero_horizontalLoop`).
* For the constant symplectic vector field `X = ∂_x`, with flux form `θ_X = ι_X (dx ∧ dy) = dy`,
  the flux of the loop of start points `s ↦ ([0], [s])` cancels the area, and `P_X(A) = 0`
  (`TauCeti.Examples.SeamedPeriod.periodCharacter_dy_horizontalLoop`). Here every path `γ_s` is a
  periodic orbit of `X`, so the action one-form vanishes along the loop, and its period must
  vanish too.
-/

public section

noncomputable section

open Set Function TauCeti TauCeti.Examples.SeamedArea
open scoped Manifold ContDiff

namespace TauCeti.Examples.SeamedPeriod

/-- **The period character of the horizontal loop of the torus without a vector field is `-1`.**
For the identity of `T²` with its area form `dx ∧ dy`, the loop of seamed paths
`γ_s(t) = ([t], [s])` sweeps out a torus `A` with `P_0(A) = -⟨[dx ∧ dy], A⟩ = -1`, so the
Novikov character `N_0 = -P_0` takes the value `1 > 0` on `A`. -/
theorem periodCharacter_zero_horizontalLoop :
    SmoothMappingTorus.periodCharacter (SmoothForm.mpullback_refl areaForm) isClosed_areaForm 0
      (ContinuousMap.singularHomologyMap ℤ 2
        ((SeamedPath.sectionFamily _ horizontalLoop).comp ContinuousMap.prodSwap)
        (addCircleProdFundamentalClass 1 1)) = -1 := by
  -- The class is stated in the homology of the singular chains, the domain of `periodCharacter`
  -- only up to unfolding `singularHomologyFunctor`, so `periodCharacter_zero` is applied to the
  -- homomorphism before evaluating.
  refine (DFunLike.congr_fun (SmoothMappingTorus.periodCharacter_zero _ _) _).trans ?_
  exact congrArg Neg.neg areaTransgression_horizontalLoop

/-- **The period character of the horizontal loop of the torus for `X = ∂_x` vanishes.** For the
identity of `T²` with its area form `dx ∧ dy` and the flux form `dy = ι_{∂_x} (dx ∧ dy)` of the
symplectic vector field `∂_x`, the loop of seamed paths `γ_s(t) = ([t], [s])`, each a periodic orbit
of `∂_x`, has period character `-1 + 1 = 0`: the flux of its loop of start points cancels the area
of the torus it sweeps out. -/
theorem periodCharacter_dy_horizontalLoop :
    SmoothMappingTorus.periodCharacter (SmoothForm.mpullback_refl areaForm) isClosed_areaForm
      SeamedFlux.dy.val
      (ContinuousMap.singularHomologyMap ℤ 2
        ((SeamedPath.sectionFamily _ horizontalLoop).comp ContinuousMap.prodSwap)
        (addCircleProdFundamentalClass 1 1)) = 0 := by
  -- As above, `rw [periodCharacter_apply]` would not match the class, so the defining equation is
  -- applied by `trans`.
  refine (SmoothMappingTorus.periodCharacter_apply _ _ _ _).trans ?_
  rw [areaTransgression_horizontalLoop,
    MappingTorus.fluxTransgression_singularHomologyMap_sectionFamily _
      (SeamedFlux.dy.isSmoothForm.of_le (by simp))
      ((SmoothForm.isClosed_def _).1 SeamedFlux.isClosed_dy) horizontalLoop 0
      (c := fun s : ℝ ↦ (((0 : ℝ) : UnitAddCircle), (s : UnitAddCircle)))
      (contMDiff_const.prodMk (AddCircle.contMDiff_coe 1 1))
      (fun s ↦ (horizontalLoop_apply _ 0).trans (by simp)),
    SeamedFlux.pathIntegral_dy_verticalCircle, neg_add_cancel]

end TauCeti.Examples.SeamedPeriod
