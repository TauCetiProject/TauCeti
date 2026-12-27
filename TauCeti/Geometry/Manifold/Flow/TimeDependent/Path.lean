/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContinuousMap.Family
public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Global

/-!
# Moving paths by a time-dependent flow

Let `X` be a jointly `C¹` time-dependent vector field on a boundaryless manifold `M` whose
suspension is complete, and `φ_{r, t} = timeDependentFlowOf X r t` its flow. Moving paths
`[0, 1] → M` by the flow from an initial time `r`, `γ ↦ (t ↦ φ_{r, t} (γ t))`, is a homeomorphism
of `C(I, M)` for the compact-open topology (`TauCeti.timeDependentFlowPathHomeomorph`), with
inverse `γ ↦ (t ↦ φ_{t, r} (γ t))`.

The constant path at the point `x r` of a contractible `1`-periodic solution `x` is carried to the
loop of `x` itself (`TauCeti.timeDependentFlowPathHomeomorph_const_eq_orbitLoop`): fixed points of
the return map `φ_{r, r + 1}` correspond to periodic orbits.

## Main definitions

* `TauCeti.timeDependentFlowPathHomeomorph`: moving paths by the flow, as a homeomorphism of
  `C(I, M)`.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]
  {X : ℝ → (x : M) → TangentSpace I x}
  (hc : IsCompleteVectorField (timeDependentSuspensionField X))
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
include hc hX

/-- The time-dependent flow from time `r` to the times of the unit interval, jointly in the time
and the initial point. -/
private def timeDependentFlowOfFrom (r : ℝ) : C(unitInterval × M, M) :=
  ⟨fun p ↦ timeDependentFlowOf X r p.1 p.2,
    (contMDiff_timeDependentFlowOf hc le_rfl hX).continuous.comp
      (f := fun p : unitInterval × M ↦ (((r, (p.1 : ℝ)) : ℝ × ℝ), p.2))
      ((continuous_const.prodMk (continuous_subtypeVal.comp continuous_fst)).prodMk
        continuous_snd)⟩

/-- The time-dependent flow from the times of the unit interval back to time `r`, jointly in the
time and the initial point. -/
private def timeDependentFlowOfTo (r : ℝ) : C(unitInterval × M, M) :=
  ⟨fun p ↦ timeDependentFlowOf X p.1 r p.2,
    (contMDiff_timeDependentFlowOf hc le_rfl hX).continuous.comp
      (f := fun p : unitInterval × M ↦ ((((p.1 : ℝ), r) : ℝ × ℝ), p.2))
      (((continuous_subtypeVal.comp continuous_fst).prodMk continuous_const).prodMk
        continuous_snd)⟩

/-- **Moving paths by the time-dependent flow.** For a jointly `C¹` time-dependent field `X` with
complete suspension and an initial time `r`, the map `γ ↦ (t ↦ φ_{r, t} (γ t))` on paths
`γ : [0, 1] → M` is a homeomorphism of `C(I, M)` with the compact-open topology; its inverse moves
paths back, `γ ↦ (t ↦ φ_{t, r} (γ t))`. -/
def timeDependentFlowPathHomeomorph (r : ℝ) : C(unitInterval, M) ≃ₜ C(unitInterval, M) where
  toFun γ := (timeDependentFlowOfFrom hc hX r).comp ((ContinuousMap.id _).prodMk γ)
  invFun γ := (timeDependentFlowOfTo hc hX r).comp ((ContinuousMap.id _).prodMk γ)
  left_inv γ := ContinuousMap.ext fun t ↦ timeDependentFlowOf_symm hc hX r t (γ t)
  right_inv γ := ContinuousMap.ext fun t ↦ timeDependentFlowOf_symm hc hX t r (γ t)
  continuous_toFun := ContinuousMap.continuous_comp_prodMk _
  continuous_invFun := ContinuousMap.continuous_comp_prodMk _

/-- Moving a path by the flow from time `r` moves each of its points by the flow to its time. -/
@[simp]
theorem timeDependentFlowPathHomeomorph_apply (r : ℝ) (γ : C(unitInterval, M))
    (t : unitInterval) :
    timeDependentFlowPathHomeomorph hc hX r γ t = timeDependentFlowOf X r t (γ t) :=
  (rfl)

/-- The inverse of moving paths by the flow from time `r` moves each point back to time `r`. -/
@[simp]
theorem timeDependentFlowPathHomeomorph_symm_apply (r : ℝ) (γ : C(unitInterval, M))
    (t : unitInterval) :
    (timeDependentFlowPathHomeomorph hc hX r).symm γ t = timeDependentFlowOf X t r (γ t) :=
  (rfl)

/-- **The constant path at a fixed point moves to the periodic orbit.** For a contractible
`1`-periodic solution `x` of `X`, moving the constant path at `x r` by the flow from time `r` gives
the loop of `x`: the point `x r` flows to `x t` at every time `t`. -/
theorem timeDependentFlowPathHomeomorph_const_eq_orbitLoop (r : ℝ)
    (x : contractiblePeriodicSolutions X 1) :
    timeDependentFlowPathHomeomorph hc hX r (ContinuousMap.const unitInterval (x.val r)) =
      (orbitLoop x).toContinuousMap :=
  ContinuousMap.ext fun t ↦ by
    rw [timeDependentFlowPathHomeomorph_apply, ContinuousMap.const_apply, Path.coe_toContinuousMap,
      orbitLoop_apply]
    exact timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX.contMDiffAt)
      (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).1 r t

end TauCeti
