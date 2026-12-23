/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Geometry.Manifold.VectorField.Chart.PartialDiffeomorph

/-!
# Flows through partial diffeomorphisms

Let `Φ` be a partial diffeomorphism from a manifold `M` to a manifold `M'`, such as a chart, and
let it carry a vector field `X` on `M` to a vector field `Y` on `M'` on its source:
`dΦ_x (X x) = Y (Φ x)` for `x ∈ Φ.source`. Then `Φ⁻¹` carries `Y` back to `X` on the target
(`PartialDiffeomorph.mfderiv_symm_apply_eq_of_mfderiv_apply_eq`), and so it carries the pieces of
trajectories of `Y` that stay in the target to trajectories of `X`. Hence the flows correspond for
as long as the trajectory of `Y` stays in the target. Suppose both manifolds are Hausdorff and
`Y` is `C¹`. Uniqueness for `Y` determines the trajectory of `X` in the source without any
regularity assumption on `X`. For `x ∈ Φ.source` and `(t, Φ x) ∈ flowDomain Y` we obtain

`flowOf X t x = Φ⁻¹ (flowOf Y t (Φ x))` if `flowOf Y s (Φ x) ∈ Φ.target` for `s ∈ uIcc 0 t`

(`PartialDiffeomorph.flowOf_eq_symm_flowOf`). In contrast with a global diffeomorphism
(`Diffeomorph.apply_flowOf`), the flow of `X` may exist longer than the trajectory of `Y` stays in
the target, so only this direction holds in general. For the next two comparisons, assume the
target manifold is boundaryless with complete model space. The trajectories of points near
`Φ x` stay in the target for the same times, so the identity holds near `x`
(`PartialDiffeomorph.eventually_flowOf_eq_symm_flowOf`), and the time-`t` maps have corresponding
derivatives (`PartialDiffeomorph.hasMFDerivAt_flowOf`).

This is how the flow of a vector field on a manifold is computed in a chart: near a point where
the field does not vanish, a straightening chart carries it to a constant field, whose flow is
translation, and a perturbation of the field supported in the chart is computed in the model
space and carried to the manifold by `PartialDiffeomorph.exists_contMDiff_mfderiv_apply_eq`.

## Main results

* `PartialDiffeomorph.flowOf_eq_symm_flowOf`: the flow of `X` is read off the flow of `Y` while
  the trajectory of `Y` stays in the target.
* `PartialDiffeomorph.eventually_flowOf_eq_symm_flowOf`: the same identity holds near the initial
  point.
* `PartialDiffeomorph.hasMFDerivAt_flowOf`: the derivative of the time-`t` map of `X` is that of
  `Y` conjugated by the differentials of `Φ`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 9.13 (naturality of flows).
-/

public section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace PartialDiffeomorph

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  (Φ : PartialDiffeomorph I I' M M' n) (hn : n ≠ 0)
  {X : (x : M) → TangentSpace I x} {Y : (y : M') → TangentSpace I' y}
  [T2Space M] [T2Space M'] [IsManifold I' 1 M']

include hn

/-- **The flow read through a partial diffeomorphism.** Let `Φ` carry `X` to a `C¹` field
`Y` and let `x ∈ Φ.source`. If the trajectory of `Y` through `Φ x` is
defined up to time `t` and stays in the target of `Φ` for the times between `0` and `t`, then the
flow of `X` is defined at `(t, x)` and `flowOf X t x = Φ⁻¹ (flowOf Y t (Φ x))`. Both manifolds
may have boundary, and no regularity of `X` is assumed. -/
theorem flowOf_eq_symm_flowOf
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')))
    (hXY : ∀ x ∈ Φ.source, mfderiv I I' Φ x (X x) = Y (Φ x)) {t : ℝ} {x : M}
    (hx : x ∈ Φ.source) (ht : (t, Φ x) ∈ flowDomain Y)
    (htarget : ∀ s ∈ uIcc 0 t, flowOf Y s (Φ x) ∈ Φ.target) :
    (t, x) ∈ flowDomain X ∧ flowOf X t x = Φ.symm (flowOf Y t (Φ x)) := by
  -- Use the identity map to compare the selected values with one target integral curve.
  -- This comparison of existing solutions works even at the boundary.
  obtain ⟨η, a, b, hη, hη0, ha, hb, -⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq (mem_flowDomain.mp ht)
  have hseg := ordConnected_Ioo.uIcc_subset ha hb
  have heq (s : ℝ) (hs : s ∈ uIcc 0 t) : flowOf Y s (Φ x) = η s :=
    (hη.flowOf_eq_of_locallyInjective ha hη0 (hseg hs) isOpen_univ (mapsTo_univ _ _)
      (f := id) (Y := Y) (fun _ _ ↦ ⟨univ, univ_mem, injOn_id _⟩)
      (fun _ _ ↦ mdifferentiableAt_id)
      (fun _ _ ↦ by rw [mfderiv_id, ContinuousLinearMap.id_apply, id_eq])
      (fun _ _ ↦ hY.contMDiffAt)).2
  have hIcc : uIcc 0 t ⊆ Ioo a b ∩ η ⁻¹' Φ.target := fun s hs ↦
    ⟨hseg hs, by rw [mem_preimage, ← heq s hs]; exact htarget s hs⟩
  -- Pull the trajectory back on an open interval around the whole segment.
  have hS := hη.continuousOn.isOpen_inter_preimage isOpen_Ioo Φ.open_target
  obtain ⟨l, r, hlr, hsub⟩ := hS.exists_Ioo_subset_of_uIcc_subset hIcc
  have h0 : (0 : ℝ) ∈ Ioo l r := hlr left_mem_uIcc
  have ht' : t ∈ Ioo l r := hlr right_mem_uIcc
  have hγ : IsMIntegralCurveOn (Φ.symm ∘ η) X (Ioo l r) :=
    (hη.mono fun _ hs ↦ (hsub hs).1).map_of_mfderiv_eq
      (fun s hs ↦ Φ.symm.mdifferentiableAt hn (hsub hs).2)
      (fun s hs ↦ Φ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq hn hXY (hsub hs).2)
  have hγ0 : (Φ.symm ∘ η) 0 = x := (congrArg Φ.symm hη0).trans (Φ.left_inv hx)
  rw [heq t right_mem_uIcc]
  exact hγ.flowOf_eq_of_locallyInjective h0 hγ0 ht' Φ.open_source
    (fun _ hw ↦ Φ.map_target (hIcc hw).2)
    (fun _ hw ↦ ⟨_, Φ.open_source.mem_nhds (Φ.map_target (hIcc hw).2), Φ.injOn⟩)
    (fun _ hw ↦ Φ.mdifferentiableAt hn hw) hXY (fun _ _ ↦ hY.contMDiffAt)

variable [BoundarylessManifold I' M'] [CompleteSpace E']

/-- **The flow read through a partial diffeomorphism, near the initial point.** Under the
hypotheses of `PartialDiffeomorph.flowOf_eq_symm_flowOf` at `x`, assume also that the target
manifold is boundaryless with complete model space. Then the identity
`flowOf X t z = Φ⁻¹ (flowOf Y t (Φ z))` holds for every `z` near `x`, with the flow of `X` defined
at `(t, z)`. -/
theorem eventually_flowOf_eq_symm_flowOf
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')))
    (hXY : ∀ x ∈ Φ.source, mfderiv I I' Φ x (X x) = Y (Φ x)) {t : ℝ} {x : M}
    (hx : x ∈ Φ.source) (ht : (t, Φ x) ∈ flowDomain Y)
    (htarget : ∀ s ∈ uIcc 0 t, flowOf Y s (Φ x) ∈ Φ.target) :
    ∀ᶠ z in 𝓝 x, (t, z) ∈ flowDomain X ∧ flowOf X t z = Φ.symm (flowOf Y t (Φ z)) := by
  -- By the tube lemma, the trajectories of the points near `Φ x` stay in the target for the
  -- times between `0` and `t`.
  filter_upwards [(Φ.toOpenPartialHomeomorph.continuousAt hx).eventually
    (eventually_mem_flowDomain_and_mapsTo_flowOf hY Φ.open_target ht htarget),
    Φ.open_source.mem_nhds hx] with z hz hzs
  exact Φ.flowOf_eq_symm_flowOf hn hY hXY hzs hz.1 hz.2

/-- **The derivative of the flow read through a partial diffeomorphism.** Assume the target
manifold is boundaryless with complete model space. Under the hypotheses of
`PartialDiffeomorph.flowOf_eq_symm_flowOf` at `x`, if the time-`t` map of `Y` has derivative `L` at
`Φ x`, then the time-`t` map of `X` has derivative `dΦ⁻¹ ∘ L ∘ dΦ_x` at `x`. -/
theorem hasMFDerivAt_flowOf
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')))
    (hXY : ∀ x ∈ Φ.source, mfderiv I I' Φ x (X x) = Y (Φ x)) {t : ℝ} {x : M}
    (hx : x ∈ Φ.source) (ht : (t, Φ x) ∈ flowDomain Y)
    (htarget : ∀ s ∈ uIcc 0 t, flowOf Y s (Φ x) ∈ Φ.target)
    {L : TangentSpace I' (Φ x) →L[ℝ] TangentSpace I' (flowOf Y t (Φ x))}
    (hL : HasMFDerivAt I' I' (flowOf Y t) (Φ x) L) :
    HasMFDerivAt I I (flowOf X t) x
      ((mfderiv I' I Φ.symm (flowOf Y t (Φ x))).comp (L.comp (mfderiv I I' Φ x))) :=
  ((Φ.symm.mdifferentiableAt hn (htarget t right_mem_uIcc)).hasMFDerivAt.comp x
    (hL.comp x (Φ.mdifferentiableAt hn hx).hasMFDerivAt)).congr_of_eventuallyEq
    ((Φ.eventually_flowOf_eq_symm_flowOf hn hY hXY hx ht htarget).mono fun _ hz ↦ hz.2)

end PartialDiffeomorph
