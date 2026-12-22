/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Geometry.Manifold.VectorField.Chart.PartialDiffeomorph

/-!
# Flows through partial diffeomorphisms

Let `Φ` be a partial diffeomorphism from a manifold `M` to a manifold `M'`, such as a chart, and
let it carry a vector field `X` on `M` to a vector field `Y` on `M'` on its source:
`dΦ_x (X x) = Y (Φ x)` for `x ∈ Φ.source`. Then `Φ⁻¹` carries `Y` back to `X` on the target
(`PartialDiffeomorph.mfderiv_symm_apply_eq_of_mfderiv_apply_eq`), and so it carries the pieces of
trajectories of `Y` that stay in the target to trajectories of `X`. Hence the flows correspond for
as long as the trajectory of `Y` stays in the target. On Hausdorff manifolds, assume `Y` is `C¹`,
`x ∈ Φ.source` and `(t, Φ x) ∈ flowDomain Y`. Uniqueness for `Y` in the target determines the
trajectory of `X` in the source without any regularity assumption on `X`. Then

`flowOf X t x = Φ⁻¹ (flowOf Y t (Φ x))` if `flowOf Y s (Φ x) ∈ Φ.target` for `s ∈ uIcc 0 t`

(`PartialDiffeomorph.flowOf_eq_symm_flowOf`). In contrast with a global diffeomorphism
(`Diffeomorph.apply_flowOf`), the flow of `X` may exist longer than the trajectory of `Y` stays in
the target, so only this direction holds in general. For the next two comparisons, assume the
target manifold is boundaryless with complete model space. The trajectories of points near `x`
stay in the target for the same times, so the identity holds near `x`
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
  [T2Space M]
  [T2Space M'] [IsManifold I' 1 M']

include hn

/-- **The flow read through a partial diffeomorphism.** Let `Φ` carry `X` to a `C¹` field
`Y` and let `x ∈ Φ.source`. If the trajectory of `Y` through `Φ x` is
defined up to time `t` and stays in the target of `Φ` for the times between `0` and `t`, then the
flow of `X` is defined at `(t, x)` and `flowOf X t x = Φ⁻¹ (flowOf Y t (Φ x))`. -/
theorem flowOf_eq_symm_flowOf
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')))
    (hXY : ∀ x ∈ Φ.source, mfderiv I I' Φ x (X x) = Y (Φ x)) {t : ℝ} {x : M}
    (hx : x ∈ Φ.source) (ht : (t, Φ x) ∈ flowDomain Y)
    (htarget : ∀ s ∈ uIcc 0 t, flowOf Y s (Φ x) ∈ Φ.target) :
    (t, x) ∈ flowDomain X ∧ flowOf X t x = Φ.symm (flowOf Y t (Φ x)) := by
  -- Pull back the target trajectory on an open interval around the entire segment.
  set S := {s : ℝ | (s, Φ x) ∈ flowDomain Y ∧ flowOf Y s (Φ x) ∈ Φ.target}
  have hS : IsOpen S := (isMIntegralCurveOn_flowOf hY (Φ x)).continuousOn.isOpen_inter_preimage
    (isOpen_setOf_mem_flowDomain_left Y (Φ x)) Φ.open_target
  have hIcc : uIcc 0 t ⊆ S := fun s hs ↦ ⟨uIcc_subset_setOf_mem_flowDomain ht hs, htarget s hs⟩
  obtain ⟨l, r, hlr, hsub⟩ := hS.exists_Ioo_subset_of_uIcc_subset hIcc
  have h0 : (0 : ℝ) ∈ Ioo l r := hlr left_mem_uIcc
  have ht' : t ∈ Ioo l r := hlr right_mem_uIcc
  let γ := Φ.symm ∘ fun s ↦ flowOf Y s (Φ x)
  have hγ : IsMIntegralCurveOn γ X (Ioo l r) :=
    ((isMIntegralCurveOn_flowOf hY (Φ x)).mono fun s hs ↦ (hsub hs).1).map_of_mfderiv_eq
      (fun s hs ↦ Φ.symm.mdifferentiableAt hn (hsub hs).2)
      (fun s hs ↦ Φ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq hn hXY (hsub hs).2)
  have hγ0 : γ 0 = x := (congrArg Φ.symm (flowOf_zero Y (Φ x))).trans (Φ.left_inv hx)
  have htx := hγ.subset_maximalIntegralCurveInterval h0 hγ0 ht'
  refine ⟨mem_flowDomain.mpr htx, ?_⟩
  rw [flowOf_apply]
  obtain ⟨δ, a, b, hδ, hδ0, ha, hb, he⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq htx
  -- Near a meeting time both curves stay in the source. Their images solve the same equation
  -- for `Y`, so the meeting times form an open and closed subset of the common interval.
  set U := Ioo l r ∩ Ioo a b
  have hU : IsOpen U := isOpen_Ioo.inter isOpen_Ioo
  have : PreconnectedSpace U := Subtype.preconnectedSpace
    ((ordConnected_Ioo.inter ordConnected_Ioo).isPreconnected)
  have hc : IsClosed {s : U | δ s = γ s} :=
    isClosed_eq (hδ.continuousOn.mono (show U ⊆ Ioo a b from inter_subset_right)).domRestrict
      (hγ.continuousOn.mono inter_subset_left).domRestrict
  have ho : IsOpen {s : U | δ s = γ s} := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    change δ s = γ s at hs
    have hsrc (w : ℝ) (hw : w ∈ U) : γ w ∈ Φ.source := Φ.map_target (hsub hw.1).2
    have hnear : ∀ᶠ w in 𝓝 (s : ℝ), δ w ∈ Φ.source :=
      (hδ.continuousOn.continuousAt (Ioo_mem_nhds s.property.2.1 s.property.2.2)).eventually
        (Φ.open_source.mem_nhds (hs.symm ▸ hsrc s s.property))
    obtain ⟨c, d, hcd, hsub'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem (hU.mem_nhds s.property) hnear)
    have hd (w : ℝ) (hw : w ∈ Ioo c d) : δ w ∈ Φ.source := (hsub' hw).2
    have hg (w : ℝ) (hw : w ∈ Ioo c d) := hsrc w (hsub' hw).1
    have hδ' := (hδ.mono fun _ hw ↦ (hsub' hw).1.2).map_of_mfderiv_eq
      (fun w hw ↦ Φ.mdifferentiableAt hn (hd w hw)) (fun w hw ↦ hXY _ (hd w hw))
    have hγ' := (hγ.mono fun _ hw ↦ (hsub' hw).1.1).map_of_mfderiv_eq
      (fun w hw ↦ Φ.mdifferentiableAt hn (hg w hw)) (fun w hw ↦ hXY _ (hg w hw))
    have hEq := hδ'.eqOn_of_isPreconnected hγ' isPreconnected_Ioo hcd
      (fun _ _ ↦ hY.contMDiffAt) (congrArg Φ hs)
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds hcd)] with w hw using Φ.injOn (hd w hw) (hg w hw) (hEq hw)
  have hall := IsClopen.eq_univ ⟨hc, ho⟩ ⟨⟨0, h0, ha⟩, hδ0.trans hγ0.symm⟩
  exact he.trans (Set.eq_univ_iff_forall.mp hall ⟨t, ht', hb⟩)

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
