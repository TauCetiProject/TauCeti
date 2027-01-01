/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction

/-!
# Flows through partial diffeomorphisms

Let `Φ` be a partial diffeomorphism from a manifold `M` to a manifold `M'`, such as a chart, and
let it carry a vector field `X` on `M` to a vector field `Y` on `M'` on its source:
`dΦ_x (X x) = Y (Φ x)` for `x ∈ Φ.source`. Then `Φ⁻¹` carries `Y` back to `X` on the target
(`PartialDiffeomorph.mfderiv_symm_apply_eq_of_mfderiv_apply_eq`), and so it carries the pieces of
trajectories of `Y` that stay in the target to trajectories of `X`. Hence the flows correspond for
as long as the trajectory of `Y` stays in the target. Suppose both manifolds are Hausdorff and
`Y` is `C¹` on the target. Uniqueness for `Y` determines the trajectory of `X` in the source
without any regularity assumption on `X`. For `x ∈ Φ.source` and `(t, Φ x) ∈ flowDomain Y` we obtain

`flowOf X t x = Φ⁻¹ (flowOf Y t (Φ x))` if `flowOf Y s (Φ x) ∈ Φ.target` for `s ∈ uIcc 0 t`

(`PartialDiffeomorph.flowOf_eq_symm_flowOf`). In contrast with a global diffeomorphism
(`Diffeomorph.apply_flowOf`), the flow of `X` may exist longer than the trajectory of `Y` stays in
the target, so only this direction holds in general. For the next two comparisons, assume the target
model space is complete and the trajectory stays in the interior of the target manifold.
Restricting the field to the interior part of the target gives a globally `C¹` field on an open
submanifold without boundary. Openness of its flow domain gives the identity near `x`
(`PartialDiffeomorph.eventually_flowOf_eq_symm_flowOf`), and the time-`t` maps have corresponding
derivatives (`PartialDiffeomorph.hasMFDerivAt_flowOf`).

This is how the flow of a vector field on a manifold is computed in a chart: near a point where
the field does not vanish, a straightening chart carries it to a constant field, whose flow is
translation, and a perturbation of the field supported in the chart is computed in the model
space and carried to the manifold by `PartialDiffeomorph.exists_contMDiff_mfderiv_apply_eq`.
If a chart carries the field to a constant field `u`, the lines in the direction of `u` are integral
curves in the chart (`PartialDiffeomorph.isMIntegralCurveOn_symm_add_smul`). For `u = (1, 0)` in
`ℝ × Q` these are the horizontal lines (`PartialDiffeomorph.isMIntegralCurveOn_symm_prodMk`).

## Main results

* `PartialDiffeomorph.isMIntegralCurveOn_symm_add_smul`: if `Φ` carries `X` to a constant field `u`
  on a normed space, the curves `t ↦ Φ⁻¹ (z + t • u)` are integral curves of `X`.
* `PartialDiffeomorph.isMIntegralCurveOn_symm_prodMk`: if `Φ` carries `X` to the constant field
  `(1, 0)` of `ℝ × Q`, the curves `t ↦ Φ⁻¹ (t, q)` are integral curves of `X`.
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

/-- If the differential of a partial diffeomorphism `Φ : M → V` to a normed space carries the vector
field `X` to the constant field `u`, then for every `z : V` the curve `t ↦ Φ⁻¹ (z + t • u)` is an
integral curve of `X`, for the times at which the line lies in the target of `Φ`. -/
theorem isMIntegralCurveOn_symm_add_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V n) (hn : n ≠ 0) {u : V}
    (hX : ∀ y ∈ Φ.source, mfderiv I 𝓘(ℝ, V) Φ y (X y) = u) (z : V) :
    IsMIntegralCurveOn (fun t : ℝ ↦ Φ.symm (z + t • u)) X {t | z + t • u ∈ Φ.target} :=
  ((isMIntegralCurve_translation u z).isMIntegralCurveOn _).map_of_mfderiv_eq
    (fun _ ht ↦ Φ.symm.mdifferentiableAt hn ht)
    fun _ ht ↦ Φ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq hn (Y := fun _ ↦ u) hX ht

/-- **Horizontal lines of a flow box are integral curves.** If the differential of a partial
diffeomorphism `Φ : M → ℝ × Q` carries the vector field `X` to the constant field `(1, 0)`, then the
curves `t ↦ Φ⁻¹ (t, q)` are integral curves of `X`, for the times at which they are defined. This is
the case `z = (0, q)`, `u = (1, 0)` of `PartialDiffeomorph.isMIntegralCurveOn_symm_add_smul`. -/
theorem isMIntegralCurveOn_symm_prodMk {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (Φ : PartialDiffeomorph I 𝓘(ℝ, ℝ × Q) M (ℝ × Q) n) (hn : n ≠ 0)
    (hX : ∀ y ∈ Φ.source, mfderiv I 𝓘(ℝ, ℝ × Q) Φ y (X y) = ((1, 0) : ℝ × Q)) (q : Q) :
    IsMIntegralCurveOn (fun t ↦ Φ.symm (t, q)) X {t | (t, q) ∈ Φ.target} := by
  simpa using Φ.isMIntegralCurveOn_symm_add_smul hn hX (0, q)

variable [T2Space M] [T2Space M'] [IsManifold I' 1 M']

include hn

/-- **The flow read through a partial diffeomorphism.** Let `Φ` carry `X` to a field `Y`
that is `C¹` on `Φ.target`, and let `x ∈ Φ.source`. If the trajectory of `Y` through `Φ x` is
defined up to time `t` and stays in the target of `Φ` for the times between `0` and `t`, then the
flow of `X` is defined at `(t, x)` and `flowOf X t x = Φ⁻¹ (flowOf Y t (Φ x))`. Both manifolds
may have boundary, and no regularity of `X` is assumed. -/
theorem flowOf_eq_symm_flowOf
    (hY : ContMDiffOn I' I'.tangent 1 (T% Y) Φ.target)
    (hXY : ∀ x ∈ Φ.source, mfderiv I I' Φ x (X x) = Y (Φ x)) {t : ℝ} {x : M}
    (hx : x ∈ Φ.source) (ht : (t, Φ x) ∈ flowDomain Y)
    (htarget : ∀ s ∈ uIcc 0 t, flowOf Y s (Φ x) ∈ Φ.target) :
    (t, x) ∈ flowDomain X ∧ flowOf X t x = Φ.symm (flowOf Y t (Φ x)) := by
  obtain ⟨l, r, h0, ht', -, hη, hstay⟩ :=
    hY.exists_Ioo_isMIntegralCurveOn_flowOf Φ.open_target ht (fun s hs ↦ htarget s hs)
  have hseg := ordConnected_Ioo.uIcc_subset h0 ht'
  have hγ : IsMIntegralCurveOn (fun s ↦ Φ.symm (flowOf Y s (Φ x))) X (Ioo l r) :=
    hη.map_of_mfderiv_eq (fun s hs ↦ Φ.symm.mdifferentiableAt hn (hstay hs))
      (fun s hs ↦ Φ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq hn hXY (hstay hs))
  have hγ0 := (congrArg Φ.symm (flowOf_zero Y (Φ x))).trans (Φ.left_inv hx)
  exact hγ.flowOf_eq_of_locallyInjective h0 hγ0 ht' Φ.open_source
    (fun _ hw ↦ Φ.map_target (hstay (hseg hw)))
    (fun _ hw ↦ ⟨_, Φ.open_source.mem_nhds (Φ.map_target (hstay (hseg hw))), Φ.injOn⟩)
    (fun _ hw ↦ Φ.mdifferentiableAt hn hw) hXY fun _ hs ↦
      hY.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source (Φ.map_target (hstay (hseg hs)))))

variable [CompleteSpace E']

/-- **The flow read through a partial diffeomorphism, near the initial point.** Under the
hypotheses of `PartialDiffeomorph.flowOf_eq_symm_flowOf` at `x`, assume also that the target model
space is complete and the target trajectory consists of interior points. Then the identity
`flowOf X t z = Φ⁻¹ (flowOf Y t (Φ z))` holds for every `z` near `x`, with the flow of `X` defined
at `(t, z)`. -/
theorem eventually_flowOf_eq_symm_flowOf
    (hY : ContMDiffOn I' I'.tangent 1 (T% Y) Φ.target)
    (hXY : ∀ x ∈ Φ.source, mfderiv I I' Φ x (X x) = Y (Φ x)) {t : ℝ} {x : M}
    (hx : x ∈ Φ.source) (ht : (t, Φ x) ∈ flowDomain Y)
    (htarget : ∀ s ∈ uIcc 0 t, flowOf Y s (Φ x) ∈ Φ.target)
    (hint : ∀ s ∈ uIcc 0 t, I'.IsInteriorPoint (flowOf Y s (Φ x))) :
    ∀ᶠ z in 𝓝 x, (t, z) ∈ flowDomain X ∧ flowOf X t z = Φ.symm (flowOf Y t (Φ z)) := by
  -- Restrict to the interior part of the target. Here the restricted field is globally
  -- C¹, so its flow domain is open, even if the original field is irregular elsewhere.
  let U : TopologicalSpace.Opens M' := ⟨Φ.target ∩ I'.interior M',
    Φ.open_target.inter (I'.isOpen_interior one_ne_zero)⟩
  have hU (s : ℝ) (hs : s ∈ uIcc 0 t) : flowOf Y s (Φ x) ∈ U := ⟨htarget s hs, hint s hs⟩
  have hxU : Φ x ∈ U := by simpa using hU 0 left_mem_uIcc
  let q : U := ⟨Φ x, hxU⟩
  let ι := PartialDiffeomorph.subtypeVal I' 1 U ⟨q⟩
  have hsrc (z : U) : z ∈ ι.source := by simp [ι]
  have htgt : ι.target = U := subtypeVal_target U ⟨q⟩
  have hval : ⇑ι = Subtype.val := coe_subtypeVal U ⟨q⟩
  have : BoundarylessManifold I' U :=
    ⟨fun y ↦ I'.isInteriorPoint_iff_isInteriorPoint_val.mpr y.property.2⟩
  let W := fun y : U ↦ (Manifold.tangentSpaceOpenEquiv (I := I') y).symm (Y y)
  have hW : CMDiff 1 (T% W) := fun y ↦ Manifold.contMDiffAt_restrictOpen_vectorField
    (hY.contMDiffAt (Φ.open_target.mem_nhds y.property.1))
  have hι (y : U) (_ : y ∈ ι.source) : mfderiv I' I' ι y (W y) = Y (ι y) := by
    rw [hval, Manifold.mfderiv_subtype_val_apply]
    exact Manifold.tangentSpaceOpenEquiv_symm_apply _ _
  have hxι : Φ x ∈ ι.target := htgt.symm ▸ hxU
  have hq : (t, ι.symm (Φ x)) ∈ flowDomain W := (ι.flowOf_eq_symm_flowOf one_ne_zero
    (hY.mono (by rw [htgt]; exact inter_subset_left)) hι (ι.map_target hxι)
    (by rwa [ι.right_inv hxι]) (fun s hs ↦ by rw [ι.right_inv hxι, htgt]; exact hU s hs)).1
  have hnear : ∀ᶠ y in 𝓝 (Φ x), (t, ι.symm y) ∈ flowDomain W :=
    (ι.symm.toOpenPartialHomeomorph.continuousAt hxι).eventually
      ((isOpen_setOf_mem_flowDomain hW continuous_const continuous_id).mem_nhds hq)
  filter_upwards [(Φ.toOpenPartialHomeomorph.continuousAt hx).eventually
    (hnear.and (ι.open_target.mem_nhds hxι)), Φ.open_source.mem_nhds hx] with z hz hzs
  have hback (s : ℝ) (hs : s ∈ uIcc 0 t) :=
    ι.symm.flowOf_eq_symm_flowOf (x := Φ z) one_ne_zero hW.contMDiffOn
      (fun _ hy ↦ ι.mfderiv_symm_apply_eq_of_mfderiv_apply_eq one_ne_zero hι hy)
      hz.2 (uIcc_subset_setOf_mem_flowDomain hz.1 hs) (fun _ _ ↦ hsrc _)
  refine Φ.flowOf_eq_symm_flowOf hn hY hXY hzs (hback t right_mem_uIcc).1 fun s hs ↦ ?_
  have hιι : ι.symm.symm = ι := by
    apply PartialDiffeomorph.toPartialEquiv_injective
    rw [symm_toPartialEquiv, symm_toPartialEquiv, PartialEquiv.symm_symm]
  rw [(hback s hs).2, hιι, hval]
  exact (flowOf W s (ι.symm (Φ z))).property.1

/-- **The derivative of the flow read through a partial diffeomorphism.** Under the hypotheses of
`PartialDiffeomorph.eventually_flowOf_eq_symm_flowOf`, if the time-`t` map of `Y` has derivative `L`
at `Φ x`, then the time-`t` map of `X` has derivative `dΦ⁻¹ ∘ L ∘ dΦ_x` at `x`. -/
theorem hasMFDerivAt_flowOf
    (hY : ContMDiffOn I' I'.tangent 1 (T% Y) Φ.target)
    (hXY : ∀ x ∈ Φ.source, mfderiv I I' Φ x (X x) = Y (Φ x)) {t : ℝ} {x : M}
    (hx : x ∈ Φ.source) (ht : (t, Φ x) ∈ flowDomain Y)
    (htarget : ∀ s ∈ uIcc 0 t, flowOf Y s (Φ x) ∈ Φ.target)
    (hint : ∀ s ∈ uIcc 0 t, I'.IsInteriorPoint (flowOf Y s (Φ x)))
    {L : TangentSpace I' (Φ x) →L[ℝ] TangentSpace I' (flowOf Y t (Φ x))}
    (hL : HasMFDerivAt I' I' (flowOf Y t) (Φ x) L) :
    HasMFDerivAt I I (flowOf X t) x
      ((mfderiv I' I Φ.symm (flowOf Y t (Φ x))).comp (L.comp (mfderiv I I' Φ x))) :=
  ((Φ.symm.mdifferentiableAt hn (htarget t right_mem_uIcc)).hasMFDerivAt.comp x
    (hL.comp x (Φ.mdifferentiableAt hn hx).hasMFDerivAt)).congr_of_eventuallyEq
    ((Φ.eventually_flowOf_eq_symm_flowOf hn hY hXY hx ht htarget hint).mono fun _ hz ↦ hz.2)

end PartialDiffeomorph
