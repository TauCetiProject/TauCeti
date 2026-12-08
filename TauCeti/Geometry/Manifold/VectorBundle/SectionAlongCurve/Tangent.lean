/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Coordinates of tangent fields along curves

This file computes the derivative along a curve of the coordinate reading
`TauCeti.Manifold.sectionCoord` of a tangent field in a fixed chart
(`TauCeti.Manifold.derivWithin_sectionCoord_eq`). The proof differentiates the chart-change
relation `TauCeti.Manifold.sectionCoord_coordChange`, proved for tangent fields along any map in
`TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Tangent`: readings in the preferred
tangent-bundle trivializations at two points differ by the tangent coordinate change between the
two charts, wherever the curve lies in both base sets.

At a zero of a tangent field the derivative of its reading is intrinsic, and the differential of a
`C¹` map carries it to the derivative of the reading of the transported field, read at the image
point.

Transporting a tangent field along `γ` by the differential of a map `f` which is `C^n` at the base
point, with `2 ≤ n`, gives a tangent field along `f ∘ γ`, and differentiability in local
coordinates is preserved.

## Main results

* `TauCeti.Manifold.derivWithin_sectionCoord_eq`: the derivative along the curve of the chart
  reading of a tangent field in a fixed chart, by the product rule for the coordinate change.
* `ContMDiffAt.differentiableWithinAt_sectionCoord_mfderiv`: the differential of a map `C^n`
  (`2 ≤ n`) at `γ t` preserves differentiability of tangent fields along curves in local
  coordinates.
* `ContMDiffAt.differentiableAt_sectionCoord_mfderiv`: the unrestricted form.
* `ContMDiffAt.hasDerivWithinAt_sectionCoord_mfderiv_of_eq_zero`,
  `ContMDiffAt.hasDerivAt_sectionCoord_mfderiv_of_eq_zero`: at a zero of the field, the derivative
  of the reading of its transport by the differential of a `C¹` map is the differential applied to
  the derivative of its own reading.
-/

public section

open Bundle Filter
open scoped Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (γ : 𝕜 → M) (V : Π t, TangentSpace I (γ t))

section CoordChangeDeriv

variable [IsManifold I 2 M]

/-- The derivative along the curve of the reading of `V` in the chart at `x`, where the base set
of the trivialization at `x` contains `γ t`: the product rule for the reading in the chart at `γ t`
and the tangent coordinate change, whose inhomogeneous term is the derivative of the coordinate
change applied to the fixed vector `V t` in the chart at `γ t`. -/
theorem derivWithin_sectionCoord_eq {x : M} {s : Set 𝕜} {t : 𝕜}
    (hx : γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet) (hu : UniqueDiffWithinAt 𝕜 s t)
    (hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t)
    (hV : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ V (γ t)) s t) :
    derivWithin (sectionCoord 𝕜 (F := E) γ V x) s t
      = mvfderiv I (fun z ↦ tangentCoordChange I (γ t) x z
          (sectionCoord 𝕜 (F := E) γ V (γ t) t)) (γ t) (curveVelocityWithin I γ s t)
        + tangentCoordChange I (γ t) x (γ t)
            (derivWithin (sectionCoord 𝕜 (F := E) γ V (γ t)) s t) := by
  have hγ' : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (curveVelocityWithin I γ s t)) :=
    hasMFDerivWithinAt_curveVelocityWithin hγ
  have hc0 : γ t ∈ (trivializationAt E (TangentSpace I) (γ t)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hxsrc : γ t ∈ (extChartAt I x).source := by rwa [extChartAt_source]
  have hAmd : MDifferentiableAt I 𝓘(𝕜, E →L[𝕜] E) (tangentCoordChange I (γ t) x) (γ t) := by
    have : IsManifold I (1 + 1) M := inferInstanceAs (IsManifold I 2 M)
    exact (contMDiffAt_tangentCoordChange (I := I) (n := 1) (x := γ t) (y := x)
      hxsrc).mdifferentiableAt one_ne_zero
  have hAderiv : HasDerivWithinAt (fun r ↦ tangentCoordChange I (γ t) x (γ r))
      (mvfderiv I (tangentCoordChange I (γ t) x) (γ t) (curveVelocityWithin I γ s t)) s t :=
    hasDerivWithinAt_comp_curve hAmd hγ'
  rw [mvfderiv_clm_apply_const hAmd]
  exact ((hAderiv.clm_apply hV.hasDerivWithinAt).congr_of_eventuallyEq
    (sectionCoord_eventuallyEq_coordChange γ V hγ.continuousWithinAt hc0 hx)
    (sectionCoord_coordChange γ V hc0 hx)).derivWithin hu

end CoordChangeDeriv

/-! ### Transport by the differential of a map -/

section Map

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I 2 M] [IsManifold J 2 N] {f : M → N} {n : WithTop ℕ∞}

variable {γ V}

/-- The differential of a map which is `C^n` at `γ t`, with `2 ≤ n`, carries a tangent field
along `γ` that is differentiable in local coordinates to a tangent field along `f ∘ γ` that is
differentiable in local coordinates. -/
theorem _root_.ContMDiffAt.differentiableWithinAt_sectionCoord_mfderiv {s : Set 𝕜} {t : 𝕜}
    (hf : ContMDiffAt I J n f (γ t)) (hn : 2 ≤ n)
    (hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t)
    (hV : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ V (γ t)) s t) :
    DifferentiableWithinAt 𝕜
      (sectionCoord 𝕜 (F := F) (f ∘ γ) (fun r ↦ mfderiv I J f (γ r) (V r)) (f (γ t))) s t := by
  let e := trivializationAt E (TangentSpace I) (γ t)
  have hbase : γ t ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hnear : ∀ᶠ r in 𝓝[s] t, γ r ∈ e.baseSet :=
    hγ.continuousWithinAt.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hbase)
  have hcoord : DifferentiableWithinAt 𝕜
      (fun r ↦ (e (TotalSpace.mk' E (γ r) (V r))).2) s t := by
    apply hV.congr_of_eventuallyEq
    · filter_upwards [hnear] with r hr
      rw [sectionCoord_apply,
        Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) e hr]
    · rw [sectionCoord_apply,
        Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) e hbase]
  have htotal : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I.tangent
      (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s t := by
    rw [e.mdifferentiableWithinAt_totalSpace_iff I]
    · exact ⟨hγ, mdifferentiableWithinAt_iff_differentiableWithinAt.mpr hcoord⟩
    · exact (Bundle.Trivialization.mem_source e).2 hbase
  exact differentiableWithinAt_sectionCoord (f ∘ γ)
    (fun r ↦ mfderiv I J f (γ r) (V r)) (hf.mdifferentiableWithinAt_totalSpace_mfderiv hn htotal)
    (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f (γ t)))

/-- The unrestricted form of `ContMDiffAt.differentiableWithinAt_sectionCoord_mfderiv`. -/
theorem _root_.ContMDiffAt.differentiableAt_sectionCoord_mfderiv {t : 𝕜}
    (hf : ContMDiffAt I J n f (γ t)) (hn : 2 ≤ n)
    (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t)
    (hV : DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := E) γ V (γ t)) t) :
    DifferentiableAt 𝕜
      (sectionCoord 𝕜 (F := F) (f ∘ γ) (fun r ↦ mfderiv I J f (γ r) (V r)) (f (γ t))) t := by
  rw [← differentiableWithinAt_univ]
  exact hf.differentiableWithinAt_sectionCoord_mfderiv hn hγ.mdifferentiableWithinAt
    hV.differentiableWithinAt

/-- **The differential of a map applied to a tangent field at its zero.** Let `f` be `C^n` at
`γ t`, with `1 ≤ n`, and let `V` be a tangent field along a curve `γ` continuous within `s` at `t`,
vanishing at `t`, whose reading in the trivialization at `γ t` has derivative `w` within `s` at
`t`. Then the reading of the field `df (V)` along `f ∘ γ` in the trivialization at `f (γ t)` has
derivative `df_{γ t} w` within `s` at `t`: since `V t = 0`, the variation of the differentials
`df_{γ r}` between the two trivializations does not contribute, so only continuity of `df` is
needed. -/
theorem _root_.ContMDiffAt.hasDerivWithinAt_sectionCoord_mfderiv_of_eq_zero {s : Set 𝕜} {t : 𝕜}
    {w : E} (hf : ContMDiffAt I J n f (γ t)) (hn : 1 ≤ n) (hγ : ContinuousWithinAt γ s t)
    (hV : HasDerivWithinAt (sectionCoord 𝕜 (F := E) γ V (γ t)) w s t) (hzero : V t = 0) :
    HasDerivWithinAt
      (sectionCoord 𝕜 (F := F) (f ∘ γ) (fun r ↦ mfderiv I J f (γ r) (V r)) (f (γ t)))
      (mfderiv I J f (γ t) w) s t := by
  let e := trivializationAt E (TangentSpace I) (γ t)
  let e' := trivializationAt F (TangentSpace J) (f (γ t))
  -- The differentials of `f` read between the trivializations at `γ t` and at `f (γ t)`.
  let c : 𝕜 → E →L[𝕜] F := fun r ↦ inTangentCoordinates I J id f (mfderiv I J f) (γ t) (γ r)
  have hc : ContinuousWithinAt c s t :=
    (hf.mfderiv_const (m := 0) (by simpa using hn)).continuousAt.comp_continuousWithinAt hγ
  have hd := (hV.hasFDerivWithinAt.clm_apply_of_eq_zero hc
    (by simp only [sectionCoord_apply, hzero, map_zero])).hasDerivWithinAt
  -- Over their own base points both trivializations are the identity, so `c t` is `df_{γ t}`.
  have hct : c t w = mfderiv I J f (γ t) w :=
    (congrArg (fun x ↦ e'.continuousLinearMapAt 𝕜 (f (γ t)) (mfderiv I J f (γ t) x))
      (symmL_trivializationAt_self (γ t) w)).trans
      (continuousLinearMapAt_trivializationAt_self _ _)
  -- Where `γ r` lies in the base set at `γ t`, the reading of `df (V r)` is `c r` applied to the
  -- reading of `V r`.
  have hread (r : 𝕜) (hr : γ r ∈ e.baseSet) :
      sectionCoord 𝕜 (F := F) (f ∘ γ) (fun r ↦ mfderiv I J f (γ r) (V r)) (f (γ t)) r =
        c r (sectionCoord 𝕜 (F := E) γ V (γ t) r) := by
    simp only [sectionCoord_apply]
    exact congrArg (fun x ↦ e'.continuousLinearMapAt 𝕜 (f (γ r)) (mfderiv I J f (γ r) x))
      (e.symmL_continuousLinearMapAt hr (V r)).symm
  have hbase : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  exact (hd.congr_deriv ((congrArg (c t) (one_smul 𝕜 w)).trans hct)).congr_of_eventuallyEq
    (eventually_of_mem (hγ (e.open_baseSet.mem_nhds hbase)) hread) (hread t hbase)

/-- The unrestricted form of `ContMDiffAt.hasDerivWithinAt_sectionCoord_mfderiv_of_eq_zero`. -/
theorem _root_.ContMDiffAt.hasDerivAt_sectionCoord_mfderiv_of_eq_zero {t : 𝕜} {w : E}
    (hf : ContMDiffAt I J n f (γ t)) (hn : 1 ≤ n) (hγ : ContinuousAt γ t)
    (hV : HasDerivAt (sectionCoord 𝕜 (F := E) γ V (γ t)) w t) (hzero : V t = 0) :
    HasDerivAt
      (sectionCoord 𝕜 (F := F) (f ∘ γ) (fun r ↦ mfderiv I J f (γ r) (V r)) (f (γ t)))
      (mfderiv I J f (γ t) w) t := by
  exact (hf.hasDerivWithinAt_sectionCoord_mfderiv_of_eq_zero (s := Set.univ) hn
    hγ.continuousWithinAt hV.hasDerivWithinAt hzero).hasDerivAt univ_mem

end Map

end TauCeti.Manifold
