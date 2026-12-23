/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Topology.Connected.Clopen

/-!
# Flows depend only on the field near a trajectory

Let `v` and `w` be `C¹` vector fields on a Hausdorff boundaryless manifold. If `w` agrees with
`v` at the points of a trajectory of `v`, then this trajectory is also a trajectory of `w`, since
it solves the same equation, and so by uniqueness it is the maximal trajectory of `w` through the
same point (`TauCeti.flowOf_eq_of_forall_mem_Ioo`). If `w` agrees with `v` on an open set `U`
containing the trajectory of `x` from time `0` to time `t`, the same holds for all initial points
and times near `(t, x)`, because the trajectories of nearby points stay in `U` for nearby times
(`TauCeti.eventually_flowOf_eq_of_eqOn`).

When the selected flow stays in an open set where the field is `C¹`, all integral curves with
the same initial value stay there over the same time segment
(`IsMIntegralCurveOn.mapsTo_of_mapsTo_flowOf`).

A differentiable map can also transfer uniqueness from a field that is `C¹` along the image
of the trajectory, even for a discontinuous source field. Local injectivity along the segment
suffices. Only the source needs to be Hausdorff.

These statements make compactly supported perturbations of a vector field local. The
local objects built from the flow near a trajectory segment depend only on the field near it:
hitting times and transitions (`TauCeti.flowHittingTime_eventuallyEq_of_eqOn` and
`TauCeti.flowTransition_eventuallyEq_of_eqOn` in `TauCeti.Geometry.Manifold.Flow.HittingTime`),
transitions whose last leg runs where the fields agree
(`TauCeti.flowTransition_eventuallyEq_comp_of_eqOn` in
`TauCeti.Geometry.Manifold.Flow.Transition`), and linearized return maps of closed orbits
(`TauCeti.returnDerivative_eq_of_eqOn` in `TauCeti.Geometry.Manifold.Flow.Return.Derivative`).

## Main results

* `IsMIntegralCurveOn.flowOf_eq_of_locallyInjective`: a locally injective map relating two fields
  transfers uniqueness along a trajectory segment from the target to the source.
* `TauCeti.flowOf_eq_of_eqOn_of_straightening`: a locally injective differentiable map
  that turns model curves into translations near time zero identifies the flow of any field
  agreeing with the model on the open set.
* `TauCeti.flowOf_eq_of_forall_mem_Ioo`: a trajectory of `v` along which `w = v` is a trajectory
  of `w`.
* `TauCeti.flowOf_eq_of_forall_mem_Icc_eq`: fields agreeing along a closed orbit have the same
  trajectory there.
* `TauCeti.eventually_mem_flowDomain_and_mapsTo_flowOf`: the trajectories of the points near a
  trajectory segment inside an open set stay in it.
* `TauCeti.flowOf_eq_of_eqOn`, `TauCeti.eventually_flowOf_eq_of_eqOn`: the flows of fields
  agreeing on an open set containing the trajectory of `x` from time `0` to `t` agree at `(t, x)`
  and on a neighbourhood of `(t, x)`.
* `TauCeti.mfderiv_flowOf_add_eq_of_eqOn`: after reaching the trajectory at time `τ`, the flow of
  `w` continues as the flow of `v`, and the derivatives of the time maps compose accordingly.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 9 (uniqueness of integral curves and the fundamental theorem on flows).
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §§3–4
  (local perturbations of closed orbits in the proof of the Kupka–Smale theorem).
* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2.
-/

public section

noncomputable section

open Function Manifold Set Filter
open scoped Manifold Topology

section Straightening

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {x : M} {t : ℝ}

/-- If the selected flow stays in an open set on which the field is C¹, every integral
curve through the same initial point stays there for the same times. At a first exit, uniqueness
before the exit and continuity at the endpoint would put the exit point back in the set. -/
theorem IsMIntegralCurveOn.mapsTo_of_mapsTo_flowOf [T2Space M] [IsManifold I 1 M]
    {Y : (x : M) → TangentSpace I x} {η : ℝ → M} {V : Set M}
    (hη : IsMIntegralCurveOn η Y (uIcc 0 t)) (hη0 : η 0 = x)
    (hV : IsOpen V) (hY : ContMDiffOn I I.tangent 1 (T% Y) V) (ht : (t, x) ∈ flowDomain Y)
    (htarget : MapsTo (fun s ↦ flowOf Y s x) (uIcc 0 t) V) : MapsTo η (uIcc 0 t) V := by
  have hx : x ∈ V := by simpa using htarget left_mem_uIcc
  -- Minimize the absolute time outside `V` to cover either direction of travel.
  intro r hr
  by_contra hbad
  have hC : IsCompact (uIcc 0 t ∩ η ⁻¹' Vᶜ) :=
    isCompact_uIcc.of_isClosed_subset (hη.continuousOn.preimage_isClosed_of_isClosed
      isClosed_uIcc hV.isClosed_compl) inter_subset_left
  obtain ⟨s, ⟨hs, hsV⟩, hmin⟩ := hC.exists_isMinOn ⟨r, hr, hbad⟩ continuous_abs.continuousOn
  have hs0 : s ≠ 0 := fun h ↦ hsV (by rw [h, hη0]; exact hx)
  set J := uIcc 0 s \ {s} with hJdef
  have hJ : IsPreconnected J ∧ closure J = uIcc 0 s := by
    rcases lt_or_gt_of_ne hs0 with h | h
    · rw [hJdef, uIcc_of_ge h.le, Icc_sdiff_left, closure_Ioc h.ne]
      exact ⟨isPreconnected_Ioc, rfl⟩
    · rw [hJdef, uIcc_of_le h.le, Icc_sdiff_right, closure_Ico h.ne]
      exact ⟨isPreconnected_Ico, rfl⟩
  have hηV : MapsTo η J V := by
    intro w hw
    by_contra hn
    have hle : |s| ≤ |w| := hmin ⟨uIcc_subset_uIcc_left hs hw.1, hn⟩
    simp only [J, Set.mem_sdiff, mem_uIcc, mem_singleton_iff] at hw
    grind [abs_eq_max_neg]
  obtain ⟨δ, c, d, hδ, hδ0, hc, hd, hval⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq
      (mem_flowDomain.mp (uIcc_subset_setOf_mem_flowDomain ht hs))
  have hη' := hη.mono (uIcc_subset_uIcc_left hs)
  have hδ' := hδ.mono (ordConnected_Ioo.uIcc_subset hc hd)
  have heq : EqOn η δ J := (hη'.mono sdiff_subset).eqOn_of_isPreconnected
    (hδ'.mono sdiff_subset) hJ.1 ⟨left_mem_uIcc, Ne.symm hs0⟩
    (fun _ hw ↦ hY.contMDiffAt (hV.mem_nhds (hηV hw))) (hη0.trans hδ0.symm)
  have hclosed := isClosed_uIcc.isClosed_eq hη'.continuousOn hδ'.continuousOn
  have hend : closure J ⊆ {w ∈ uIcc 0 s | η w = δ w} :=
    closure_minimal (fun _ hw ↦ ⟨hw.1, heq hw⟩) hclosed
  rw [hJ.2] at hend
  exact hsV (by rw [(hend right_mem_uIcc).2, ← hval, ← flowOf_apply]; exact htarget hs)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- An integral curve segment inside an open set is the selected flow there when a differentiable
map on the set carries its field to a field with local uniqueness. The map need only be locally
injective along the segment. Only the target field must be C¹ along the image of the curve,
and only the source must be Hausdorff. -/
theorem IsMIntegralCurveOn.flowOf_eq_of_locallyInjective [T2Space M] [IsManifold I' 1 M']
    {γ : ℝ → M} {l r : ℝ} {X : (x : M) → TangentSpace I x}
    {Y : (y : M') → TangentSpace I' y} {V : Set M} {f : M → M'}
    (hγ : IsMIntegralCurveOn γ X (Ioo l r)) (h0 : (0 : ℝ) ∈ Ioo l r) (hγ0 : γ 0 = x)
    (ht : t ∈ Ioo l r) (hV : IsOpen V) (hγV : MapsTo γ (uIcc 0 t) V)
    (hinj : ∀ s ∈ uIcc 0 t, ∃ U ∈ 𝓝 (γ s), InjOn f U)
    (hf : ∀ z ∈ V, MDifferentiableAt I I' f z)
    (hXY : ∀ z ∈ V, mfderiv I I' f z (X z) = Y (f z))
    (hY : ∀ s ∈ uIcc 0 t, CMDiffAt 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')) (f (γ s))) :
    (t, x) ∈ flowDomain X ∧ flowOf X t x = γ t := by
  have htx := hγ.subset_maximalIntegralCurveInterval h0 hγ0 ht
  refine ⟨mem_flowDomain.mpr htx, ?_⟩
  rw [flowOf_apply]
  obtain ⟨δ, a, b, hδ, hδ0, ha, hb, he⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq htx
  have hsub := ordConnected_Ioo.uIcc_subset h0 ht
  have hsub' := ordConnected_Ioo.uIcc_subset ha hb
  -- Near a meeting time both curves stay in the source. Their images solve the same equation
  -- for `Y`, so the meeting times form an open and closed subset of the segment.
  have hc := isClosed_uIcc.isClosed_eq (hδ.continuousOn.mono hsub') (hγ.continuousOn.mono hsub)
  suffices h : uIcc 0 t ⊆ {s ∈ uIcc 0 t | δ s = γ s} from he.trans (h right_mem_uIcc).2
  refine isPreconnected_uIcc.subset_of_mem_nhdsWithin hc ?_
    ⟨0, left_mem_uIcc, left_mem_uIcc, hδ0.trans hγ0.symm⟩
  rintro s ⟨hs, _, heq⟩
  obtain ⟨U, hU, hi⟩ := hinj s hs
  have hγs := hγ.continuousOn.continuousAt (isOpen_Ioo.mem_nhds (hsub hs))
  have hδs := hδ.continuousOn.continuousAt (isOpen_Ioo.mem_nhds (hsub' hs))
  have hUV := inter_mem hU (hV.mem_nhds (hγV hs))
  obtain ⟨c, d, hcd, hsub''⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (inter_mem (isOpen_Ioo.mem_nhds (hsub hs)) (hγs.preimage_mem_nhds hUV))
      (inter_mem (isOpen_Ioo.mem_nhds (hsub' hs)) (hδs.preimage_mem_nhds (heq.symm ▸ hUV))))
  have hγUV : MapsTo γ (Ioo c d) (U ∩ V) := fun _ hw ↦ (hsub'' hw).1.2
  have hδUV : MapsTo δ (Ioo c d) (U ∩ V) := fun _ hw ↦ (hsub'' hw).2.2
  have hγ' := (hγ.mono fun _ hw ↦ (hsub'' hw).1.1).map_of_mfderiv_eq
    (fun _ hw ↦ hf _ (hγUV hw).2) (fun _ hw ↦ hXY _ (hγUV hw).2)
  have hδ' := (hδ.mono fun _ hw ↦ (hsub'' hw).2.1).map_of_mfderiv_eq
    (fun _ hw ↦ hf _ (hδUV hw).2) (fun _ hw ↦ hXY _ (hδUV hw).2)
  have hEq := hγ'.eventuallyEq_of_isPreconnected hδ' isPreconnected_Ioo hcd
    (hY s hs) (congrArg f heq.symm)
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hcd)] at hEq
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hcd),
    nhdsWithin_le_nhds hEq] with w hw hws hwEq
  exact ⟨hw, hi (hδUV hws).1 (hγUV hws).1 hwEq.symm⟩

/-- Suppose a differentiable map `f` straightens curves with initial velocities `v y` into
translations near time zero for each `y ∈ V`. Only the curve from `z` must solve the model
equation near the segment from `0` to `t`. If this segment stays in the open set `V` and `f` is
locally injective along it, the curve gives the selected flow of any field agreeing with `v`
on `V`. Neither field needs to be C¹, and values outside the local time domains are irrelevant. -/
theorem TauCeti.flowOf_eq_of_eqOn_of_straightening {v w : E → E} {φ : ℝ → E → E}
    {f : E → E'} {u : E'} {z : E} {V : Set E}
    (hφ₀ : ∀ y ∈ V, HasDerivAt (fun r ↦ φ r y) (v y) 0)
    (hφ : ∀ s ∈ uIcc 0 t, IsIntegralCurveAt (fun r ↦ φ r z) (fun _ ↦ v) s)
    (h0 : ∀ y ∈ V, φ 0 y = y) (hf : ∀ y ∈ V, DifferentiableAt ℝ f y)
    (hi : ∀ s ∈ uIcc 0 t, ∃ U ∈ 𝓝 (φ s z), InjOn f U)
    (he : ∀ y ∈ V, ∀ᶠ s in 𝓝 0, f (φ s y) = f y + s • u)
    (hV : IsOpen V) (hw : EqOn w v V) (hz₀ : z ∈ V) (hz : ∀ s ∈ uIcc 0 t, φ s z ∈ V) :
    (t, z) ∈ flowDomain (I := 𝓘(ℝ, E)) w ∧ flowOf (I := 𝓘(ℝ, E)) w t z = φ t z := by
  -- Extend the segment only where the chosen curve still solves the equation for `w`.
  let S := {s | HasDerivAt (fun r ↦ φ r z) (w (φ s z)) s}
  have hS : uIcc 0 t ⊆ interior S := by
    intro s hs
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hφ s hs, (hφ s hs).continuousAt.eventually (hV.mem_nhds (hz s hs))]
      with r hr hrV
    exact hr.congr_deriv (hw hrV).symm
  obtain ⟨l, r, hseg, hsol⟩ := isOpen_interior.exists_Ioo_subset_of_uIcc_subset hS
  have hγ : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) (fun s ↦ φ s z) w (Ioo l r) :=
    isMIntegralCurveOn_iff_isIntegralCurveOn.mpr fun _ hs ↦
      HasDerivAt.hasDerivWithinAt (interior_subset (hsol hs))
  refine hγ.flowOf_eq_of_locallyInjective (hseg left_mem_uIcc) (h0 z hz₀) (hseg right_mem_uIcc) hV
    (fun s hs ↦ hz s hs) hi (fun y hy ↦ (hf y hy).mdifferentiableAt) (Y := fun _ ↦ u) ?_
    (fun _ _ ↦ (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).contMDiffAt)
  intro y hy
  have hD := (hf y hy).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hφ₀ y hy) (h0 y hy).symm
  refine ((hf y hy).hasFDerivAt.mfderiv_apply (w y)).trans ?_
  -- The vector `w y` has type `E`, definitionally the model tangent space at `y`.
  rw [NormedSpace.fromTangentSpace_symm_apply]
  erw [NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) y (w y), hw hy]
  have ha : HasDerivAt (fun s : ℝ ↦ f y + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (f y)
  exact hD.unique (ha.congr_of_eventuallyEq (he y hy))

/-- Suppose a curve stays in `U` from time zero to time `t` and its time coordinate
advances from `ℓ x` at unit speed. If `ℓ` is continuous at `x` and the profile `Ψ` is continuous
at the time coordinates in `U`, the profile increment is jointly continuous at `(x, s)` for
every duration `s` along the segment. -/
theorem Set.MapsTo.continuousAt_profile_sub {γ : ℝ → M} {U : Set M} {ℓ : M → ℝ} {Ψ : ℝ → ℝ}
    (hγ : MapsTo γ (uIcc 0 t) U) (hℓ : ContinuousAt ℓ x)
    (hclock : ∀ s ∈ uIcc 0 t, ℓ (γ s) = ℓ x + s) (hΨ : ∀ y ∈ U, ContinuousAt Ψ (ℓ y))
    {s : ℝ} (hs : s ∈ uIcc 0 t) :
    ContinuousAt (fun p : M × ℝ ↦ Ψ (ℓ p.1 + p.2) - Ψ (ℓ p.1)) (x, s) := by
  have h₀ : ContinuousAt Ψ (ℓ x) := by
    simpa only [hclock 0 left_mem_uIcc, add_zero] using hΨ _ (hγ left_mem_uIcc)
  have h₁ : ContinuousAt Ψ (ℓ x + s) := by
    simpa only [hclock s hs] using hΨ _ (hγ hs)
  fun_prop

end Straightening

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {v w : (x : M) → TangentSpace I x} {U : Set M} {x : M} {t : ℝ}

/-- **A trajectory along which two fields agree.** If `w` agrees with `v` at the points of the
trajectory of `x` under `v` for the times of an open interval around `0` on which this trajectory
is defined, then the trajectory of `x` under `w` is defined on that interval and equals it. -/
theorem flowOf_eq_of_forall_mem_Ioo (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hw : CMDiff 1 (fun y ↦ (⟨y, w y⟩ : TangentBundle I M))) {a b : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b)
    (hdom : ∀ s ∈ Ioo a b, (s, x) ∈ flowDomain v)
    (hvw : ∀ s ∈ Ioo a b, w (flowOf v s x) = v (flowOf v s x)) (ht : t ∈ Ioo a b) :
    (t, x) ∈ flowDomain w ∧ flowOf w t x = flowOf v t x := by
  have hγ : IsMIntegralCurveOn (fun s ↦ flowOf v s x) w (Ioo a b) := fun s hs ↦ by
    simpa only [hvw s hs] using (isMIntegralCurveOn_flowOf hv x).mono hdom s hs
  refine ⟨mem_flowDomain.mpr (hγ.subset_maximalIntegralCurveInterval h0 (flowOf_zero v x) ht), ?_⟩
  rw [flowOf_apply]
  exact hγ.eqOn_maximalIntegralCurve hw h0 (flowOf_zero v x) ht

/-- **Fields agreeing along a closed orbit.** If `x` returns to itself at time `T₀ > 0` and a `C¹`
field `w` agrees with `v` at the points `flowOf v s x`, `s ∈ [0, T₀]`, then the trajectory of `x`
under `w` is defined for all time and is the trajectory of `x` under `v`. -/
theorem flowOf_eq_of_forall_mem_Icc_eq (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hw : CMDiff 1 (fun y ↦ (⟨y, w y⟩ : TangentBundle I M))) {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hP : (T₀, x) ∈ flowDomain v) (hx : flowOf v T₀ x = x)
    (hvw : ∀ s ∈ Icc 0 T₀, w (flowOf v s x) = v (flowOf v s x)) (t : ℝ) :
    (t, x) ∈ flowDomain w ∧ flowOf w t x = flowOf v t x := by
  refine flowOf_eq_of_forall_mem_Ioo hv hw (a := -|t| - 1) (b := |t| + 1)
    ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
    (fun s _ ↦ mem_flowDomain_of_flowOf_eq_of_ne_zero hv hP hx hT₀.ne' s) (fun s _ ↦ ?_)
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  obtain ⟨r, hr, hsr⟩ := (periodic_flowOf_of_flowOf_eq hv hP hx).exists_mem_Ico₀ hT₀ s
  rw [hsr]
  exact hvw r (Ico_subset_Icc_self hr)

/-- **Trajectories near a trajectory segment stay in an open set.** On a complete model space, if
the trajectory of `q` under a `C¹` field is defined up to time `t` and stays in an open set `O` for
the times between `0` and `t`, then so do the trajectories of all points near `q`. -/
theorem eventually_mem_flowDomain_and_mapsTo_flowOf [CompleteSpace E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {O : Set M} (hO : IsOpen O) {q : M}
    (ht : (t, q) ∈ flowDomain v) (htO : MapsTo (fun s ↦ flowOf v s q) (uIcc 0 t) O) :
    ∀ᶠ y in 𝓝 q, (t, y) ∈ flowDomain v ∧ MapsTo (fun s ↦ flowOf v s y) (uIcc 0 t) O := by
  have hO' := isOpen_setOf_mem_flowDomain_and_flowOf_mem hv hO
  have hev : ∀ᶠ y in 𝓝 q, ∀ s ∈ uIcc 0 t, (s, y) ∈ flowDomain v ∧ flowOf v s y ∈ O :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun s hs ↦
      (continuous_swap.tendsto (q, s)).eventually
        (hO'.mem_nhds ⟨uIcc_subset_setOf_mem_flowDomain ht hs, htO hs⟩)
  filter_upwards [hev] with y hy
  exact ⟨(hy t right_mem_uIcc).1, fun s hs ↦ (hy s hs).2⟩

section Flow

variable [CompleteSpace E]
  (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
  (hw : CMDiff 1 (fun y ↦ (⟨y, w y⟩ : TangentBundle I M))) (hU : IsOpen U) (hvw : EqOn w v U)
include hv hw hU hvw

/-- **Flows of fields agreeing on an open set.** Let `w` agree with `v` on an open set `U`
containing the trajectory of `x` under `v` from time `0` to time `t`. Then, for all initial points
and times near `(t, x)`, the flow of `w` is defined and equals the flow of `v`. -/
theorem eventually_flowOf_eq_of_eqOn (ht : (t, x) ∈ flowDomain v)
    (htU : MapsTo (fun s ↦ flowOf v s x) (uIcc 0 t) U) :
    ∀ᶠ y in 𝓝 (t, x), y ∈ flowDomain w ∧ flowOf w y.1 y.2 = flowOf v y.1 y.2 := by
  -- The pairs whose `v`-trajectory point lies in `U` form an open set containing the segment
  -- `uIcc 0 t × {x}`; a product neighbourhood of the segment inside it contains a product of an
  -- open interval around `uIcc 0 t` and a neighbourhood of `x`.
  set O : Set (ℝ × M) := flowDomain v ∩ (fun y : ℝ × M ↦ flowOf v y.1 y.2) ⁻¹' U
  have hO : IsOpen O := isOpen_setOf_mem_flowDomain_and_flowOf_mem hv hU
  have hseg : uIcc 0 t ⊆ maximalIntegralCurveInterval v x :=
    ordConnected_maximalIntegralCurveInterval.uIcc_subset
      (mem_flowDomain.mp (mem_flowDomain_zero (hv x))) (mem_flowDomain.mp ht)
  have hsub : uIcc 0 t ×ˢ {x} ⊆ O := by
    rintro ⟨s, y⟩ ⟨hs, rfl⟩
    exact ⟨mem_flowDomain.mpr (hseg hs), htU hs⟩
  obtain ⟨u, V, hu, hV, hKu, hxV, huV⟩ :=
    generalized_tube_lemma isCompact_uIcc isCompact_singleton hO hsub
  -- Since `u` is open, it contains an open interval `Ioo a b` around `uIcc 0 t`.
  obtain ⟨a, b, hKab, hab⟩ := hu.exists_Ioo_subset_of_uIcc_subset hKu
  have h0 : (0 : ℝ) ∈ Ioo a b := hKab left_mem_uIcc
  have htab : t ∈ Ioo a b := hKab right_mem_uIcc
  filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds htab) (hV.mem_nhds (hxV rfl))]
    with y ⟨hy₁, hy₂⟩
  have hO' : ∀ s ∈ Ioo a b, (s, y.2) ∈ O := fun s hs ↦ huV ⟨hab hs, hy₂⟩
  exact flowOf_eq_of_forall_mem_Ioo hv hw h0 (fun s hs ↦ (hO' s hs).1)
    (fun s hs ↦ hvw (hO' s hs).2) hy₁

/-- Let `w` agree with `v` on an open set `U` containing the trajectory of `x` under `v` from
time `0` to time `t`. Then the flow of `w` is defined at `(t, x)` and equals the flow of `v`. -/
theorem flowOf_eq_of_eqOn (ht : (t, x) ∈ flowDomain v)
    (htU : MapsTo (fun s ↦ flowOf v s x) (uIcc 0 t) U) :
    (t, x) ∈ flowDomain w ∧ flowOf w t x = flowOf v t x :=
  (eventually_flowOf_eq_of_eqOn hv hw hU hvw ht htU).self_of_nhds

/-- **Flowing on along a segment where the fields agree.** Let `w` carry `p` to `x` at time `τ`,
and let `w` agree with `v` on an open set `U` containing the trajectory of `x` under `v` from time
`0` to time `t`. Then `w` carries `p` at time `τ + t` to the point `flowOf v t x`, and the
derivative of its time-`(τ + t)` map at `p` is that of its time-`τ` map followed by that of the
time-`t` map of `v` at `x`. -/
theorem mfderiv_flowOf_add_eq_of_eqOn {τ : ℝ} {p : M} (hτ : (τ, p) ∈ flowDomain w)
    (hx : flowOf w τ p = x) (ht : (t, x) ∈ flowDomain v)
    (htU : MapsTo (fun s ↦ flowOf v s x) (uIcc 0 t) U) :
    (τ + t, p) ∈ flowDomain w ∧ flowOf w (τ + t) p = flowOf v t x ∧
      ∀ ξ : TangentSpace I p,
        -- The tangent spaces at the two values are both the model space `E`.
        @Eq E (mfderiv I I (flowOf w (τ + t)) p ξ)
          (mfderiv I I (flowOf v t) x (mfderiv I I (flowOf w τ) p ξ)) := by
  have h := eventually_flowOf_eq_of_eqOn hv hw hU hvw ht htU
  obtain ⟨htw, hteq⟩ := h.self_of_nhds
  obtain ⟨hdom, hval⟩ := flowOf_add hw hτ (hx ▸ htw)
  refine ⟨hdom, by rw [← hval, hx, hteq], fun ξ ↦ ?_⟩
  -- Near `x` the time-`t` maps of `w` and `v` agree, so they have the same derivative at `x`.
  have hev : flowOf w t =ᶠ[𝓝 x] flowOf v t := by
    filter_upwards [((continuous_const.prodMk continuous_id).tendsto x).eventually h] with y hy
    exact hy.2
  rw [← mfderiv_flowOf_add_apply hw hτ hx htw ξ, hev.mfderiv_eq]
  -- `tangentSpaceCast` is the identity of the model space.
  rfl

end Flow

end TauCeti
