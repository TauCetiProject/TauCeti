/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Interval

/-!
# Flows depend only on the field near a trajectory

Let `v` be a `C¹` vector field on a Hausdorff manifold. If `w` agrees with `v` along a trajectory
of `v`, the trajectory solves the equation of `w` too. If `w` is `C¹` at those points, uniqueness
identifies the trajectory with the restriction of the maximal trajectory of `w` through the same
point (`TauCeti.flowOf_eq_of_forall_mem_Ioo`). In particular, agreement on an open set containing
a closed trajectory segment suffices without any regularity of `w` outside that open set
(`TauCeti.flowOf_eq_of_eqOn`).

There is another way to establish uniqueness in the source. If a differentiable injection
on the open set relates the field to a field that is `C¹` along the mapped trajectory,
`IsMIntegralCurveOn.flowOf_eq_of_injOn` identifies the original trajectory with the flow.
In particular, a change of coordinates sending a family of curves to translations suffices
(`TauCeti.flowOf_eq_of_eqOn_of_straightening`). Only the equations inside the open set
are needed, and it suffices to verify the translation identity near time zero.

Now suppose the manifold is boundaryless and the model space is complete.
If `w` agrees with `v` on an open set `U`
containing the trajectory of `x` from time `0` to time `t`, the same holds for all initial points
and times near `(t, x)`, because the trajectories of nearby points stay in `U` for nearby times
(`TauCeti.eventually_flowOf_eq_of_eqOn`).

These statements are what makes compactly supported perturbations of a vector field local. The
local objects built from the flow near a trajectory segment depend only on the field near it:
hitting times and transitions (`TauCeti.flowHittingTime_eventuallyEq_of_eqOn` and
`TauCeti.flowTransition_eventuallyEq_of_eqOn` in `TauCeti.Geometry.Manifold.Flow.HittingTime`),
transitions whose last leg runs where the fields agree
(`TauCeti.flowTransition_eventuallyEq_comp_of_eqOn` in
`TauCeti.Geometry.Manifold.Flow.Transition`), and linearized return maps of closed orbits
(`TauCeti.returnDerivative_eq_of_eqOn` in `TauCeti.Geometry.Manifold.Flow.Return.Derivative`).

## Main results

* `TauCeti.flowOf_eq_of_forall_mem_Ioo`: a trajectory of `v` along which `w = v` is a trajectory
  of `w`.
  It suffices that `w` is `C¹` along that trajectory on an open interval containing zero.
* `TauCeti.flowOf_eq_of_forall_mem_Icc_eq`: fields agreeing along a closed orbit have the same
  trajectory there.
  Agreement and regularity for one period suffice for equality at all times.
* `TauCeti.flowOf_eq_of_eqOn`: fields agreeing on an open set containing the trajectory
  of `x` from time `0` to `t` have the same flow at `(t, x)`.

* `TauCeti.eventually_flowOf_eq_of_eqOn_of_continuousAt`: for fixed time, joint continuity
  along the segment and existence at nearby initial points give agreement nearby.

On a boundaryless manifold with complete model space there are also neighbourhood results.

* `TauCeti.eventually_mem_flowDomain_and_mapsTo_flowOf`: the trajectories of the points near a
  trajectory segment inside an open set stay in it.
* `TauCeti.eventually_flowOf_eq_of_eqOn`: agreement of the fields around the segment gives
  agreement of the flows on a neighbourhood of `(t, x)`.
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

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M]
  {v w : (x : M) → TangentSpace I x} {U : Set M} {x : M} {t : ℝ}

section Straightening

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

omit [IsManifold I 1 M] in
/-- An integral curve inside an open set is the selected flow there when a differentiable
injection on the set carries its field to a field with local uniqueness. Only the target field
must be C¹, along the image of the curve. Only the source must be Hausdorff. -/
theorem _root_.IsMIntegralCurveOn.flowOf_eq_of_injOn [IsManifold I' 1 M']
    {γ : ℝ → M} {l r : ℝ} {X : (x : M) → TangentSpace I x}
    {Y : (y : M') → TangentSpace I' y} {V : Set M} {f : M → M'}
    (hγ : IsMIntegralCurveOn γ X (Ioo l r)) (h0 : (0 : ℝ) ∈ Ioo l r) (hγ0 : γ 0 = x)
    (ht : t ∈ Ioo l r) (hV : IsOpen V) (hγV : MapsTo γ (Ioo l r) V) (hinj : InjOn f V)
    (hf : ∀ z ∈ V, MDifferentiableAt I I' f z)
    (hXY : ∀ z ∈ V, mfderiv I I' f z (X z) = Y (f z))
    (hY : ∀ s ∈ Ioo l r, CMDiffAt 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')) (f (γ s))) :
    (t, x) ∈ flowDomain X ∧ flowOf X t x = γ t := by
  have hη := hγ.map_of_mfderiv_eq (fun _ hw ↦ hf _ (hγV hw)) (fun _ hw ↦ hXY _ (hγV hw))
  have htx := hγ.subset_maximalIntegralCurveInterval h0 hγ0 ht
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
    have hnear : ∀ᶠ w in 𝓝 (s : ℝ), δ w ∈ V :=
      (hδ.continuousOn.continuousAt (Ioo_mem_nhds s.property.2.1 s.property.2.2)).eventually
        (hV.mem_nhds (hs.symm ▸ hγV s.property.1))
    obtain ⟨c, d, hcd, hsub'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem (hU.mem_nhds s.property) hnear)
    have hd (w : ℝ) (hw : w ∈ Ioo c d) : δ w ∈ V := (hsub' hw).2
    have hδ' := (hδ.mono fun _ hw ↦ (hsub' hw).1.2).map_of_mfderiv_eq
      (fun w hw ↦ hf _ (hd w hw)) (fun w hw ↦ hXY _ (hd w hw))
    have hEq := (hη.mono fun _ hw ↦ (hsub' hw).1.1).eventuallyEq_of_isPreconnected hδ'
      isPreconnected_Ioo hcd (hY s s.property.1) (congrArg f hs.symm)
    rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hcd)] at hEq
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (inter_mem (isOpen_Ioo.mem_nhds hcd) hEq)] with w hw
    exact hinj (hd w hw.1) (hγV (hsub' hw.1).1.1) hw.2.symm
  have hall := IsClopen.eq_univ ⟨hc, ho⟩ ⟨⟨0, h0, ha⟩, hδ0.trans hγ0.symm⟩
  exact he.trans (Set.eq_univ_iff_forall.mp hall ⟨t, ht, hb⟩)

/-- If a differentiable injection straightens a family of integral curves into translations,
the selected flow of any field agreeing on an open set follows those curves as long as they
stay in the set. No regularity of either field is needed. -/
theorem flowOf_eq_of_eqOn_of_straightening {v w : E → E} {φ : ℝ → E → E}
    {f : E → E'} {u : E'} {z : E} {V : Set E}
    (hφ : ∀ y ∈ V, ∀ s, φ s y ∈ V → HasDerivAt (fun r ↦ φ r y) (v (φ s y)) s)
    (h0 : ∀ y, φ 0 y = y) (hf : ∀ y ∈ V, DifferentiableAt ℝ f y) (hi : InjOn f V)
    (he : ∀ y ∈ V, ∀ᶠ s in 𝓝 0, f (φ s y) = f y + s • u)
    (hV : IsOpen V) (hw : EqOn w v V) (hz : ∀ s ∈ uIcc 0 t, φ s z ∈ V) :
    (t, z) ∈ flowDomain (I := 𝓘(ℝ, E)) w ∧ flowOf (I := 𝓘(ℝ, E)) w t z = φ t z := by
  have hz₀ : z ∈ V := h0 z ▸ hz 0 left_mem_uIcc
  have hS : IsOpen {s | φ s z ∈ V} := isOpen_iff_mem_nhds.mpr fun s hs ↦
    (hφ z hz₀ s hs).continuousAt.eventually (hV.mem_nhds hs)
  obtain ⟨l, r, hseg, hstay⟩ := hS.exists_Ioo_subset_of_uIcc_subset fun s hs ↦ hz s hs
  have hγ : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) (fun s ↦ φ s z) w (Ioo l r) := by
    apply isMIntegralCurveOn_iff_isIntegralCurveOn.mpr
    intro s hs
    exact ((hφ z hz₀ s (hstay hs)).congr_deriv (hw (hstay hs)).symm).hasDerivWithinAt
  refine hγ.flowOf_eq_of_injOn (hseg left_mem_uIcc) (h0 z) (hseg right_mem_uIcc) hV
    (fun s hs ↦ hstay hs) hi (fun y hy ↦ (hf y hy).mdifferentiableAt) (Y := fun _ ↦ u) ?_
    (fun _ _ ↦ (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).contMDiffAt)
  intro y hy
  have hfy : HasFDerivAt f (fderiv ℝ f y) (φ 0 y) := by
    rw [h0]
    exact (hf y hy).hasFDerivAt
  have hD := hfy.comp_hasDerivAt (0 : ℝ) (hφ y hy 0 (by rwa [h0]))
  rw [h0] at hD
  rw [mfderiv_eq_fderiv, hw hy]
  change fderiv ℝ f y (v y) = u
  have ha : HasDerivAt (fun s : ℝ ↦ f y + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (f y)
  exact hD.unique (ha.congr_of_eventuallyEq (he y hy))

end Straightening

/-- **A trajectory along which two fields agree.** Suppose the flow of a `C¹` field `v` through
`x` is defined on an open interval containing zero. If `w` agrees with `v` and is `C¹` at every
point of this trajectory, the flow of `w` through `x` exists and agrees with it on the interval. -/
theorem flowOf_eq_of_forall_mem_Ioo (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {a b : ℝ} (hw : ∀ s ∈ Ioo a b,
      CMDiffAt 1 (fun y ↦ (⟨y, w y⟩ : TangentBundle I M)) (flowOf v s x))
    (h0 : (0 : ℝ) ∈ Ioo a b)
    (hdom : ∀ s ∈ Ioo a b, (s, x) ∈ flowDomain v)
    (hvw : ∀ s ∈ Ioo a b, w (flowOf v s x) = v (flowOf v s x)) (ht : t ∈ Ioo a b) :
    (t, x) ∈ flowDomain w ∧ flowOf w t x = flowOf v t x := by
  have hγ : IsMIntegralCurveOn (fun s ↦ flowOf v s x) w (Ioo a b) := fun s hs ↦ by
    simpa only [hvw s hs] using (isMIntegralCurveOn_flowOf hv x).mono hdom s hs
  have htw := hγ.subset_maximalIntegralCurveInterval h0 (flowOf_zero v x) ht
  refine ⟨mem_flowDomain.mpr htw, ?_⟩
  rw [flowOf_apply]
  exact hγ.eqOn_maximalIntegralCurve_of_contMDiffAt isPreconnected_Ioo
    (fun s hs ↦ hw s hs.1) h0 (flowOf_zero v x) ⟨ht, htw⟩

/-- **Fields agreeing along a closed orbit.** Suppose the flow of a `C¹` field `v` through `x`
returns to `x` at time `T₀ > 0`. If `w` agrees with `v` and is `C¹` at the points of this orbit
for times in `[0, T₀]`, the flow of `w` through `x` exists and agrees with it for all time. -/
theorem flowOf_eq_of_forall_mem_Icc_eq (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {T₀ : ℝ} (hw : ∀ s ∈ Icc 0 T₀,
      CMDiffAt 1 (fun y ↦ (⟨y, w y⟩ : TangentBundle I M)) (flowOf v s x)) (hT₀ : 0 < T₀)
    (hP : (T₀, x) ∈ flowDomain v) (hx : flowOf v T₀ x = x)
    (hvw : ∀ s ∈ Icc 0 T₀, w (flowOf v s x) = v (flowOf v s x)) (t : ℝ) :
    (t, x) ∈ flowDomain w ∧ flowOf w t x = flowOf v t x := by
  have horbit := mapsTo_flowOf_univ hv hT₀ hP hx
    (K := {p | CMDiffAt 1 (fun y ↦ (⟨y, w y⟩ : TangentBundle I M)) p ∧ w p = v p})
    (fun _ hr ↦ ⟨hw _ hr, hvw _ hr⟩)
  obtain ⟨a, b, hseg, -⟩ := isOpen_univ.exists_Ioo_subset_of_uIcc_subset
    (subset_univ (uIcc 0 t))
  exact flowOf_eq_of_forall_mem_Ioo hv (fun s _ ↦ (horbit (mem_univ s)).1) (hseg left_mem_uIcc)
    (fun s _ ↦ mem_flowDomain_of_flowOf_eq_of_ne_zero hP hx hT₀.ne' s)
    (fun s _ ↦ (horbit (mem_univ s)).2) (hseg right_mem_uIcc)

/-- Let `w` agree with `v` on an open set `U` containing the trajectory of `x` under `v` from
time `0` to time `t`. Then the flow of `w` is defined at `(t, x)` and equals the flow of `v`. -/
theorem flowOf_eq_of_eqOn
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hU : IsOpen U) (hvw : EqOn w v U)
    (ht : (t, x) ∈ flowDomain v)
    (htU : MapsTo (fun s ↦ flowOf v s x) (uIcc 0 t) U) :
    (t, x) ∈ flowDomain w ∧ flowOf w t x = flowOf v t x := by
  have hstay := (isMIntegralCurveOn_flowOf hv x).continuousOn.isOpen_inter_preimage
    (isOpen_setOf_mem_flowDomain_left v x) hU
  obtain ⟨a, b, hseg, hab⟩ := hstay.exists_Ioo_subset_of_uIcc_subset
    (fun s hs ↦ ⟨uIcc_subset_setOf_mem_flowDomain ht hs, htU hs⟩)
  refine flowOf_eq_of_forall_mem_Ioo hv ?_ (hseg left_mem_uIcc)
    (fun _ hs ↦ (hab hs).1) (fun _ hs ↦ hvw (hab hs).2) (hseg right_mem_uIcc)
  intro s hs
  apply (hv _).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds (hab hs).2] with y hy using by rw [hvw hy]

omit [T2Space M] [IsManifold I 1 M] in
/-- A continuous family of curves computes a fixed time map near `x` if it does so
for nearby initial points whenever the corresponding curve stays in an open set. Joint
continuity is only needed along the given segment. -/
theorem eventually_flowOf_eq_of_mapsTo {φ : ℝ → M → M} (hU : IsOpen U)
    (h : ∀ᶠ y in 𝓝 x, MapsTo (fun s ↦ φ s y) (uIcc 0 t) U →
      (t, y) ∈ flowDomain w ∧ flowOf w t y = φ t y)
    (hc : ∀ s ∈ uIcc 0 t, ContinuousAt (fun q : M × ℝ ↦ φ q.2 q.1) (x, s))
    (htU : MapsTo (fun s ↦ φ s x) (uIcc 0 t) U) :
    ∀ᶠ y in 𝓝 x, (t, y) ∈ flowDomain w ∧ flowOf w t y = φ t y := by
  have hev : ∀ᶠ y in 𝓝 x, ∀ s ∈ uIcc 0 t, φ s y ∈ U :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun s hs ↦
      (hc s hs).eventually (hU.mem_nhds (htU hs))
  filter_upwards [h, hev] with y hy hyU using hy (fun s hs ↦ hyU s hs)

/-- **Fixed-time locality of the flow.** If the reference flow is jointly continuous at each
point of a trajectory segment and exists up to time `t` from nearby points, any field agreeing
with the reference field on an open set around the segment has the same time map nearby. -/
theorem eventually_flowOf_eq_of_eqOn_of_continuousAt
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hU : IsOpen U) (hvw : EqOn w v U) (ht : ∀ᶠ y in 𝓝 x, (t, y) ∈ flowDomain v)
    (hc : ∀ s ∈ uIcc 0 t, ContinuousAt (fun q : M × ℝ ↦ flowOf v q.2 q.1) (x, s))
    (htU : MapsTo (fun s ↦ flowOf v s x) (uIcc 0 t) U) :
    ∀ᶠ y in 𝓝 x, (t, y) ∈ flowDomain w ∧ flowOf w t y = flowOf v t y :=
  eventually_flowOf_eq_of_mapsTo hU
    (ht.mono fun _ hy ↦ flowOf_eq_of_eqOn hv hU hvw hy) hc htU

variable [BoundarylessManifold I M]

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
include hv hU hvw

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
  exact flowOf_eq_of_eqOn hv hU hvw (hO' _ hy₁).1 fun s hs ↦
    (hO' s (ordConnected_Ioo.uIcc_subset h0 hy₁ hs)).2

include hw in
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
  have h := eventually_flowOf_eq_of_eqOn hv hU hvw ht htU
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
