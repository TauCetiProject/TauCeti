/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.SingularSet
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import TauCeti.Analysis.Complex.Circle.Line
import TauCeti.Dynamics.Billiard.PolygonalTable.Measurable

/-!
# The billiard flow of a polygonal table

The billiard flow of a polygonal table `P` is the action of `ℝ` on the phase space `Z_P` that
moves a regular state along its trajectory for the time `t` and fixes every state of the singular
set `Σ` (`TauCeti.PolygonalTable.singularSet`). It is an `AddAction ℝ Z_P`, written
`t +ᵥ z`.

For `t ≥ 0` and a regular state `z`, the state `t +ᵥ z` is represented by the state reached at time
`t` by the trajectory of the inward representative of `z`
(`TauCeti.PolygonalTable.PhaseSpace.inwardRep_vadd`), and a state is determined by its inward
representative. For negative times the flow runs the trajectory of the time-reversed state:
`J (t +ᵥ z) = (-t) +ᵥ J z` for the time reversal `J(x, v) = (x, -v)`
(`TauCeti.PolygonalTable.PhaseSpace.flip_vadd`), so the flow is reversible. The group law of the
action combines the group law of forward trajectories
(`TauCeti.PolygonalTable.IsForwardRegular.trajectory_add`) with the fact that the reversed
trajectory runs back (`TauCeti.PolygonalTable.IsForwardRegular.trajectory_inwardFlip_trajectory`):
running a regular state forward for the time `t ≥ 0` is a bijection of the regular states, whose
inverse is the time reversal of the forward motion of the time-reversed state.

## Main results

* `TauCeti.PolygonalTable.billiardFlow`: the billiard flow, a homomorphism from `ℝ` to the group
  of bijections of the phase space.
* `TauCeti.PolygonalTable.instAddActionRealPhaseSpace`: the billiard flow as an action of `ℝ`.
* `TauCeti.PolygonalTable.vadd_eq_self_of_mem_singularSet`: the flow fixes the singular states.
* `TauCeti.PolygonalTable.vadd_mem_singularSet_iff`: the singular set and its complement, the
  regular states, are invariant.
* `TauCeti.PolygonalTable.PhaseSpace.inwardRep_vadd`: regular states move along their trajectories.
* `TauCeti.PolygonalTable.PhaseSpace.vadd_mk_of_forall_mem_interior`: a regular state moves in a
  straight line at unit speed as long as the line runs through the interior of the table.
* `TauCeti.PolygonalTable.PhaseSpace.flip_vadd`: the flow is reversible, so motion backward in time
  is the reversal of motion forward in time
  (`TauCeti.PolygonalTable.PhaseSpace.vadd_mk_eq_flip_neg_vadd`).
* `TauCeti.PolygonalTable.lipschitzWith_position_vadd`: the position of a moving state is
  `1`-Lipschitz in time.
* `TauCeti.PolygonalTable.instMeasurableVAdd₂RealPhaseSpace`: the flow is jointly measurable in
  time and state.

The flow is not a continuous flow: it is discontinuous at the singular states with interior position
(`TauCeti.PolygonalTable.eventually_not_continuousAt_const_vadd`). It is continuous on the regular
states (`TauCeti.PolygonalTable.continuousOn_vadd`) and preserves the Liouville measure
(`TauCeti.PolygonalTable.instVAddInvariantMeasureLiouville`).

## References

* N. Chernov, R. Markarian, *Chaotic Billiards*, Mathematical Surveys and Monographs 127, AMS
  (2006), Chapter 2.
* C. Boldrighini, M. Keane, F. Marchetti, *Billiards in polygons*, Ann. Probab. 6 (1978),
  Section 2.
-/

public section

open MeasureTheory Set Topology

namespace TauCeti

namespace PolygonalTable

variable {T : PolygonalTable}

/-! ### The forward motion of regular states -/

/-- The trajectory of the inward representative of a regular state stays in the table. -/
private theorem trajectory_mem_carrier_of_notMem {z : T.PhaseSpace} {t : ℝ}
    (h : z ∉ T.singularSet ∧ 0 ≤ t) : (T.trajectory z.inwardRep t).1 ∈ T.carrier :=
  (notMem_singularSet_iff.1 h.1).1.trajectory_mem_carrier h.2

open scoped Classical in
/-- The forward motion: a regular state moves along its trajectory for the time `t ≥ 0`, and the
other pairs of a time and a state are left fixed. -/
private noncomputable def forward (p : ℝ × T.PhaseSpace) : T.PhaseSpace :=
  if h : p.2 ∉ T.singularSet ∧ 0 ≤ p.1 then
    PhaseSpace.mk (⟨_, trajectory_mem_carrier_of_notMem h⟩, (T.trajectory p.2.inwardRep p.1).2)
  else p.2

private theorem forward_of_mem {z : T.PhaseSpace} (hz : z ∈ T.singularSet) (t : ℝ) :
    forward (t, z) = z :=
  dite_eq_right fun h => h.1 hz

private theorem inwardRep_forward {z : T.PhaseSpace} (hz : z ∉ T.singularSet) {t : ℝ}
    (ht : 0 ≤ t) : (forward (t, z)).inwardRep = T.trajectory z.inwardRep t := by
  rw [forward, dite_eq_left ⟨hz, ht⟩, PhaseSpace.inwardRep_mk]
  exact ((notMem_singularSet_iff.1 hz).1.trajectory ht).pointsInward.inwardRep_eq

private theorem forward_notMem {z : T.PhaseSpace} (hz : z ∉ T.singularSet) (t : ℝ) :
    forward (t, z) ∉ T.singularSet := by
  rcases lt_or_ge t 0 with ht | ht
  · rwa [forward, dite_eq_right fun h => (not_le.2 ht) h.2]
  obtain ⟨h, h'⟩ := notMem_singularSet_iff.1 hz
  rw [notMem_singularSet_iff, inwardRep_forward hz ht]
  exact ⟨h.trajectory ht, h.inwardFlip_trajectory h' ht⟩

private theorem forward_zero (z : T.PhaseSpace) : forward (0, z) = z := by
  by_cases hz : z ∈ T.singularSet
  · exact forward_of_mem hz 0
  refine PhaseSpace.inwardRep_injective ?_
  rw [inwardRep_forward hz le_rfl]
  exact trajectory_zero_of_flightTime_pos
    (notMem_singularSet_iff.1 hz).1.pointsInward.flightTime_pos

/-- The group law of the forward motion. -/
private theorem forward_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (z : T.PhaseSpace) :
    forward (s + t, z) = forward (t, forward (s, z)) := by
  by_cases hz : z ∈ T.singularSet
  · rw [forward_of_mem hz, forward_of_mem hz, forward_of_mem hz]
  refine PhaseSpace.inwardRep_injective ?_
  rw [inwardRep_forward hz (add_nonneg hs ht), inwardRep_forward (forward_notMem hz s) ht,
    inwardRep_forward hz hs, (notMem_singularSet_iff.1 hz).1.trajectory_add hs ht]

/-- The reversal of a state moved forward for the time `t` moves forward to the reversal of the
initial state in the time `t`. -/
private theorem forward_flip_forward {t : ℝ} (ht : 0 ≤ t) (z : T.PhaseSpace) :
    forward (t, PhaseSpace.flip (forward (t, z))) = PhaseSpace.flip z := by
  by_cases hz : z ∈ T.singularSet
  · rw [forward_of_mem hz, forward_of_mem (flip_mem_singularSet_iff.2 hz)]
  have hw := forward_notMem hz t
  obtain ⟨h, h'⟩ := notMem_singularSet_iff.1 hz
  refine PhaseSpace.inwardRep_injective ?_
  rw [inwardRep_forward (mt flip_mem_singularSet_iff.1 hw) ht, PhaseSpace.inwardRep_flip,
    inwardRep_forward hz ht, h.trajectory_inwardFlip_trajectory h' ht, PhaseSpace.inwardRep_flip]

/-- The backward motion: the time reversal of the forward motion of the time-reversed state. -/
private noncomputable def backward (t : ℝ) (z : T.PhaseSpace) : T.PhaseSpace :=
  PhaseSpace.flip (forward (t, PhaseSpace.flip z))

private theorem backward_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (z : T.PhaseSpace) :
    backward (s + t) z = backward t (backward s z) := by
  rw [backward, backward, backward, PhaseSpace.flip_flip, forward_add hs ht]

private theorem forward_backward {t : ℝ} (ht : 0 ≤ t) (z : T.PhaseSpace) :
    forward (t, backward t z) = z := by
  rw [backward, forward_flip_forward ht, PhaseSpace.flip_flip]

private theorem backward_forward {t : ℝ} (ht : 0 ≤ t) (z : T.PhaseSpace) :
    backward t (forward (t, z)) = z := by
  rw [backward, forward_flip_forward ht, PhaseSpace.flip_flip]

/-! ### The billiard flow -/

open scoped Classical in
/-- The billiard flow at the time `t`: the forward motion for `t ≥ 0`, and the backward motion
for the time `-t` otherwise. -/
private noncomputable def flow (t : ℝ) (z : T.PhaseSpace) : T.PhaseSpace :=
  if 0 ≤ t then forward (t, z) else backward (-t) z

private theorem flow_of_nonneg {t : ℝ} (ht : 0 ≤ t) (z : T.PhaseSpace) :
    flow t z = forward (t, z) :=
  ite_eq_left ht

private theorem flow_of_neg {t : ℝ} (ht : t < 0) (z : T.PhaseSpace) :
    flow t z = backward (-t) z :=
  ite_eq_right (not_le.2 ht)

/-- The group law of the billiard flow, by cases on the signs of the times. -/
private theorem flow_add (s t : ℝ) (z : T.PhaseSpace) : flow (s + t) z = flow s (flow t z) := by
  rcases le_or_gt 0 s with hs | hs <;> rcases le_or_gt 0 t with ht | ht <;>
    rcases le_or_gt 0 (s + t) with hst | hst
  · rw [flow_of_nonneg hst, flow_of_nonneg hs, flow_of_nonneg ht, add_comm, forward_add ht hs]
  · linarith
  · -- `s = (s + t) + (-t)`
    rw [flow_of_nonneg hst, flow_of_nonneg hs, flow_of_neg ht]
    conv_rhs => rw [show s = -t + (s + t) by ring, forward_add (neg_nonneg.2 ht.le) hst,
      forward_backward (neg_nonneg.2 ht.le)]
  · -- `-t = (-(s + t)) + s`
    rw [flow_of_neg hst, flow_of_nonneg hs, flow_of_neg ht,
      show -t = -(s + t) + s by ring, backward_add (neg_nonneg.2 hst.le) hs, forward_backward hs]
  · -- `t = (s + t) + (-s)`
    rw [flow_of_nonneg hst, flow_of_neg hs, flow_of_nonneg ht]
    conv_rhs => rw [show t = s + t + -s by ring, forward_add hst (neg_nonneg.2 hs.le),
      backward_forward (neg_nonneg.2 hs.le)]
  · -- `-s = t + (-(s + t))`
    rw [flow_of_neg hst, flow_of_neg hs, flow_of_nonneg ht,
      show -s = t + -(s + t) by ring, backward_add ht (neg_nonneg.2 hst.le), backward_forward ht]
  · linarith
  · rw [flow_of_neg hst, flow_of_neg hs, flow_of_neg ht, neg_add_rev,
      backward_add (neg_nonneg.2 ht.le) (neg_nonneg.2 hs.le)]

private theorem flow_zero (z : T.PhaseSpace) : flow 0 z = z :=
  (flow_of_nonneg le_rfl z).trans (forward_zero z)

private theorem flow_neg_flow (t : ℝ) (z : T.PhaseSpace) : flow (-t) (flow t z) = z := by
  rw [← flow_add, neg_add_cancel, flow_zero]

variable (T) in
/-- **The billiard flow** of a polygonal table as a one-parameter group of bijections of its phase
space: at the time `t` a regular state moves along its trajectory, forward for `t ≥ 0` and
backward for `t < 0`, and every state of the singular set is fixed. It induces the action of `ℝ`
on the phase space (`TauCeti.PolygonalTable.instAddActionRealPhaseSpace`), whose
`AddAction.toPermHom` it is. -/
noncomputable def billiardFlow : ℝ →+ Additive (Equiv.Perm T.PhaseSpace) :=
  AddMonoidHom.mk' (fun t => Additive.ofMul
      { toFun := flow t
        invFun := flow (-t)
        left_inv := flow_neg_flow t
        right_inv z := by simpa using flow_neg_flow (-t) z })
    fun s t => by
      rw [← ofMul_mul]
      congr 1
      exact Equiv.ext (flow_add s t)

/-- **The billiard flow** of a polygonal table, as an action of `ℝ` on its phase space, written
`t +ᵥ z`. -/
noncomputable instance instAddActionRealPhaseSpace : AddAction ℝ T.PhaseSpace :=
  AddAction.compHom T.PhaseSpace (billiardFlow T)

private theorem vadd_eq_flow (t : ℝ) (z : T.PhaseSpace) : t +ᵥ z = flow t z :=
  rfl

/-- The billiard flow at the time `t` acts on states by the action of `t`. -/
@[simp]
theorem billiardFlow_apply (t : ℝ) (z : T.PhaseSpace) :
    Additive.toMul (billiardFlow T t) z = t +ᵥ z :=
  rfl

/-- **The billiard flow fixes every singular state.** -/
theorem vadd_eq_self_of_mem_singularSet {z : T.PhaseSpace} (hz : z ∈ T.singularSet) (t : ℝ) :
    t +ᵥ z = z := by
  rw [vadd_eq_flow]
  rcases le_or_gt 0 t with ht | ht
  · rw [flow_of_nonneg ht, forward_of_mem hz]
  · rw [flow_of_neg ht, backward, forward_of_mem (flip_mem_singularSet_iff.2 hz),
      PhaseSpace.flip_flip]

/-- **The singular set and the regular states are invariant under the billiard flow.** -/
@[simp]
theorem vadd_mem_singularSet_iff {t : ℝ} {z : T.PhaseSpace} :
    t +ᵥ z ∈ T.singularSet ↔ z ∈ T.singularSet := by
  refine ⟨fun h => not_not.1 fun hz => ?_,
    fun hz => (vadd_eq_self_of_mem_singularSet hz t).symm ▸ hz⟩
  rw [vadd_eq_flow] at h
  rcases le_or_gt 0 t with ht | ht
  · exact forward_notMem hz t (flow_of_nonneg ht z ▸ h)
  · rw [flow_of_neg ht, backward, flip_mem_singularSet_iff] at h
    exact forward_notMem (mt flip_mem_singularSet_iff.1 hz) (-t) h

/-- **Regular states move along their trajectories**: for `t ≥ 0`, the inward representative of
`t +ᵥ z` is the state reached at the time `t` by the trajectory of the inward representative
of `z`. -/
theorem PhaseSpace.inwardRep_vadd {z : T.PhaseSpace} (hz : z ∉ T.singularSet) {t : ℝ}
    (ht : 0 ≤ t) : (t +ᵥ z).inwardRep = T.trajectory z.inwardRep t := by
  rw [vadd_eq_flow, flow_of_nonneg ht, inwardRep_forward hz ht]

/-- For `t ≥ 0`, the position of `t +ᵥ z`, for a regular state `z`, is the position at the time
`t` of the trajectory of the inward representative of `z`. -/
theorem PhaseSpace.position_vadd {z : T.PhaseSpace} (hz : z ∉ T.singularSet) {t : ℝ}
    (ht : 0 ≤ t) : ((t +ᵥ z).position : ℂ) = (T.trajectory z.inwardRep t).1 := by
  rw [← PhaseSpace.inwardRep_fst, PhaseSpace.inwardRep_vadd hz ht]

/-- **The billiard flow is reversible**: `J (t +ᵥ z) = (-t) +ᵥ J z` for the time reversal
`J(x, v) = (x, -v)`. -/
@[simp]
theorem PhaseSpace.flip_vadd (t : ℝ) (z : T.PhaseSpace) :
    PhaseSpace.flip (t +ᵥ z) = -t +ᵥ PhaseSpace.flip z := by
  rw [vadd_eq_flow, vadd_eq_flow]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [flow_of_neg ht, flow_of_nonneg (neg_nonneg.2 ht.le), backward, PhaseSpace.flip_flip]
  · rw [neg_zero, flow_zero, flow_zero]
  · rw [flow_of_nonneg ht.le, flow_of_neg (neg_neg_of_pos ht), neg_neg, backward,
      PhaseSpace.flip_flip]

/-- The motion of `(x, v)` for the time `t` is the reversal of the motion of `(x, -v)` for the time
`-t`. This reduces motion backward in time to motion forward in time. -/
theorem PhaseSpace.vadd_mk_eq_flip_neg_vadd (x : T.carrier) (v : Circle) (t : ℝ) :
    t +ᵥ PhaseSpace.mk (x, v) = PhaseSpace.flip (-t +ᵥ PhaseSpace.mk (x, -v)) := by
  rw [PhaseSpace.flip_vadd, neg_neg, PhaseSpace.flip_mk, neg_neg]

/-- Straight motion, forward in time. -/
private theorem vadd_mk_of_forall_mem_Ioo {x : T.carrier} {v : Circle} {t : ℝ}
    (hz : PhaseSpace.mk (x, v) ∉ T.singularSet) (ht : 0 ≤ t)
    (h : ∀ u ∈ Ioo 0 t, (x : ℂ) + u * (v : ℂ) ∈ interior T.carrier)
    (hmem : (x : ℂ) + t * (v : ℂ) ∈ T.carrier) :
    t +ᵥ PhaseSpace.mk (x, v) = PhaseSpace.mk (⟨_, hmem⟩, v) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_vadd]
    exact congrArg PhaseSpace.mk (Prod.ext (Subtype.ext (by simp)) rfl)
  have hin : T.PointsInward x v := by
    rw [pointsInward_iff]
    filter_upwards [Ioo_mem_nhdsGT ht] with u hu using h u hu
  have hrep : (PhaseSpace.mk (x, v)).inwardRep = ((x : ℂ), v) :=
    PhaseSpace.inwardRep_mk_of_pointsInward (p := (x, v)) hin
  have hreg := (notMem_singularSet_iff.1 hz).1
  rw [hrep] at hreg
  have hle : t ≤ T.flightTime x v := by
    by_contra! hlt
    have hf := hin.hitPoint_mem_frontier
    rw [hitPoint_def] at hf
    exact Set.disjoint_left.1 disjoint_interior_frontier (h _ ⟨hin.flightTime_pos, hlt⟩) hf
  refine PhaseSpace.inwardRep_injective ?_
  rw [PhaseSpace.inwardRep_vadd hz ht.le, hrep]
  rcases hle.lt_or_eq with hlt | rfl
  · rw [trajectory_of_mem_Ico_flightTime (q := ((x : ℂ), v)) ⟨ht.le, hlt⟩]
    exact (PhaseSpace.inwardRep_mk_of_pointsInward (p := (⟨_, hmem⟩, v))
      (pointsInward_of_mem_interior (hin.add_mul_mem_interior ⟨ht, hlt⟩) v)).symm
  · -- The line ends at the first collision, where the state is represented by either direction.
    have hb : T.bounce ((x : ℂ), v) =
        ((x : ℂ) + T.flightTime x v * (v : ℂ),
          T.reflectAt ((x : ℂ) + T.flightTime x v * (v : ℂ)) v) :=
      Prod.ext (by rw [bounce_fst, hitPoint_def]) (by rw [bounce_snd, hitPoint_def])
    have hbin := hreg.bounce.pointsInward
    rw [trajectory_flightTime (q := ((x : ℂ), v)) hbin.flightTime_pos,
      ← PhaseSpace.mk_reflectAt ⟨_, hmem⟩ v, hb]
    rw [hb] at hbin
    exact (PhaseSpace.inwardRep_mk_of_pointsInward (p := (⟨_, hmem⟩, T.reflectAt _ v)) hbin).symm

/-- **States move in straight lines at unit speed through the interior of the table.** Let `(x, v)`
be a regular state. If the points `x + u v`, for the times `u` strictly between `0` and `t`, lie in
the interior of the table and `x + t v` lies in the table, then the flow moves `(x, v)` to
`(x + t v, v)` in the time `t`, which may be negative. -/
theorem PhaseSpace.vadd_mk_of_forall_mem_interior {x : T.carrier} {v : Circle} {t : ℝ}
    (hz : PhaseSpace.mk (x, v) ∉ T.singularSet)
    (h : ∀ u ∈ uIoo 0 t, (x : ℂ) + u * (v : ℂ) ∈ interior T.carrier)
    (hmem : (x : ℂ) + t * (v : ℂ) ∈ T.carrier) :
    t +ᵥ PhaseSpace.mk (x, v) = PhaseSpace.mk (⟨_, hmem⟩, v) := by
  rcases le_total 0 t with ht | ht
  · exact vadd_mk_of_forall_mem_Ioo hz ht (by rwa [uIoo_of_le ht] at h) hmem
  -- Backward in time, the time-reversed state moves forward.
  have hz' : PhaseSpace.mk (x, -v) ∉ T.singularSet := by
    rwa [← PhaseSpace.flip_mk (x, v), flip_mem_singularSet_iff]
  have h' : ∀ u ∈ Ioo 0 (-t), (x : ℂ) + u * ((-v : Circle) : ℂ) ∈ interior T.carrier := by
    intro u hu
    rw [← neg_neg u, Circle.ofReal_neg_mul_coe_neg]
    refine h _ ?_
    rw [uIoo_of_ge ht]
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hmem' : (x : ℂ) + ((-t : ℝ) : ℂ) * ((-v : Circle) : ℂ) ∈ T.carrier := by
    rwa [Circle.ofReal_neg_mul_coe_neg]
  rw [PhaseSpace.vadd_mk_eq_flip_neg_vadd,
    vadd_mk_of_forall_mem_Ioo hz' (neg_nonneg.2 ht) h' hmem', PhaseSpace.flip_mk]
  simp only [Circle.ofReal_neg_mul_coe_neg, neg_neg]

/-- Forward in time, a state moves at most at unit speed. -/
private theorem dist_position_vadd_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) (z : T.PhaseSpace) :
    dist (t +ᵥ z).position z.position ≤ t := by
  by_cases hz : z ∈ T.singularSet
  · rw [vadd_eq_self_of_mem_singularSet hz, dist_self]
    exact ht
  rw [Subtype.dist_eq, dist_eq_norm, PhaseSpace.position_vadd hz ht, ← PhaseSpace.inwardRep_fst]
  exact norm_trajectory_fst_sub_le _ ht

/-- **States move at most at unit speed**: under the billiard flow for the time `t`, the position
of a state moves by at most `|t|`. -/
theorem dist_position_vadd_le (t : ℝ) (z : T.PhaseSpace) :
    dist (t +ᵥ z).position z.position ≤ |t| := by
  rcases le_or_gt 0 t with ht | ht
  · exact (dist_position_vadd_le_of_nonneg ht z).trans_eq (abs_of_nonneg ht).symm
  · have h := PhaseSpace.flip_vadd (-t) (PhaseSpace.flip z)
    rw [neg_neg, PhaseSpace.flip_flip] at h
    rw [← h, PhaseSpace.position_flip, ← PhaseSpace.position_flip z, abs_of_neg ht]
    exact dist_position_vadd_le_of_nonneg (neg_nonneg.2 ht.le) _

/-- **The position of a moving state is `1`-Lipschitz in time.** -/
theorem lipschitzWith_position_vadd (z : T.PhaseSpace) :
    LipschitzWith 1 fun t : ℝ => (t +ᵥ z).position :=
  LipschitzWith.of_dist_le_mul fun s t => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← sub_add_cancel s t, add_vadd, sub_add_cancel]
    exact dist_position_vadd_le _ _

/-! ### Measurability -/

open scoped Classical in
private theorem measurable_forward : Measurable (forward (T := T)) := by
  have hs : MeasurableSet {p : ℝ × T.PhaseSpace | p.2 ∉ T.singularSet ∧ 0 ≤ p.1} :=
    (T.measurableSet_singularSet.compl.preimage measurable_snd).inter
      (measurableSet_le measurable_const measurable_fst)
  have hg : Measurable fun p : ℝ × T.PhaseSpace => T.trajectory p.2.inwardRep p.1 :=
    T.measurable_trajectory.comp
      (measurable_fst.prodMk (PhaseSpace.measurable_inwardRep.comp measurable_snd))
  have hg' := hg.comp (measurable_subtypeVal (p := (· ∈ {p : ℝ × T.PhaseSpace |
    p.2 ∉ T.singularSet ∧ 0 ≤ p.1})))
  convert Measurable.dite
    (PhaseSpace.measurable_mk.comp (((measurable_fst.comp hg').subtype_mk
      (h := fun p => trajectory_mem_carrier_of_notMem p.property)).prodMk
      (measurable_snd.comp hg'))) (measurable_snd.comp measurable_subtypeVal) hs using 1
  funext p
  simp only [forward, Set.mem_ofPred_eq, Function.comp_apply]

private theorem measurable_flow : Measurable fun p : ℝ × T.PhaseSpace => flow p.1 p.2 := by
  simp only [flow, backward]
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_forward
    (PhaseSpace.measurable_flip.comp (measurable_forward.comp
      (measurable_fst.neg.prodMk (PhaseSpace.measurable_flip.comp measurable_snd))))

/-- **The billiard flow is jointly measurable in time and state.** -/
instance instMeasurableVAdd₂RealPhaseSpace : MeasurableVAdd₂ ℝ T.PhaseSpace where
  measurable_vadd := by
    simpa only [Function.uncurry_def, vadd_eq_flow] using measurable_flow

end PolygonalTable

end TauCeti
