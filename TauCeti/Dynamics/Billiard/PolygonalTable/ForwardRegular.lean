/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.FiniteReflections

/-!
# Time shift and time reversal of polygonal billiard trajectories

A state `q = (x, v)` of a polygonal table is *forward regular*
(`TauCeti.PolygonalTable.IsForwardRegular`) when it points inward and neither `x` nor any later
collision point is a vertex. Its trajectory is then defined for all times `t ≥ 0`, runs through
the table, and consists of forward regular states
(`TauCeti.PolygonalTable.IsForwardRegular.trajectory`), and the trajectories of forward regular
states satisfy the group law for nonnegative times
(`TauCeti.PolygonalTable.IsForwardRegular.trajectory_add`).

At a point of the relative interior of a side `S`, the states `(x, v)` and `(x, σ_S v)` are
identified, and exactly one of them points inward unless `v` is parallel to `S`. The *inward
representative* `TauCeti.PolygonalTable.inwardRep` picks it. Time reversal on inward states is
`q ↦ inwardRep (x, -v)` (`TauCeti.PolygonalTable.inwardFlip`). Identified states have the same
inward representative, so every state of the phase space has an inward representative
(`TauCeti.PolygonalTable.PhaseSpace.inwardRep`), which determines it
(`TauCeti.PolygonalTable.PhaseSpace.inwardRep_injective`).

If `q` and its reversal are both forward regular, the trajectory of the reversal of the state
reached at time `t` runs back to the reversal of `q` in time `t`, and is again forward regular
(`TauCeti.PolygonalTable.IsForwardRegular.inwardFlip_trajectory`,
`TauCeti.PolygonalTable.IsForwardRegular.trajectory_inwardFlip_trajectory`). The proof
follows the trajectory flight by flight.

## References

* N. Chernov, R. Markarian, *Chaotic Billiards*, Mathematical Surveys and Monographs 127, AMS
  (2006), Chapter 2.
-/

public section

open Set Topology Filter ComplexConjugate

namespace TauCeti

namespace PolygonalTable

variable {T : PolygonalTable}

/-! ### Forward regular states and the group law -/

variable (T) in
/-- A state `(x, v)` is **forward regular** when it points inward and neither `x` nor any later
collision point of its trajectory is a vertex. -/
def IsForwardRegular (q : ℂ × Circle) : Prop :=
  T.PointsInward q.1 q.2 ∧ ∀ n, (T.collisionState q n).1 ∉ T.vertexSet

theorem isForwardRegular_iff {q : ℂ × Circle} :
    T.IsForwardRegular q ↔
      T.PointsInward q.1 q.2 ∧ ∀ n, (T.collisionState q n).1 ∉ T.vertexSet :=
  Iff.rfl

namespace IsForwardRegular

variable {q : ℂ × Circle}

theorem pointsInward (h : T.IsForwardRegular q) : T.PointsInward q.1 q.2 :=
  h.1

theorem collisionState_notMem_vertexSet (h : T.IsForwardRegular q) (n : ℕ) :
    (T.collisionState q n).1 ∉ T.vertexSet :=
  h.2 n

/-- The position of a forward regular state is not a vertex. -/
theorem notMem_vertexSet (h : T.IsForwardRegular q) : q.1 ∉ T.vertexSet := by
  simpa using h.2 0

/-- The collision states of a forward regular state are forward regular. -/
protected theorem collisionState (h : T.IsForwardRegular q) (n : ℕ) :
    T.IsForwardRegular (T.collisionState q n) :=
  ⟨h.1.pointsInward_collisionState fun k _ => h.2 (k + 1), fun m => by
    rw [← collisionState_add]
    exact h.2 _⟩

/-- The state after the first reflection of a forward regular state is forward regular. -/
protected theorem bounce (h : T.IsForwardRegular q) : T.IsForwardRegular (T.bounce q) :=
  collisionState_one (T := T) q ▸ h.collisionState 1

/-- Every time `t ≥ 0` of a forward regular trajectory lies in a flight between two consecutive
collisions. -/
theorem exists_mem_Ico (h : T.IsForwardRegular q) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n, t ∈ Ico (T.collisionTime q n) (T.collisionTime q (n + 1)) :=
  ⟨_, h.1.mem_Ico_collisionTime_reflectionCount ht fun n _ => h.2 (n + 1)⟩

/-- The states along the free flight of a forward regular state are forward regular. -/
theorem isForwardRegular_add_mul (h : T.IsForwardRegular q) {u : ℝ}
    (hu : u ∈ Ico 0 (T.flightTime q.1 q.2)) :
    T.IsForwardRegular (q.1 + u * (q.2 : ℂ), q.2) := by
  refine ⟨h.1.pointsInward_add_mul hu, fun n => ?_⟩
  cases n with
  | zero =>
    rcases hu.1.eq_or_lt with rfl | hu0
    · simpa using h.notMem_vertexSet
    · rw [collisionState_zero]
      exact fun hv => Set.disjoint_left.1 disjoint_interior_frontier
        (h.1.add_mul_mem_interior ⟨hu0, hu.2⟩) (T.vertexSet_subset_frontier hv)
  | succ n =>
    rw [collisionState_add_mul_succ hu]
    exact h.2 _

/-- **The trajectory of a forward regular state consists of forward regular states.** -/
protected theorem trajectory (h : T.IsForwardRegular q) {t : ℝ} (ht : 0 ≤ t) :
    T.IsForwardRegular (T.trajectory q t) := by
  obtain ⟨n, hn⟩ := h.exists_mem_Ico ht
  rw [trajectory_eq hn]
  refine (h.collisionState n).isForwardRegular_add_mul ⟨sub_nonneg.2 hn.1, ?_⟩
  rw [sub_lt_iff_lt_add', ← collisionTime_succ]
  exact hn.2

/-- The trajectory of a forward regular state runs through the table. -/
theorem trajectory_mem_carrier (h : T.IsForwardRegular q) {t : ℝ} (ht : 0 ≤ t) :
    (T.trajectory q t).1 ∈ T.carrier :=
  (h.trajectory ht).1.mem_carrier

/-- After the `n`-th collision, the trajectory is that of the `n`-th collision state. -/
theorem trajectory_collisionTime_add (h : T.IsForwardRegular q) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    T.trajectory q (T.collisionTime q n + t) = T.trajectory (T.collisionState q n) t := by
  obtain ⟨k, hk⟩ := (h.collisionState n).exists_mem_Ico ht
  have hk' : T.collisionTime q n + t ∈
      Ico (T.collisionTime q (n + k)) (T.collisionTime q (n + k + 1)) := by
    rw [add_assoc, collisionTime_add, collisionTime_add]
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  rw [trajectory_eq hk, trajectory_eq hk', collisionState_add, collisionTime_add,
    add_sub_add_left_eq_sub]

/-- The group law along the first flight. -/
private theorem trajectory_add_of_mem_Ico (h : T.IsForwardRegular q) {u : ℝ}
    (hu : u ∈ Ico 0 (T.flightTime q.1 q.2)) {t : ℝ} (ht : 0 ≤ t) :
    T.trajectory q (u + t) = T.trajectory (q.1 + u * (q.2 : ℂ), q.2) t := by
  obtain ⟨k, hk⟩ := (h.isForwardRegular_add_mul hu).exists_mem_Ico ht
  cases k with
  | zero =>
    rw [collisionTime_zero, zero_add, collisionTime_one] at hk
    have hut : u + t ∈ Ico 0 (T.flightTime q.1 q.2) := by
      have := hk.2
      rw [flightTime_add_mul hu] at this
      exact ⟨add_nonneg hu.1 ht, by linarith⟩
    rw [trajectory_of_mem_Ico_flightTime hk, trajectory_of_mem_Ico_flightTime hut]
    refine Prod.ext ?_ rfl
    push_cast
    ring
  | succ k =>
    have hsub (c : ℝ) : t - (c - u) = u + t - c := by ring
    rw [trajectory_eq hk, collisionState_add_mul_succ hu, collisionTime_add_mul_succ hu, hsub]
    rw [collisionTime_add_mul_succ hu, collisionTime_add_mul_succ hu] at hk
    exact trajectory_eq ⟨by linarith [hk.1], by linarith [hk.2]⟩

/-- **The group law for nonnegative times**: the trajectory at time `s + t` is the trajectory at
time `t` of the state reached at time `s`. -/
theorem trajectory_add (h : T.IsForwardRegular q) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    T.trajectory q (s + t) = T.trajectory (T.trajectory q s) t := by
  obtain ⟨n, hn⟩ := h.exists_mem_Ico hs
  have hu : s - T.collisionTime q n ∈
      Ico 0 (T.flightTime (T.collisionState q n).1 (T.collisionState q n).2) := by
    refine ⟨sub_nonneg.2 hn.1, ?_⟩
    rw [sub_lt_iff_lt_add', ← collisionTime_succ]
    exact hn.2
  rw [trajectory_eq hn, ← (h.collisionState n).trajectory_add_of_mem_Ico hu ht,
    ← h.trajectory_collisionTime_add n (add_nonneg hu.1 ht)]
  congr 1
  ring

end IsForwardRegular

/-! ### The inward representative and time reversal -/

variable (T) in
open scoped Classical in
/-- The **inward representative** of a state: `(x, v)` if it points inward, and otherwise
`(x, σ_S v)` when `x` lies in the relative interior of a side `S`. The two states agree in the
phase space (`TauCeti.PolygonalTable.PhaseSpace.mk_inwardRep`). -/
noncomputable def inwardRep (q : ℂ × Circle) : ℂ × Circle :=
  if T.PointsInward q.1 q.2 then q else (q.1, T.reflectAt q.1 q.2)

open scoped Classical in
theorem inwardRep_def (q : ℂ × Circle) :
    T.inwardRep q = if T.PointsInward q.1 q.2 then q else (q.1, T.reflectAt q.1 q.2) :=
  (rfl)

theorem PointsInward.inwardRep_eq {q : ℂ × Circle} (h : T.PointsInward q.1 q.2) :
    T.inwardRep q = q :=
  ite_eq_left h

theorem inwardRep_of_not_pointsInward {q : ℂ × Circle} (h : ¬ T.PointsInward q.1 q.2) :
    T.inwardRep q = (q.1, T.reflectAt q.1 q.2) :=
  ite_eq_right h

/-- The inward representative of a state has the same position. -/
@[simp]
theorem inwardRep_fst (q : ℂ × Circle) : (T.inwardRep q).1 = q.1 := by
  by_cases h : T.PointsInward q.1 q.2
  · rw [h.inwardRep_eq]
  · rw [inwardRep_of_not_pointsInward h]

/-- **The inward representative points inward** exactly when the direction is not parallel to a side
through the position, for a position in the table that is not a vertex. -/
theorem pointsInward_inwardRep_iff {q : ℂ × Circle} (hq : q.1 ∈ T.carrier)
    (hqv : q.1 ∉ T.vertexSet) :
    T.PointsInward q.1 (T.inwardRep q).2 ↔ ∀ s : T.Side, q.1 ∈ T.sideInterior s →
      (conj (s.direction : ℂ) * (q.2 : ℂ)).im ≠ 0 := by
  constructor
  · intro h s hs h0
    rw [inwardRep_of_not_pointsInward (not_pointsInward_of_mem_sideInterior hs h0),
      reflectAt_of_mem_sideInterior hs] at h
    refine not_pointsInward_of_mem_sideInterior hs ?_ h
    rw [Billiard.im_conj_mul_directionReflection, h0, neg_zero]
  · intro h
    by_cases hin : T.PointsInward q.1 q.2
    · rwa [hin.inwardRep_eq]
    obtain ⟨s, hs, -⟩ := T.existsUnique_mem_sideInterior
      ⟨subset_closure hq, fun hi => hin (pointsInward_of_mem_interior hi _)⟩ hqv
    rw [inwardRep_of_not_pointsInward hin, reflectAt_of_mem_sideInterior hs]
    exact not_not.1 (mt (pointsInward_iff_not_pointsInward_directionReflection hs (h s hs)).2 hin)

/-- A state and its inward representative agree in the phase space. -/
theorem PhaseSpace.mk_inwardRep (p : T.carrier × Circle) :
    PhaseSpace.mk (p.1, (T.inwardRep (p.1, p.2)).2) = PhaseSpace.mk p := by
  by_cases h : T.PointsInward p.1 p.2
  · rw [PointsInward.inwardRep_eq (q := ((p.1 : ℂ), p.2)) h]
  · rw [inwardRep_of_not_pointsInward (q := ((p.1 : ℂ), p.2)) h]
    exact PhaseSpace.mk_reflectAt p.1 p.2

/-- An inward state `(x, v)` is the inward representative of its reflection. -/
theorem PointsInward.inwardRep_reflectAt {x : ℂ} {v : Circle} (h : T.PointsInward x v) :
    T.inwardRep (x, T.reflectAt x v) = (x, v) := by
  by_cases hxv : x ∈ T.vertexSet
  · rw [reflectAt_of_mem_vertexSet hxv, PointsInward.inwardRep_eq (q := (x, v)) h]
  by_cases hx : x ∈ frontier T.carrier
  · rw [inwardRep_of_not_pointsInward (h.not_pointsInward_reflectAt hx hxv), reflectAt_reflectAt]
  · have hxi := (mem_interior_iff_notMem_frontier h.mem_carrier).2 hx
    rw [reflectAt_of_mem_interior hxi, PointsInward.inwardRep_eq (q := (x, v)) h]

/-- **States of the phase space have well-defined inward representatives**: identified states
have the same inward representative. -/
theorem PhaseRel.inwardRep_eq {p p' : T.carrier × Circle} (hp : T.PhaseRel p p') :
    T.inwardRep (p'.1, p'.2) = T.inwardRep (p.1, p.2) := by
  rcases phaseRel_iff.1 hp with rfl | ⟨h₁, s, hs, h₂⟩
  · rfl
  rw [← h₁, h₂]
  by_cases h0 : (conj (s.direction : ℂ) * (p.2 : ℂ)).im = 0
  · -- a direction parallel to the side is its own reflection
    rw [(Billiard.directionReflection_eq_self_iff _ _).2 h0]
  rw [← reflectAt_of_mem_sideInterior hs]
  by_cases hq : T.PointsInward p.1 p.2
  · rw [hq.inwardRep_reflectAt, PointsInward.inwardRep_eq (q := ((p.1 : ℂ), p.2)) hq]
  · have hr : T.PointsInward p.1 (T.reflectAt p.1 p.2) := by
      rw [reflectAt_of_mem_sideInterior hs]
      exact not_not.1 (mt (pointsInward_iff_not_pointsInward_directionReflection hs h0).2 hq)
    rw [inwardRep_of_not_pointsInward (q := ((p.1 : ℂ), p.2)) hq,
      PointsInward.inwardRep_eq (q := ((p.1 : ℂ), T.reflectAt p.1 p.2)) hr]

variable (T) in
/-- **Time reversal on inward states**: the inward representative of `(x, -v)`. It represents the
image of the state under `TauCeti.PolygonalTable.PhaseSpace.flip`
(`TauCeti.PolygonalTable.PhaseSpace.mk_inwardFlip`). -/
noncomputable def inwardFlip (q : ℂ × Circle) : ℂ × Circle :=
  T.inwardRep (q.1, -q.2)

theorem inwardFlip_def (q : ℂ × Circle) : T.inwardFlip q = T.inwardRep (q.1, -q.2) :=
  (rfl)

@[simp]
theorem inwardFlip_fst (q : ℂ × Circle) : (T.inwardFlip q).1 = q.1 :=
  inwardRep_fst _

/-- Time reversal represents the image of a state under `TauCeti.PolygonalTable.PhaseSpace.flip`. -/
theorem PhaseSpace.mk_inwardFlip (p : T.carrier × Circle) :
    PhaseSpace.mk (p.1, (T.inwardFlip (p.1, p.2)).2) = PhaseSpace.flip (PhaseSpace.mk p) := by
  rw [PhaseSpace.flip_mk, inwardFlip_def]
  exact PhaseSpace.mk_inwardRep (p.1, -p.2)

variable (T) in
/-- The **inward representative** of a state of the phase space: the inward representative
`TauCeti.PolygonalTable.inwardRep` of any of its representatives, which does not depend on the
choice (`TauCeti.PolygonalTable.PhaseRel.inwardRep_eq`). It determines the state
(`TauCeti.PolygonalTable.PhaseSpace.inwardRep_injective`). -/
noncomputable def PhaseSpace.inwardRep : T.PhaseSpace → ℂ × Circle :=
  PhaseSpace.lift (fun p => T.inwardRep ((p.1 : ℂ), p.2)) fun _ _ h => h.inwardRep_eq.symm

@[simp]
theorem PhaseSpace.inwardRep_mk (p : T.carrier × Circle) :
    (PhaseSpace.mk p).inwardRep = T.inwardRep ((p.1 : ℂ), p.2) :=
  PhaseSpace.lift_mk _ _ p

/-- The inward representative of a state represented by an inward state is that state. -/
theorem PhaseSpace.inwardRep_mk_of_pointsInward {p : T.carrier × Circle}
    (h : T.PointsInward p.1 p.2) : (PhaseSpace.mk p).inwardRep = ((p.1 : ℂ), p.2) := by
  rw [PhaseSpace.inwardRep_mk]
  exact PointsInward.inwardRep_eq (q := ((p.1 : ℂ), p.2)) h

/-- The inward representative of a state is based at its position. -/
@[simp]
theorem PhaseSpace.inwardRep_fst (z : T.PhaseSpace) : z.inwardRep.1 = (z.position : ℂ) := by
  induction z using PhaseSpace.ind
  simp

/-- **A state is determined by its inward representative.** -/
theorem PhaseSpace.inwardRep_injective : Function.Injective (PhaseSpace.inwardRep (T := T)) := by
  intro z w h
  induction z using PhaseSpace.ind with | h p
  induction w using PhaseSpace.ind with | h p'
  have h₁ : p.1 = p'.1 := Subtype.ext (by simpa using congrArg Prod.fst h)
  rw [PhaseSpace.inwardRep_mk, PhaseSpace.inwardRep_mk] at h
  rw [← PhaseSpace.mk_inwardRep p, ← PhaseSpace.mk_inwardRep p', h, h₁]

/-- A state is represented by its position and the direction of its inward representative. -/
@[simp]
theorem PhaseSpace.mk_position_inwardRep (z : T.PhaseSpace) :
    PhaseSpace.mk (z.position, z.inwardRep.2) = z := by
  induction z using PhaseSpace.ind with | h p
  rw [PhaseSpace.position_mk, PhaseSpace.inwardRep_mk]
  exact PhaseSpace.mk_inwardRep p

/-- The inward representative of the time reversal of a state is the time reversal of its inward
representative. -/
@[simp]
theorem PhaseSpace.inwardRep_flip (z : T.PhaseSpace) :
    (PhaseSpace.flip z).inwardRep = T.inwardFlip z.inwardRep := by
  induction z using PhaseSpace.ind with | h p
  rw [← congrArg PhaseSpace.flip (PhaseSpace.mk_inwardRep p), PhaseSpace.flip_mk,
    PhaseSpace.inwardRep_mk, PhaseSpace.inwardRep_mk, inwardFlip_def]
  dsimp only
  rw [PolygonalTable.inwardRep_fst]

/-- At an interior point, time reversal is `(x, v) ↦ (x, -v)`. -/
theorem inwardFlip_of_mem_interior {q : ℂ × Circle} (hq : q.1 ∈ interior T.carrier) :
    T.inwardFlip q = (q.1, -q.2) :=
  PointsInward.inwardRep_eq (q := (q.1, -q.2)) (pointsInward_of_mem_interior hq _)

/-- At a point of the relative interior of a side `S`, the reversal of an inward state `(x, v)` is
`(x, -σ_S v)`; at a vertex it is `(x, -v)`. -/
theorem PointsInward.inwardFlip_of_mem_frontier {q : ℂ × Circle} (h : T.PointsInward q.1 q.2)
    (hq : q.1 ∈ frontier T.carrier) :
    T.inwardFlip q = (q.1, T.reflectAt q.1 (-q.2)) := by
  rw [inwardFlip_def]
  by_cases hqv : q.1 ∈ T.vertexSet
  · rw [reflectAt_of_mem_vertexSet hqv]
    by_cases hneg : T.PointsInward q.1 (-q.2)
    · exact PointsInward.inwardRep_eq (q := (q.1, -q.2)) hneg
    · rw [inwardRep_of_not_pointsInward (q := (q.1, -q.2)) hneg, reflectAt_of_mem_vertexSet hqv]
  · exact inwardRep_of_not_pointsInward (q := (q.1, -q.2)) (h.not_pointsInward_neg hq hqv)

/-- The reversal of an inward state points inward, unless its position is a vertex. -/
theorem PointsInward.pointsInward_inwardFlip {q : ℂ × Circle} (h : T.PointsInward q.1 q.2)
    (hqv : q.1 ∉ T.vertexSet) : T.PointsInward q.1 (T.inwardFlip q).2 := by
  rw [inwardFlip_def]
  refine (pointsInward_inwardRep_iff (q := (q.1, -q.2)) h.mem_carrier hqv).2 fun s hs h0 => ?_
  rw [Circle.coe_neg, mul_neg, Complex.neg_im, neg_eq_zero] at h0
  exact not_pointsInward_of_mem_sideInterior hs h0 h

/-- Time reversal is an involution on inward states. -/
theorem PointsInward.inwardFlip_inwardFlip {q : ℂ × Circle} (h : T.PointsInward q.1 q.2) :
    T.inwardFlip (T.inwardFlip q) = q := by
  by_cases hq : q.1 ∈ frontier T.carrier
  · rw [h.inwardFlip_of_mem_frontier hq, inwardFlip_def]
    dsimp only
    rw [← reflectAt_neg, neg_neg, h.inwardRep_reflectAt]
  · have hqi := (mem_interior_iff_notMem_frontier h.mem_carrier).2 hq
    rw [inwardFlip_of_mem_interior hqi, inwardFlip_of_mem_interior (by exact hqi)]
    simp

/-- The reversal of the state at time `0 < u ≤ τ` on the first flight of `(x, v)` is
`(x + u v, -v)`, and it flies back through the interior until time `u`. -/
private theorem inwardFlip_trajectory_of_mem_Ioc {q : ℂ × Circle} (h : T.IsForwardRegular q) {u : ℝ}
    (hu : u ∈ Ioc 0 (T.flightTime q.1 q.2)) :
    T.inwardFlip (T.trajectory q u) = (q.1 + u * (q.2 : ℂ), -q.2) := by
  rcases hu.2.lt_or_eq with hlt | rfl
  · rw [trajectory_of_mem_Ico_flightTime ⟨hu.1.le, hlt⟩,
      inwardFlip_of_mem_interior (h.1.add_mul_mem_interior ⟨hu.1, hlt⟩)]
  · rw [trajectory_flightTime h.bounce.1.flightTime_pos,
      h.bounce.1.inwardFlip_of_mem_frontier (bounce_fst q ▸ h.1.hitPoint_mem_frontier),
      bounce_snd, bounce_fst, reflectAt_neg, reflectAt_reflectAt, hitPoint_def]

/-- The first flight, run backwards: from `y = x + u v`, with `0 < u ≤ τ`, the state `(y, -v)`
points inward, is at `x` at time `u`, and does not meet the frontier before. -/
private theorem PointsInward.flight_neg {q : ℂ × Circle} (h : T.PointsInward q.1 q.2) {u : ℝ}
    (hu : u ∈ Ioc 0 (T.flightTime q.1 q.2)) :
    T.PointsInward (q.1 + u * (q.2 : ℂ)) (-q.2) ∧
      q.1 + u * (q.2 : ℂ) + u * ((-q.2 : Circle) : ℂ) = q.1 ∧
      u ≤ T.flightTime (q.1 + u * (q.2 : ℂ)) (-q.2) := by
  -- Going back from `y = x + u v` for the time `r` is going forward for the time `u - r`.
  have hback (r : ℝ) : q.1 + u * (q.2 : ℂ) + r * ((-q.2 : Circle) : ℂ) =
      q.1 + ((u - r : ℝ) : ℂ) * q.2 := by
    rw [Circle.coe_neg]
    push_cast
    ring
  have hint (r : ℝ) (hr : r ∈ Ioo 0 u) :
      q.1 + u * (q.2 : ℂ) + r * ((-q.2 : Circle) : ℂ) ∈ interior T.carrier := by
    rw [hback]
    exact h.add_mul_mem_interior ⟨by linarith [hr.2], by linarith [hr.1, hu.2]⟩
  have hin : T.PointsInward (q.1 + u * (q.2 : ℂ)) (-q.2) := by
    rw [pointsInward_iff]
    filter_upwards [Ioo_mem_nhdsGT hu.1] with r hr using hint r hr
  refine ⟨hin, ?_, ?_⟩
  · rw [hback, sub_self, Complex.ofReal_zero, zero_mul, add_zero]
  · by_contra! hlt
    exact Set.disjoint_left.1 disjoint_interior_frontier (hint _ ⟨hin.flightTime_pos, hlt⟩)
      (hitPoint_def (T := T) _ _ ▸ hin.hitPoint_mem_frontier)

/-- Time reversal along the first flight. -/
private theorem isForwardRegular_inwardFlip_trajectory_of_mem_Icc {q : ℂ × Circle}
    (h : T.IsForwardRegular q) (h' : T.IsForwardRegular (T.inwardFlip q)) {u : ℝ}
    (hu : u ∈ Icc 0 (T.flightTime q.1 q.2)) :
    T.IsForwardRegular (T.inwardFlip (T.trajectory q u)) ∧
      T.trajectory (T.inwardFlip (T.trajectory q u)) u = T.inwardFlip q := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · rw [trajectory_zero_of_flightTime_pos h.1.flightTime_pos]
    exact ⟨h', trajectory_zero_of_flightTime_pos h'.1.flightTime_pos⟩
  have huv : (T.inwardFlip (T.trajectory q u)).1 ∉ T.vertexSet := by
    rw [inwardFlip_fst]
    exact (h.trajectory hu.1).notMem_vertexSet
  rw [inwardFlip_trajectory_of_mem_Ioc h ⟨hu0, hu.2⟩] at huv ⊢
  obtain ⟨hin, hend, hle⟩ := h.1.flight_neg ⟨hu0, hu.2⟩
  -- The later collision states of the reversed state are those of the reversal of `q`.
  have hreg (hcoll : ∀ n, ∃ m, T.collisionState (q.1 + u * (q.2 : ℂ), -q.2) (n + 1) =
      T.collisionState (T.inwardFlip q) m) : T.IsForwardRegular (q.1 + u * (q.2 : ℂ), -q.2) := by
    refine ⟨hin, fun n => ?_⟩
    cases n with
    | zero => simpa using huv
    | succ n =>
      obtain ⟨m, hm⟩ := hcoll n
      rw [hm]
      exact h'.2 m
  by_cases hq : q.1 ∈ frontier T.carrier
  · -- The reversed flight ends at `x`, where it is reflected.
    have hτ : T.flightTime (q.1 + u * (q.2 : ℂ)) (-q.2) = u := by
      refine le_antisymm ?_ hle
      rw [flightTime_def]
      exact csInf_le ⟨0, fun r hr => hr.1.le⟩ ⟨hu0, by rwa [hend]⟩
    have hhit : T.hitPoint (q.1 + u * (q.2 : ℂ)) (-q.2) = q.1 := by rw [hitPoint_def, hτ, hend]
    have hb : T.bounce (q.1 + u * (q.2 : ℂ), -q.2) = T.inwardFlip q := by
      rw [h.1.inwardFlip_of_mem_frontier hq]
      exact Prod.ext (by rw [bounce_fst, hhit]) (by rw [bounce_snd, hhit])
    have hr := hreg fun n => ⟨n, by rw [collisionState_succ', hb]⟩
    refine ⟨hr, ?_⟩
    have := trajectory_flightTime hr.bounce.1.flightTime_pos
    rwa [hτ, hb] at this
  · -- The reversed flight passes through `x`.
    have hqi := (mem_interior_iff_notMem_frontier h.1.mem_carrier).2 hq
    have hlt : u < T.flightTime (q.1 + u * (q.2 : ℂ)) (-q.2) := by
      refine hle.lt_of_ne fun heq => hq ?_
      have := hin.hitPoint_mem_frontier
      rwa [hitPoint_def, ← heq, hend] at this
    have hrev : T.inwardFlip q = (q.1 + u * (q.2 : ℂ) + u * ((-q.2 : Circle) : ℂ), -q.2) := by
      rw [inwardFlip_of_mem_interior hqi, hend]
    exact ⟨hreg fun n =>
        ⟨n + 1, by rw [hrev, collisionState_add_mul_succ (T := T) ⟨hu0.le, hlt⟩]⟩,
      (trajectory_of_mem_Ico_flightTime ⟨hu0.le, hlt⟩).trans hrev.symm⟩

/-- Time reversal, by induction on the number of collisions. -/
private theorem isForwardRegular_inwardFlip_trajectory_aux (n : ℕ) :
    ∀ {q : ℂ × Circle}, T.IsForwardRegular q → T.IsForwardRegular (T.inwardFlip q) →
      ∀ {t : ℝ}, t ∈ Ico (T.collisionTime q n) (T.collisionTime q (n + 1)) →
        T.IsForwardRegular (T.inwardFlip (T.trajectory q t)) ∧
          T.trajectory (T.inwardFlip (T.trajectory q t)) t = T.inwardFlip q := by
  induction n with
  | zero =>
    intro q h h' t ht
    rw [collisionTime_zero, zero_add, collisionTime_one] at ht
    exact isForwardRegular_inwardFlip_trajectory_of_mem_Icc h h' (Ico_subset_Icc_self ht)
  | succ n ih =>
    intro q h h' t ht
    have hτ := h.1.flightTime_pos
    obtain ⟨h₁, h₂⟩ := isForwardRegular_inwardFlip_trajectory_of_mem_Icc h h' ⟨hτ.le, le_rfl⟩
    rw [trajectory_flightTime h.bounce.1.flightTime_pos, ← collisionState_one] at h₁ h₂
    set r := t - T.flightTime q.1 q.2
    rw [collisionTime_succ', collisionTime_succ', ← collisionState_one] at ht
    have hr : r ∈ Ico (T.collisionTime (T.collisionState q 1) n)
        (T.collisionTime (T.collisionState q 1) (n + 1)) :=
      ⟨by simp only [r]; linarith [ht.1], by simp only [r]; linarith [ht.2]⟩
    have hr0 : 0 ≤ r := (collisionTime_nonneg _ _).trans hr.1
    obtain ⟨h₃, h₄⟩ := ih (h.collisionState 1) h₁ hr
    have htr : T.trajectory q t = T.trajectory (T.collisionState q 1) r := by
      rw [← h.trajectory_collisionTime_add 1 hr0, collisionTime_one]
      simp [r]
    rw [htr]
    refine ⟨h₃, ?_⟩
    rw [show t = r + T.flightTime q.1 q.2 by simp [r], h₃.trajectory_add hr0 hτ.le, h₄, h₂]

namespace IsForwardRegular

variable {q : ℂ × Circle}

/-- **The reversal of a state on a regular trajectory is forward regular**: if `q` and its
reversal are forward regular, so are the reversals of the states of the trajectory of `q`. -/
theorem inwardFlip_trajectory (h : T.IsForwardRegular q) (h' : T.IsForwardRegular (T.inwardFlip q))
    {t : ℝ} (ht : 0 ≤ t) : T.IsForwardRegular (T.inwardFlip (T.trajectory q t)) :=
  let ⟨n, hn⟩ := h.exists_mem_Ico ht
  (isForwardRegular_inwardFlip_trajectory_aux n h h' hn).1

/-- **Reversibility.** If `q` and its reversal are forward regular, then the trajectory of the
reversal of the state reached at time `t` returns to the reversal of `q` at time `t`. -/
theorem trajectory_inwardFlip_trajectory (h : T.IsForwardRegular q)
    (h' : T.IsForwardRegular (T.inwardFlip q)) {t : ℝ} (ht : 0 ≤ t) :
    T.trajectory (T.inwardFlip (T.trajectory q t)) t = T.inwardFlip q :=
  let ⟨n, hn⟩ := h.exists_mem_Ico ht
  (isForwardRegular_inwardFlip_trajectory_aux n h h' hn).2

end IsForwardRegular

end PolygonalTable

end TauCeti
