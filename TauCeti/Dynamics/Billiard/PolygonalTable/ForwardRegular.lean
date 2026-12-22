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
`q ↦ inwardRep (x, -v)` (`TauCeti.PolygonalTable.reverse`). If `q` and its reversal are both
forward regular, the trajectory of the reversal of the state reached at time `t` runs back to the
reversal of `q` in time `t`, and is again forward regular
(`TauCeti.PolygonalTable.IsForwardRegular.reverse_trajectory`,
`TauCeti.PolygonalTable.IsForwardRegular.trajectory_reverse_trajectory`). The proof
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

/-! ### Time shift -/

/-- The collision states after the `m`-th are those of the `m`-th collision state. -/
theorem collisionState_add (q : ℂ × Circle) (m n : ℕ) :
    T.collisionState q (m + n) = T.collisionState (T.collisionState q m) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, collisionState_succ, ih, collisionState_succ]

/-- The collision times after the `m`-th are those of the `m`-th collision state, shifted by the
`m`-th collision time. -/
theorem collisionTime_add (q : ℂ × Circle) (m n : ℕ) :
    T.collisionTime q (m + n) =
      T.collisionTime q m + T.collisionTime (T.collisionState q m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, collisionTime_succ, ih, collisionTime_succ, collisionState_add, add_assoc]

/-- The first collision time is the free flight time. -/
theorem collisionTime_one (q : ℂ × Circle) : T.collisionTime q 1 = T.flightTime q.1 q.2 := by
  simpa using T.collisionTime_succ q 0

/-- The first collision state is the state after the first reflection. -/
theorem collisionState_one (q : ℂ × Circle) : T.collisionState q 1 = T.bounce q := by
  simpa using T.collisionState_succ q 0

/-- The `(n+1)`-st collision state is the `n`-th collision state after the first reflection. -/
theorem collisionState_succ' (q : ℂ × Circle) (n : ℕ) :
    T.collisionState q (n + 1) = T.collisionState (T.bounce q) n := by
  rw [add_comm, collisionState_add, collisionState_one]

/-- The `(n+1)`-st collision time is the free flight time plus the `n`-th collision time after the
first reflection. -/
theorem collisionTime_succ' (q : ℂ × Circle) (n : ℕ) :
    T.collisionTime q (n + 1) = T.flightTime q.1 q.2 + T.collisionTime (T.bounce q) n := by
  rw [add_comm, collisionTime_add, collisionState_one, collisionTime_one]

/-- The collision times are nonnegative. -/
theorem collisionTime_nonneg (q : ℂ × Circle) (n : ℕ) : 0 ≤ T.collisionTime q n := by
  rw [← collisionTime_zero (T := T) q]
  exact monotone_collisionTime q n.zero_le

/-- A positive free flight time is attained: the straight trajectory lies in the frontier at that
time. For an inward state see `TauCeti.PolygonalTable.PointsInward.hitPoint_mem_frontier`. -/
theorem hitPoint_mem_frontier_of_flightTime_pos {x : ℂ} {v : Circle}
    (h : 0 < T.flightTime x v) : T.hitPoint x v ∈ frontier T.carrier := by
  rw [flightTime_def] at h
  have hne : {t : ℝ | 0 < t ∧ x + t * (v : ℂ) ∈ frontier T.carrier}.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty] at h
    exact lt_irrefl _ h
  have hcl : IsClosed ((fun t : ℝ => x + t * (v : ℂ)) ⁻¹' frontier T.carrier) :=
    isClosed_frontier.preimage (by fun_prop)
  have hB : BddBelow {t : ℝ | 0 < t ∧ x + t * (v : ℂ) ∈ frontier T.carrier} :=
    ⟨0, fun t ht => ht.1.le⟩
  rw [hitPoint_def, flightTime_def]
  have hsub : {t : ℝ | 0 < t ∧ x + t * (v : ℂ) ∈ frontier T.carrier} ⊆
      (fun t : ℝ => x + t * (v : ℂ)) ⁻¹' frontier T.carrier := fun t ht => ht.2
  exact closure_minimal hsub hcl (csInf_mem_closure hne hB)

/-- Along the free flight, the remaining free flight time decreases at unit rate. -/
theorem flightTime_add_mul {x : ℂ} {v : Circle} {u : ℝ}
    (hu : u ∈ Ico 0 (T.flightTime x v)) :
    T.flightTime (x + u * (v : ℂ)) v = T.flightTime x v - u := by
  have hadd (t : ℝ) : x + u * (v : ℂ) + t * v = x + ((u + t : ℝ) : ℂ) * v := by
    push_cast
    ring
  rw [flightTime_def (x + u * (v : ℂ))]
  refine IsLeast.csInf_eq ⟨⟨sub_pos.2 hu.2, ?_⟩, fun t ⟨ht, hf⟩ => ?_⟩
  · rw [hadd, add_sub_cancel]
    rw [← hitPoint_def]
    exact hitPoint_mem_frontier_of_flightTime_pos (hu.1.trans_lt hu.2)
  · rw [hadd] at hf
    by_contra! hlt
    exact add_mul_notMem_frontier_of_mem_Ioo ⟨by linarith [hu.1], by linarith⟩ hf

/-- The states along the free flight of an inward state point inward. -/
theorem PointsInward.pointsInward_add_mul {x : ℂ} {v : Circle} (h : T.PointsInward x v) {u : ℝ}
    (hu : u ∈ Ico 0 (T.flightTime x v)) : T.PointsInward (x + u * (v : ℂ)) v := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · simpa using h
  · exact pointsInward_of_mem_interior (h.add_mul_mem_interior ⟨hu0, hu.2⟩) v

/-- The states along a free flight have the same next collision state. -/
theorem bounce_add_mul {x : ℂ} {v : Circle} {u : ℝ}
    (hu : u ∈ Ico 0 (T.flightTime x v)) :
    T.bounce (x + u * (v : ℂ), v) = T.bounce (x, v) := by
  have hhit : T.hitPoint (x + u * (v : ℂ)) v = T.hitPoint x v := by
    rw [hitPoint_def, hitPoint_def, flightTime_add_mul hu]
    push_cast
    ring
  refine Prod.ext ?_ ?_
  · rw [bounce_fst, bounce_fst, hhit]
  · rw [bounce_snd, bounce_snd, hhit]

/-- The states along a free flight have the same later collision states. -/
theorem collisionState_add_mul_succ {x : ℂ} {v : Circle} {u : ℝ}
    (hu : u ∈ Ico 0 (T.flightTime x v)) (n : ℕ) :
    T.collisionState (x + u * (v : ℂ), v) (n + 1) = T.collisionState (x, v) (n + 1) := by
  rw [collisionState_succ', collisionState_succ', bounce_add_mul hu]

/-- The states along a free flight have the same later collision times, up to the shift by the
elapsed time. -/
theorem collisionTime_add_mul_succ {x : ℂ} {v : Circle} {u : ℝ}
    (hu : u ∈ Ico 0 (T.flightTime x v)) (n : ℕ) :
    T.collisionTime (x + u * (v : ℂ), v) (n + 1) = T.collisionTime (x, v) (n + 1) - u := by
  rw [collisionTime_succ', collisionTime_succ', bounce_add_mul hu, flightTime_add_mul hu,
    sub_add_eq_add_sub]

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

/-- Every time `t ≥ 0` of a forward regular trajectory lies in a flight between two consecutive
collisions. -/
theorem exists_mem_Ico (h : T.IsForwardRegular q) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n, t ∈ Ico (T.collisionTime q n) (T.collisionTime q (n + 1)) :=
  ⟨_, h.1.mem_Ico_collisionTime_reflectionCount ht fun n _ => h.2 (n + 1)⟩

/-- The states along the free flight of a forward regular state are forward regular. -/
theorem add_mul (h : T.IsForwardRegular q) {u : ℝ} (hu : u ∈ Ico 0 (T.flightTime q.1 q.2)) :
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
  refine (h.collisionState n).add_mul ⟨sub_nonneg.2 hn.1, ?_⟩
  rw [sub_lt_iff_lt_add', ← collisionTime_succ]
  exact hn.2

/-- The trajectory of a forward regular state runs through the table. -/
theorem trajectory_mem_carrier (h : T.IsForwardRegular q) {t : ℝ} (ht : 0 ≤ t) :
    (T.trajectory q t).1 ∈ T.carrier :=
  (h.trajectory ht).1.mem_carrier

end IsForwardRegular

/-- The trajectory starts at the given state. -/
theorem PointsInward.trajectory_zero {q : ℂ × Circle} (h : T.PointsInward q.1 q.2) :
    T.trajectory q 0 = q := by
  have := trajectory_collisionTime (T := T) (q := q) (n := 0)
    (by rw [zero_add, collisionTime_one, collisionTime_zero]; exact h.flightTime_pos)
  simpa using this

namespace IsForwardRegular

variable {q : ℂ × Circle}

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
  obtain ⟨k, hk⟩ := (h.add_mul hu).exists_mem_Ico ht
  rw [trajectory_eq hk]
  cases k with
  | zero =>
    rw [collisionTime_zero, zero_add, collisionTime_add_mul_succ hu 0] at hk
    rw [trajectory_eq (n := 0) ⟨by simpa using add_nonneg hu.1 ht, by linarith [hk.2]⟩]
    simp only [collisionState_zero, collisionTime_zero, sub_zero]
    push_cast
    ring_nf
  | succ k =>
    rw [collisionTime_add_mul_succ hu, collisionTime_add_mul_succ hu] at hk
    rw [trajectory_eq (n := k + 1) ⟨by linarith [hk.1], by linarith [hk.2]⟩,
      collisionState_add_mul_succ hu, collisionTime_add_mul_succ hu]
    simp only [sub_sub_eq_add_sub, add_comm]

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

/-- A state and its inward representative agree in the phase space. -/
theorem PhaseSpace.mk_inwardRep (p : T.carrier × Circle) :
    PhaseSpace.mk (p.1, (T.inwardRep (p.1, p.2)).2) = PhaseSpace.mk p := by
  by_cases h : T.PointsInward p.1 p.2
  · rw [PointsInward.inwardRep_eq (q := ((p.1 : ℂ), p.2)) h]
  · rw [inwardRep_of_not_pointsInward (q := ((p.1 : ℂ), p.2)) h]
    exact PhaseSpace.mk_reflectAt p.1 p.2

/-- The reflection at a point of the frontier is an involution on directions. -/
@[simp]
theorem reflectAt_reflectAt (y : ℂ) (v : Circle) :
    T.reflectAt y (T.reflectAt y v) = v := by
  by_cases h : ∃ s : T.Side, y ∈ T.sideInterior s
  · obtain ⟨s, hs⟩ := h
    rw [reflectAt_of_mem_sideInterior hs, reflectAt_of_mem_sideInterior hs,
      Billiard.directionReflection_directionReflection]
  · rw [reflectAt_of_forall_notMem (not_exists.1 h), reflectAt_of_forall_notMem (not_exists.1 h)]

/-- Reflections at points of the frontier commute with time reversal of directions. -/
theorem reflectAt_neg (y : ℂ) (v : Circle) : T.reflectAt y (-v) = -T.reflectAt y v := by
  by_cases h : ∃ s : T.Side, y ∈ T.sideInterior s
  · obtain ⟨s, hs⟩ := h
    rw [reflectAt_of_mem_sideInterior hs, reflectAt_of_mem_sideInterior hs,
      Billiard.directionReflection_apply_neg]
  · rw [reflectAt_of_forall_notMem (not_exists.1 h), reflectAt_of_forall_notMem (not_exists.1 h)]

/-- A direction pointing inward at a point of the relative interior of a side is not parallel to
the side. -/
theorem PointsInward.im_conj_direction_mul_ne_zero_of_mem_sideInterior {x : ℂ} {v : Circle}
    (h : T.PointsInward x v) {s : T.Side} (hs : x ∈ T.sideInterior s) :
    (conj (s.direction : ℂ) * (v : ℂ)).im ≠ 0 :=
  fun h0 => not_pointsInward_of_mem_sideInterior hs h0 h

/-- At a frontier point that is not a vertex, the reflection of an inward direction does not point
inward. -/
theorem PointsInward.not_pointsInward_reflectAt {x : ℂ} {v : Circle} (h : T.PointsInward x v)
    (hx : x ∈ frontier T.carrier) (hxv : x ∉ T.vertexSet) :
    ¬ T.PointsInward x (T.reflectAt x v) := by
  obtain ⟨s, hs, -⟩ := T.existsUnique_mem_sideInterior hx hxv
  rw [reflectAt_of_mem_sideInterior hs]
  exact (pointsInward_iff_not_pointsInward_directionReflection hs
    (h.im_conj_direction_mul_ne_zero_of_mem_sideInterior hs)).1 h

/-- At a frontier point that is not a vertex, the opposite of an inward direction does not point
inward. -/
theorem PointsInward.not_pointsInward_neg {x : ℂ} {v : Circle} (h : T.PointsInward x v)
    (hx : x ∈ frontier T.carrier) (hxv : x ∉ T.vertexSet) : ¬ T.PointsInward x (-v) := by
  obtain ⟨s, hs, -⟩ := T.existsUnique_mem_sideInterior hx hxv
  obtain ⟨r, hr, ε, -, hball⟩ := T.exists_halfDisc hs
  have hball' z (hz : z ∈ Metric.ball x r) := (hball z hz).1
  rw [pointsInward_iff_of_halfDisc hr hball'] at h ⊢
  rw [Circle.coe_neg, mul_neg, Complex.neg_im, mul_neg, not_lt]
  linarith

/-- An interior point does not lie on a side, so directions are not reflected there. -/
theorem reflectAt_of_mem_interior {x : ℂ} (hx : x ∈ interior T.carrier) (v : Circle) :
    T.reflectAt x v = v :=
  reflectAt_of_forall_notMem (fun s hs => Set.disjoint_left.1 disjoint_interior_frontier hx
    (T.sideInterior_subset_frontier s hs)) v

/-- A vertex lies in no relative interior of a side, so directions are not reflected there. -/
theorem reflectAt_of_mem_vertexSet {x : ℂ} (hx : x ∈ T.vertexSet) (v : Circle) :
    T.reflectAt x v = v :=
  reflectAt_of_forall_notMem
    (fun s hs => Set.disjoint_left.1 (T.disjoint_sideInterior_vertexSet s) hs hx) v

/-- An inward state `(x, v)` is the inward representative of its reflection. -/
theorem PointsInward.inwardRep_reflectAt {x : ℂ} {v : Circle} (h : T.PointsInward x v) :
    T.inwardRep (x, T.reflectAt x v) = (x, v) := by
  by_cases hxv : x ∈ T.vertexSet
  · rw [reflectAt_of_mem_vertexSet hxv, PointsInward.inwardRep_eq (q := (x, v)) h]
  by_cases hx : x ∈ frontier T.carrier
  · rw [inwardRep_of_not_pointsInward (h.not_pointsInward_reflectAt hx hxv), reflectAt_reflectAt]
  · have hxi : x ∈ interior T.carrier := by
      by_contra hxi
      exact hx ⟨subset_closure h.mem_carrier, hxi⟩
    rw [reflectAt_of_mem_interior hxi, PointsInward.inwardRep_eq (q := (x, v)) h]

/-- **States of the phase space have well-defined inward representatives**: identified states
one of which has an inward representative have the same inward representative. -/
theorem PhaseRel.inwardRep_eq {p p' : T.carrier × Circle} (hp : T.PhaseRel p p')
    (h : T.PointsInward p.1 (T.inwardRep (p.1, p.2)).2) :
    T.inwardRep (p'.1, p'.2) = T.inwardRep (p.1, p.2) := by
  rcases phaseRel_iff.1 hp with rfl | ⟨h₁, s, hs, h₂⟩
  · rfl
  rw [← h₁, h₂, ← reflectAt_of_mem_sideInterior hs]
  by_cases hq : T.PointsInward p.1 p.2
  · rw [hq.inwardRep_reflectAt, PointsInward.inwardRep_eq (q := ((p.1 : ℂ), p.2)) hq]
  · rw [inwardRep_of_not_pointsInward (q := ((p.1 : ℂ), p.2)) hq] at h ⊢
    exact PointsInward.inwardRep_eq (q := ((p.1 : ℂ), T.reflectAt p.1 p.2)) h

variable (T) in
/-- **Time reversal on inward states**: the inward representative of `(x, -v)`. -/
noncomputable def reverse (q : ℂ × Circle) : ℂ × Circle :=
  T.inwardRep (q.1, -q.2)

theorem reverse_def (q : ℂ × Circle) : T.reverse q = T.inwardRep (q.1, -q.2) :=
  (rfl)

@[simp]
theorem reverse_fst (q : ℂ × Circle) : (T.reverse q).1 = q.1 :=
  inwardRep_fst _

/-- At an interior point, time reversal is `(x, v) ↦ (x, -v)`. -/
theorem reverse_of_mem_interior {q : ℂ × Circle} (hq : q.1 ∈ interior T.carrier) :
    T.reverse q = (q.1, -q.2) :=
  PointsInward.inwardRep_eq (q := (q.1, -q.2)) (pointsInward_of_mem_interior hq _)

/-- At a point of the relative interior of a side `S`, the reversal of an inward state `(x, v)` is
`(x, -σ_S v)`; at a vertex it is `(x, -v)`. -/
theorem PointsInward.reverse_of_mem_frontier {q : ℂ × Circle} (h : T.PointsInward q.1 q.2)
    (hq : q.1 ∈ frontier T.carrier) :
    T.reverse q = (q.1, T.reflectAt q.1 (-q.2)) := by
  rw [reverse_def]
  by_cases hqv : q.1 ∈ T.vertexSet
  · rw [reflectAt_of_mem_vertexSet hqv]
    by_cases hneg : T.PointsInward q.1 (-q.2)
    · exact PointsInward.inwardRep_eq (q := (q.1, -q.2)) hneg
    · rw [inwardRep_of_not_pointsInward (q := (q.1, -q.2)) hneg, reflectAt_of_mem_vertexSet hqv]
  · exact inwardRep_of_not_pointsInward (q := (q.1, -q.2)) (h.not_pointsInward_neg hq hqv)

/-- Time reversal is an involution on inward states. -/
theorem PointsInward.reverse_reverse {q : ℂ × Circle} (h : T.PointsInward q.1 q.2) :
    T.reverse (T.reverse q) = q := by
  by_cases hq : q.1 ∈ frontier T.carrier
  · rw [h.reverse_of_mem_frontier hq, reverse_def]
    dsimp only
    rw [← reflectAt_neg, neg_neg, h.inwardRep_reflectAt]
  · have hqi : q.1 ∈ interior T.carrier := by
      by_contra hqi
      exact hq ⟨subset_closure h.mem_carrier, hqi⟩
    rw [reverse_of_mem_interior hqi, reverse_of_mem_interior (by exact hqi)]
    simp

/-- The reversal of the state at time `0 < u ≤ τ` on the first flight of `(x, v)` is
`(x + u v, -v)`, and it flies back through the interior until time `u`. -/
private theorem reverse_trajectory_of_mem_Ioc {q : ℂ × Circle} (h : T.IsForwardRegular q) {u : ℝ}
    (hu : u ∈ Ioc 0 (T.flightTime q.1 q.2)) :
    T.reverse (T.trajectory q u) = (q.1 + u * (q.2 : ℂ), -q.2) := by
  rcases hu.2.lt_or_eq with hlt | rfl
  · have htraj : T.trajectory q u = (q.1 + u * (q.2 : ℂ), q.2) := by
      have := h.trajectory_add_of_mem_Ico ⟨hu.1.le, hlt⟩ le_rfl
      rwa [add_zero, (h.add_mul ⟨hu.1.le, hlt⟩).1.trajectory_zero] at this
    rw [htraj, reverse_of_mem_interior (h.1.add_mul_mem_interior ⟨hu.1, hlt⟩)]
  · have h1 := h.collisionState 1
    have htraj : T.trajectory q (T.flightTime q.1 q.2) = T.bounce q := by
      have := h.trajectory_collisionTime_add 1 le_rfl
      rwa [add_zero, h1.1.trajectory_zero, collisionTime_one, collisionState_one] at this
    rw [collisionState_one] at h1
    rw [htraj, h1.1.reverse_of_mem_frontier (bounce_fst q ▸ h.1.hitPoint_mem_frontier),
      bounce_snd, bounce_fst, reflectAt_neg, reflectAt_reflectAt, hitPoint_def]

/-- The first flight, run backwards: from `y = x + u v`, with `0 < u ≤ τ`, the state `(y, -v)`
points inward, is at `x` at time `u`, and does not meet the frontier before. -/
private theorem PointsInward.reverse_flight {q : ℂ × Circle} (h : T.PointsInward q.1 q.2) {u : ℝ}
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
private theorem isForwardRegular_reverse_trajectory_of_mem_Icc {q : ℂ × Circle}
    (h : T.IsForwardRegular q) (h' : T.IsForwardRegular (T.reverse q)) {u : ℝ}
    (hu : u ∈ Icc 0 (T.flightTime q.1 q.2)) :
    T.IsForwardRegular (T.reverse (T.trajectory q u)) ∧
      T.trajectory (T.reverse (T.trajectory q u)) u = T.reverse q := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · rw [h.1.trajectory_zero]
    exact ⟨h', h'.1.trajectory_zero⟩
  have huv : (T.reverse (T.trajectory q u)).1 ∉ T.vertexSet := by
    rw [reverse_fst]
    exact (h.trajectory hu.1).notMem_vertexSet
  rw [reverse_trajectory_of_mem_Ioc h ⟨hu0, hu.2⟩] at huv ⊢
  obtain ⟨hin, hend, hle⟩ := h.1.reverse_flight ⟨hu0, hu.2⟩
  -- The later collision states of the reversed state are those of the reversal of `q`.
  have hreg (hcoll : ∀ n, ∃ m, T.collisionState (q.1 + u * (q.2 : ℂ), -q.2) (n + 1) =
      T.collisionState (T.reverse q) m) : T.IsForwardRegular (q.1 + u * (q.2 : ℂ), -q.2) := by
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
    have hb : T.collisionState (q.1 + u * (q.2 : ℂ), -q.2) 1 = T.reverse q := by
      rw [collisionState_one, h.1.reverse_of_mem_frontier hq]
      exact Prod.ext (by rw [bounce_fst, hhit]) (by rw [bounce_snd, hhit])
    have hr := hreg fun n => ⟨n, by rw [collisionState_succ', ← collisionState_one, hb]⟩
    refine ⟨hr, ?_⟩
    have := hr.trajectory_collisionTime_add 1 le_rfl
    rwa [add_zero, hb, h'.1.trajectory_zero, collisionTime_one, hτ] at this
  · -- The reversed flight passes through `x`.
    have hqi : q.1 ∈ interior T.carrier := by
      by_contra hqi
      exact hq ⟨subset_closure h.1.mem_carrier, hqi⟩
    have hlt : u < T.flightTime (q.1 + u * (q.2 : ℂ)) (-q.2) := by
      refine hle.lt_of_ne fun heq => hq ?_
      have := hin.hitPoint_mem_frontier
      rwa [hitPoint_def, ← heq, hend] at this
    have hrev : T.reverse q = (q.1 + u * (q.2 : ℂ) + u * ((-q.2 : Circle) : ℂ), -q.2) := by
      rw [reverse_of_mem_interior hqi, hend]
    have hr := hreg fun n =>
      ⟨n + 1, by rw [hrev, collisionState_add_mul_succ (T := T) ⟨hu0.le, hlt⟩]⟩
    refine ⟨hr, ?_⟩
    have := hr.trajectory_add_of_mem_Ico ⟨hu0.le, hlt⟩ le_rfl
    dsimp only at this
    rwa [add_zero, ← hrev, h'.1.trajectory_zero] at this

/-- Time reversal, by induction on the number of collisions. -/
private theorem isForwardRegular_reverse_trajectory_aux (n : ℕ) :
    ∀ {q : ℂ × Circle}, T.IsForwardRegular q → T.IsForwardRegular (T.reverse q) →
      ∀ {t : ℝ}, t ∈ Ico (T.collisionTime q n) (T.collisionTime q (n + 1)) →
        T.IsForwardRegular (T.reverse (T.trajectory q t)) ∧
          T.trajectory (T.reverse (T.trajectory q t)) t = T.reverse q := by
  induction n with
  | zero =>
    intro q h h' t ht
    rw [collisionTime_zero, zero_add, collisionTime_one] at ht
    exact isForwardRegular_reverse_trajectory_of_mem_Icc h h' (Ico_subset_Icc_self ht)
  | succ n ih =>
    intro q h h' t ht
    have hτ := h.1.flightTime_pos
    obtain ⟨h₁, h₂⟩ := isForwardRegular_reverse_trajectory_of_mem_Icc h h' ⟨hτ.le, le_rfl⟩
    have htraj : T.trajectory q (T.flightTime q.1 q.2) = T.collisionState q 1 := by
      have := h.trajectory_collisionTime_add 1 le_rfl
      rwa [add_zero, (h.collisionState 1).1.trajectory_zero, collisionTime_one] at this
    rw [htraj] at h₁ h₂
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
theorem reverse_trajectory (h : T.IsForwardRegular q) (h' : T.IsForwardRegular (T.reverse q))
    {t : ℝ} (ht : 0 ≤ t) : T.IsForwardRegular (T.reverse (T.trajectory q t)) :=
  let ⟨n, hn⟩ := h.exists_mem_Ico ht
  (isForwardRegular_reverse_trajectory_aux n h h' hn).1

/-- **Reversibility.** If `q` and its reversal are forward regular, then the trajectory of the
reversal of the state reached at time `t` returns to the reversal of `q` at time `t`. -/
theorem trajectory_reverse_trajectory (h : T.IsForwardRegular q)
    (h' : T.IsForwardRegular (T.reverse q)) {t : ℝ} (ht : 0 ≤ t) :
    T.trajectory (T.reverse (T.trajectory q t)) t = T.reverse q :=
  let ⟨n, hn⟩ := h.exists_mem_Ico ht
  (isForwardRegular_reverse_trajectory_aux n h h' hn).2

end IsForwardRegular

end PolygonalTable

end TauCeti
