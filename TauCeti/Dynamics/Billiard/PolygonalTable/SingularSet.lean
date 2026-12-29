/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PhaseSpace
public import TauCeti.Dynamics.Billiard.PolygonalTable.ForwardRegular
public import TauCeti.Dynamics.Billiard.PolygonalTable.Unfolding
import TauCeti.Dynamics.Billiard.PolygonalTable.Frontier
import TauCeti.Dynamics.Billiard.PolygonalTable.Measurable
import TauCeti.Analysis.Complex.Circle.Basic

/-!
# The singular set of a polygonal billiard table

A state of the phase space `Z_P` of a polygonal table is *singular* when its forward or backward
trajectory reaches a vertex or runs along a side. The backward trajectory is the forward trajectory
of the time-reversed state `J(x, v) = (x, -v)`. A trajectory can only start to run along a side at
its initial point, since at a later point of the relative interior of a side it arrives, and
leaves, in a direction that is not parallel to the side
(`TauCeti.PolygonalTable.PointsInward.im_conj_direction_mul_ne_zero`). So a state has a singular
forward trajectory when it is represented by some `(x, v)` such that `x` is a vertex, or `x` lies
in the relative interior of a side parallel to `v`, or `(x, v)` points inward and a collision point
of its trajectory is a vertex.

## Main definitions

* `TauCeti.PolygonalTable.forwardSingularSet`: the states whose forward trajectory reaches a
  vertex or runs along a side.
* `TauCeti.PolygonalTable.singularSet`: the singular set `Σ`, the states whose forward or backward
  trajectory reaches a vertex or runs along a side.

## Main results

* `TauCeti.PolygonalTable.mk_notMem_singularSet_iff`: an inward state is regular exactly when it
  and its reversal are forward regular (`TauCeti.PolygonalTable.IsForwardRegular`), so its
  trajectory is defined for all times `t ≥ 0` in both directions. In terms of the inward
  representative of a state of the phase space, this is
  `TauCeti.PolygonalTable.notMem_singularSet_iff`.
* `TauCeti.PolygonalTable.measurableSet_singularSet`: the singular set is Borel.
* `TauCeti.PolygonalTable.volume_setOf_mk_mem_singularSet_eq_zero`: for every direction `v`, the
  positions `x` such that `(x, v)` is singular are Lebesgue-null. A state with interior position
  whose trajectory reaches a vertex lies on the line in its own direction through `g⁻¹ c`, for some
  vertex `c` and one of the countably many elements `g` of the unfolding group
  (`TauCeti.PolygonalTable.unfoldingGroup`); for a fixed direction these are countably many lines.
  So regular states exist near every position, in every direction
  (`TauCeti.PolygonalTable.exists_mk_notMem_singularSet`).
* `TauCeti.PolygonalTable.liouville_singularSet_eq_zero`: **the singular set is `μ_P`-null**, by
  Fubini's theorem.
* `TauCeti.PolygonalTable.mk_trajectory_notMem_singularSet`: the complement of the singular set is
  invariant under trajectories at times `t ≥ 0`.

## References

* N. Chernov, R. Markarian, *Chaotic Billiards*, Mathematical Surveys and Monographs 127, AMS
  (2006), Chapter 2.
* C. Boldrighini, M. Keane, F. Marchetti, *Billiards in polygons*, Ann. Probab. 6 (1978),
  Section 2.
-/

public section

open MeasureTheory Set ComplexConjugate

namespace TauCeti

namespace PolygonalTable

variable (T : PolygonalTable)

/-- The states whose **forward trajectory reaches a vertex or runs along a side**: the states
represented by some `(x, v)` such that `x` is a vertex, or `x` lies in the relative interior of a
side parallel to `v`, or `(x, v)` points inward and a later collision point of its trajectory is a
vertex. -/
def forwardSingularSet : Set T.PhaseSpace :=
  {z | ∃ p : T.carrier × Circle, PhaseSpace.mk p = z ∧
    ((p.1 : ℂ) ∈ T.vertexSet ∨
      (∃ s : T.Side, (p.1 : ℂ) ∈ T.sideInterior s ∧
        (conj (s.direction : ℂ) * (p.2 : ℂ)).im = 0) ∨
      (T.PointsInward p.1 p.2 ∧
        ∃ n, (T.collisionState ((p.1 : ℂ), p.2) (n + 1)).1 ∈ T.vertexSet))}

/-- **The singular set `Σ`** of a polygonal table: the states of the phase space whose forward or
backward trajectory reaches a vertex or runs along a side. The backward trajectory is the forward
trajectory of the time-reversed state. -/
noncomputable def singularSet : Set T.PhaseSpace :=
  T.forwardSingularSet ∪ PhaseSpace.flip ⁻¹' T.forwardSingularSet

variable {T}

theorem mem_forwardSingularSet_iff {z : T.PhaseSpace} :
    z ∈ T.forwardSingularSet ↔ ∃ p : T.carrier × Circle, PhaseSpace.mk p = z ∧
      ((p.1 : ℂ) ∈ T.vertexSet ∨
        (∃ s : T.Side, (p.1 : ℂ) ∈ T.sideInterior s ∧
          (conj (s.direction : ℂ) * (p.2 : ℂ)).im = 0) ∨
        (T.PointsInward p.1 p.2 ∧
          ∃ n, (T.collisionState ((p.1 : ℂ), p.2) (n + 1)).1 ∈ T.vertexSet)) :=
  Iff.rfl

theorem mem_singularSet_iff {z : T.PhaseSpace} :
    z ∈ T.singularSet ↔ z ∈ T.forwardSingularSet ∨ PhaseSpace.flip z ∈ T.forwardSingularSet :=
  Iff.rfl

/-- **The singular set is invariant under time reversal.** -/
@[simp]
theorem flip_mem_singularSet_iff {z : T.PhaseSpace} :
    PhaseSpace.flip z ∈ T.singularSet ↔ z ∈ T.singularSet := by
  rw [mem_singularSet_iff, mem_singularSet_iff, PhaseSpace.flip_flip, or_comm]

/-- A state whose position is a vertex is singular. -/
theorem mk_mem_forwardSingularSet_of_mem_vertexSet {p : T.carrier × Circle}
    (hp : (p.1 : ℂ) ∈ T.vertexSet) : PhaseSpace.mk p ∈ T.forwardSingularSet :=
  ⟨p, rfl, Or.inl hp⟩

/-- **A state running along a side is singular.** -/
theorem mk_mem_forwardSingularSet_of_mem_sideInterior {p : T.carrier × Circle} {s : T.Side}
    (hs : (p.1 : ℂ) ∈ T.sideInterior s) (hv : (conj (s.direction : ℂ) * (p.2 : ℂ)).im = 0) :
    PhaseSpace.mk p ∈ T.forwardSingularSet :=
  ⟨p, rfl, Or.inr (Or.inl ⟨s, hs, hv⟩)⟩

/-- **A state has a regular forward trajectory exactly when its inward representative is forward
regular.** -/
theorem mk_notMem_forwardSingularSet_iff {p : T.carrier × Circle} :
    PhaseSpace.mk p ∉ T.forwardSingularSet ↔
      T.IsForwardRegular (T.inwardRep ((p.1 : ℂ), p.2)) := by
  rw [← not_iff_not, not_not]
  constructor
  · rintro ⟨p', hp', h⟩ hreg
    have hrel := PhaseSpace.mk_eq_mk.1 hp'.symm
    have hv : (p.1 : ℂ) ∉ T.vertexSet := by simpa using hreg.notMem_vertexSet
    have hrep := hrel.inwardRep_eq
    have hpos : (p'.1 : ℂ) = p.1 := by simpa using congrArg Prod.fst hrep
    rw [← hrep] at hreg
    rcases h with h | ⟨s, hs, h⟩ | ⟨hin, n, hn⟩
    · exact hv (hpos ▸ h)
    · exact (pointsInward_inwardRep_iff (q := ((p'.1 : ℂ), p'.2)) p'.1.property (hpos ▸ hv)).1
        (by simpa using hreg.pointsInward) s hs h
    · rw [PointsInward.inwardRep_eq (q := ((p'.1 : ℂ), p'.2)) hin] at hreg
      exact hreg.collisionState_notMem_vertexSet _ hn
  · intro hreg
    by_cases hv : (p.1 : ℂ) ∈ T.vertexSet
    · exact mk_mem_forwardSingularSet_of_mem_vertexSet hv
    by_cases hin : T.PointsInward p.1 (T.inwardRep ((p.1 : ℂ), p.2)).2
    · have hrep : T.inwardRep ((p.1 : ℂ), p.2) =
          ((p.1 : ℂ), (T.inwardRep ((p.1 : ℂ), p.2)).2) := Prod.ext (by simp) rfl
      rw [hrep, isForwardRegular_iff, not_and, not_forall] at hreg
      obtain ⟨n, hn⟩ := hreg hin
      rw [not_not] at hn
      cases n with
      | zero => exact (hv (by simpa using hn)).elim
      | succ n =>
        exact ⟨(p.1, (T.inwardRep ((p.1 : ℂ), p.2)).2), PhaseSpace.mk_inwardRep p,
          Or.inr (Or.inr ⟨hin, n, hn⟩)⟩
    · have hside := mt (pointsInward_inwardRep_iff (q := ((p.1 : ℂ), p.2)) p.1.property hv).2 hin
      push Not at hside
      obtain ⟨s, hs, h⟩ := hside
      exact mk_mem_forwardSingularSet_of_mem_sideInterior hs h

/-- A state is regular exactly when the inward representatives of the state and of its reversal are
forward regular. -/
theorem mk_notMem_singularSet_iff' {p : T.carrier × Circle} :
    PhaseSpace.mk p ∉ T.singularSet ↔ T.IsForwardRegular (T.inwardRep ((p.1 : ℂ), p.2)) ∧
      T.IsForwardRegular (T.inwardRep ((p.1 : ℂ), -p.2)) := by
  rw [mem_singularSet_iff, not_or, mk_notMem_forwardSingularSet_iff, PhaseSpace.flip_mk,
    mk_notMem_forwardSingularSet_iff]

/-- **An inward state is regular exactly when it and its reversal are forward regular.** -/
theorem mk_notMem_singularSet_iff {p : T.carrier × Circle} (hp : T.PointsInward p.1 p.2) :
    PhaseSpace.mk p ∉ T.singularSet ↔ T.IsForwardRegular ((p.1 : ℂ), p.2) ∧
      T.IsForwardRegular (T.inwardFlip ((p.1 : ℂ), p.2)) := by
  rw [mk_notMem_singularSet_iff', PointsInward.inwardRep_eq (q := ((p.1 : ℂ), p.2)) hp,
    inwardFlip_def]

/-- **A state is regular exactly when its inward representative and the reversal of it are forward
regular.** -/
theorem notMem_singularSet_iff {z : T.PhaseSpace} :
    z ∉ T.singularSet ↔ T.IsForwardRegular z.inwardRep ∧
      T.IsForwardRegular (T.inwardFlip z.inwardRep) := by
  induction z using PhaseSpace.ind with | h p
  rw [mk_notMem_singularSet_iff', ← PhaseSpace.inwardRep_flip, PhaseSpace.flip_mk,
    PhaseSpace.inwardRep_mk, PhaseSpace.inwardRep_mk]

/-- The position of a regular state is not a vertex. -/
theorem PhaseSpace.position_notMem_vertexSet {z : T.PhaseSpace} (hz : z ∉ T.singularSet) :
    (z.position : ℂ) ∉ T.vertexSet := by
  rw [← PhaseSpace.inwardRep_fst]
  exact (notMem_singularSet_iff.1 hz).1.notMem_vertexSet

/-- **The complement of the singular set is invariant under trajectories.** If an inward state
represents a state outside the singular set, then so do all states of its trajectory at times
`t ≥ 0`. The backward trajectory is covered by `TauCeti.PolygonalTable.flip_mem_singularSet_iff`.
-/
theorem mk_trajectory_notMem_singularSet {p : T.carrier × Circle} (hp : T.PointsInward p.1 p.2)
    (h : PhaseSpace.mk p ∉ T.singularSet) {t : ℝ} (ht : 0 ≤ t)
    (hmem : (T.trajectory ((p.1 : ℂ), p.2) t).1 ∈ T.carrier) :
    PhaseSpace.mk (⟨_, hmem⟩, (T.trajectory ((p.1 : ℂ), p.2) t).2) ∉ T.singularSet := by
  obtain ⟨h₁, h₂⟩ := (mk_notMem_singularSet_iff hp).1 h
  exact (mk_notMem_singularSet_iff (h₁.trajectory ht).pointsInward).2
    ⟨h₁.trajectory ht, h₁.inwardFlip_trajectory h₂ ht⟩

/-! ### The singular set is Borel and null -/

variable (T) in
/-- **The forward singular set is Borel.** -/
theorem measurableSet_forwardSingularSet : MeasurableSet T.forwardSingularSet := by
  have h : MeasurableSet (PhaseSpace.mk ⁻¹' T.forwardSingularSetᶜ) := by
    have heq : PhaseSpace.mk ⁻¹' T.forwardSingularSetᶜ =
        (fun p : T.carrier × Circle => T.inwardRep ((p.1 : ℂ), p.2)) ⁻¹'
          {q | T.IsForwardRegular q} :=
      ext fun _ => mk_notMem_forwardSingularSet_iff
    rw [heq]
    exact (measurable_inwardRep.comp ((measurable_subtypeVal.comp measurable_fst).prodMk
      measurable_snd)) measurableSet_setOf_isForwardRegular
  exact MeasurableSet.compl_iff.1 (PhaseSpace.measurableSet_iff.2 h)

variable (T) in
/-- **The singular set is Borel.** -/
theorem measurableSet_singularSet : MeasurableSet T.singularSet :=
  T.measurableSet_forwardSingularSet.union
    (PhaseSpace.measurable_flip T.measurableSet_forwardSingularSet)

/-- If the trajectory of an inward state reaches a vertex after the start, then for some vertex `c`
and some element `g` of the unfolding group, the state lies on the line in its own direction
through `g⁻¹ c`. -/
theorem PointsInward.exists_im_conj_mul_eq_zero {q : ℂ × Circle} (h : T.PointsInward q.1 q.2)
    {n : ℕ} (hn : (T.collisionState q (n + 1)).1 ∈ T.vertexSet) :
    ∃ g ∈ T.unfoldingGroup, ∃ c ∈ T.vertexSet, (conj (q.2 : ℂ) * (q.1 - g.symm c)).im = 0 := by
  -- Up to the first vertex, the trajectory unfolds to a straight line.
  obtain ⟨g, hg, t, -, hv⟩ := h.exists_mem_unfoldingGroup_vertex hn
  refine ⟨g, hg, _, hv, ?_⟩
  simp [mul_left_comm, Circle.conj_coe_mul_self]

/-- The points `x` such that the line through `x` in the direction `v` contains a given point form a
line, so they are null. -/
private theorem volume_setOf_im_conj_mul_sub_eq_zero (v : Circle) (a : ℂ) :
    volume {x : ℂ | (conj (v : ℂ) * (x - a)).im = 0} = 0 := by
  let L : ℂ →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.mulLeft ℝ (conj (v : ℂ))
  have hL (z : ℂ) : L z = (conj (v : ℂ) * z).im := by simp [L]
  have hne : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have h : L (Complex.I * v) = 0 := LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top)
    rw [hL, mul_left_comm, Circle.conj_coe_mul_self] at h
    simp at h
  refine measure_mono_null (t := (fun z => z - a) ⁻¹' (LinearMap.ker L : Set ℂ)) ?_ ?_
  · exact fun x hx => LinearMap.mem_ker.2 ((hL _).trans hx)
  · simp only [sub_eq_add_neg, measure_preimage_add_right]
    exact Measure.addHaar_submodule _ _ hne

variable (T) in
/-- **For every direction `v`, almost every position `x` gives a regular state `(x, v)`.** -/
theorem volume_setOf_mk_mem_singularSet_eq_zero (v : Circle) :
    volume.comap ((↑) : T.carrier → ℂ) {x | PhaseSpace.mk (x, v) ∈ T.singularSet} = 0 := by
  have : Countable T.vertexSet := T.finite_vertexSet.countable.to_subtype
  set A : Set ℂ := ⋃ (g : T.unfoldingGroup) (c : T.vertexSet),
    {x | (conj (v : ℂ) * (x - (g : ℂ ≃ᵃⁱ[ℝ] ℂ).symm c)).im = 0}
  have hA : volume A = 0 :=
    measure_iUnion_null fun g => measure_iUnion_null fun c =>
      volume_setOf_im_conj_mul_sub_eq_zero v _
  -- An interior position whose trajectory reaches a vertex lies on one of countably many lines.
  have hsub (x : T.carrier) (w : Circle) (hx : (x : ℂ) ∉ frontier T.carrier)
      (h : PhaseSpace.mk (x, w) ∈ T.forwardSingularSet) :
      ∃ g ∈ T.unfoldingGroup, ∃ c ∈ T.vertexSet, (conj (w : ℂ) * ((x : ℂ) - g.symm c)).im = 0 := by
    obtain ⟨p, hp, h⟩ := h
    have hpos : p.1 = x := by simpa using congrArg PhaseSpace.position hp
    obtain rfl : p = (x, w) := ((phaseRel_iff_of_forall_notMem fun s hs =>
      hx (T.sideInterior_subset_frontier s (hpos ▸ hs))).1 (PhaseSpace.mk_eq_mk.1 hp)).symm
    rcases h with h | ⟨s, hs, -⟩ | ⟨hin, n, hn⟩
    · exact (hx (T.vertexSet_subset_frontier h)).elim
    · exact (hx (T.sideInterior_subset_frontier s hs)).elim
    · exact PointsInward.exists_im_conj_mul_eq_zero (q := ((x : ℂ), w)) hin hn
  rw [comap_subtypeVal_apply T.isClosed_carrier.measurableSet]
  refine measure_mono_null (t := frontier T.carrier ∪ A) ?_
    (measure_union_null T.volume_frontier_carrier hA)
  rintro _ ⟨x, hx, rfl⟩
  by_cases hf : (x : ℂ) ∈ frontier T.carrier
  · exact Or.inl hf
  refine Or.inr ?_
  rcases mem_singularSet_iff.1 hx with hx | hx
  · obtain ⟨g, hg, c, hc, h⟩ := hsub x v hf hx
    exact mem_iUnion₂.2 ⟨⟨g, hg⟩, ⟨c, hc⟩, h⟩
  · rw [PhaseSpace.flip_mk] at hx
    obtain ⟨g, hg, c, hc, h⟩ := hsub x (-v) hf hx
    rw [Circle.coe_neg, map_neg, neg_mul, Complex.neg_im, neg_eq_zero] at h
    exact mem_iUnion₂.2 ⟨⟨g, hg⟩, ⟨c, hc⟩, h⟩

variable (T) in
/-- For every direction `v`, the interior positions `y` for which `(y, v)` is regular are dense in
the table. -/
theorem exists_mk_notMem_singularSet (v : Circle) {U : Set ℂ} (hU : IsOpen U) {x : ℂ}
    (hxU : x ∈ U) (hx : x ∈ T.carrier) :
    ∃ y : T.carrier, (y : ℂ) ∈ U ∧ (y : ℂ) ∈ interior T.carrier ∧
      PhaseSpace.mk (y, v) ∉ T.singularSet := by
  by_contra! hall
  rw [← T.closure_interior] at hx
  obtain ⟨y, hy⟩ := mem_closure_iff.1 hx U hU hxU
  exact (((hU.inter isOpen_interior).preimage continuous_subtypeVal).measure_pos _
    ⟨⟨y, interior_subset hy.2⟩, hy⟩).ne'
    (measure_mono_null (fun y hy => hall y hy.1 hy.2) (T.volume_setOf_mk_mem_singularSet_eq_zero v))

variable (T) in
/-- **The singular set is `μ_P`-null.** -/
theorem liouville_singularSet_eq_zero : T.liouville T.singularSet = 0 := by
  rw [liouville_apply T T.measurableSet_singularSet,
    Measure.prod_apply_symm (PhaseSpace.measurable_mk T.measurableSet_singularSet)]
  refine mul_eq_zero_of_right _ ((lintegral_congr fun v => ?_).trans lintegral_zero)
  exact T.volume_setOf_mk_mem_singularSet_eq_zero v

end PolygonalTable

end TauCeti
