/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PhaseSpace
public import TauCeti.Dynamics.Billiard.PolygonalTable.ForwardRegular
public import TauCeti.Dynamics.Billiard.PolygonalTable.Unfolding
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
  trajectory is defined for all times `t ≥ 0` in both directions.
* `TauCeti.PolygonalTable.measurableSet_singularSet`: the singular set is Borel.
* `TauCeti.PolygonalTable.liouville_singularSet`: **the singular set is `μ_P`-null.** A state with
  interior position whose trajectory reaches the vertex `c` lies on the line in its own direction
  through `g⁻¹ c`, for one of the countably many elements `g` of the unfolding group
  (`TauCeti.PolygonalTable.unfoldingGroup`); for a fixed direction these are countably many lines,
  so Fubini's theorem applies.
* `TauCeti.PolygonalTable.mk_trajectory_notMem_singularSet`: the complement of the singular set is
  invariant under trajectories.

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
    have hrep := hrel.inwardRep_eq (by simpa using hreg.pointsInward)
    have hpos : (p'.1 : ℂ) = p.1 := by simpa using congrArg Prod.fst hrep
    rw [← hrep] at hreg
    rcases h with h | ⟨s, hs, h⟩ | ⟨hin, n, hn⟩
    · exact hv (hpos ▸ h)
    · have hnot := not_pointsInward_of_mem_sideInterior hs h
      have hin := hreg.pointsInward
      rw [inwardRep_of_not_pointsInward (q := ((p'.1 : ℂ), p'.2)) hnot,
        reflectAt_of_mem_sideInterior hs] at hin
      refine not_pointsInward_of_mem_sideInterior hs ?_ hin
      rw [Billiard.im_conj_mul_directionReflection, h, neg_zero]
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
    · have hnot : ¬ T.PointsInward p.1 p.2 := fun h =>
        hin (by rwa [PointsInward.inwardRep_eq (q := ((p.1 : ℂ), p.2)) h])
      have hfr : (p.1 : ℂ) ∈ frontier T.carrier :=
        ⟨subset_closure p.1.property, fun hi => hnot (pointsInward_of_mem_interior hi _)⟩
      obtain ⟨s, hs, -⟩ := T.existsUnique_mem_sideInterior hfr hv
      refine mk_mem_forwardSingularSet_of_mem_sideInterior hs (by_contra fun h => hnot ?_)
      rw [pointsInward_iff_not_pointsInward_directionReflection hs h,
        ← reflectAt_of_mem_sideInterior hs]
      rwa [inwardRep_of_not_pointsInward (q := ((p.1 : ℂ), p.2)) hnot] at hin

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
      T.IsForwardRegular (T.reverse ((p.1 : ℂ), p.2)) := by
  rw [mk_notMem_singularSet_iff', PointsInward.inwardRep_eq (q := ((p.1 : ℂ), p.2)) hp,
    reverse_def]

/-- **The complement of the singular set is invariant under trajectories.** If an inward state
represents a state outside the singular set, then so do all states of its trajectory. The backward
trajectory is covered by `TauCeti.PolygonalTable.flip_mem_singularSet_iff`. -/
theorem mk_trajectory_notMem_singularSet {p : T.carrier × Circle} (hp : T.PointsInward p.1 p.2)
    (h : PhaseSpace.mk p ∉ T.singularSet) {t : ℝ} (ht : 0 ≤ t)
    (hmem : (T.trajectory ((p.1 : ℂ), p.2) t).1 ∈ T.carrier) :
    PhaseSpace.mk (⟨_, hmem⟩, (T.trajectory ((p.1 : ℂ), p.2) t).2) ∉ T.singularSet := by
  obtain ⟨h₁, h₂⟩ := (mk_notMem_singularSet_iff hp).1 h
  exact (mk_notMem_singularSet_iff (h₁.trajectory ht).pointsInward).2
    ⟨h₁.trajectory ht, h₁.reverse_trajectory h₂ ht⟩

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

/-- If the trajectory of an inward state reaches a vertex `c` after the start, then the state lies
on the line in its own direction through `g⁻¹ c`, for an element `g` of the unfolding group. -/
theorem PointsInward.exists_im_conj_mul_eq_zero {q : ℂ × Circle} (h : T.PointsInward q.1 q.2)
    {n : ℕ} (hn : (T.collisionState q (n + 1)).1 ∈ T.vertexSet) :
    ∃ g ∈ T.unfoldingGroup, ∃ c ∈ T.vertexSet, (conj (q.2 : ℂ) * (q.1 - g.symm c)).im = 0 := by
  classical
  -- Up to the first vertex, the trajectory unfolds to a straight line.
  have hex : ∃ n, (T.collisionState q (n + 1)).1 ∈ T.vertexSet := ⟨n, hn⟩
  obtain ⟨g, hg, hpos, -⟩ :=
    h.exists_mem_unfoldingGroup_collisionState_succ fun k hk => Nat.find_min hex hk
  refine ⟨g, hg, _, Nat.find_spec hex, ?_⟩
  rw [hpos, AffineIsometryEquiv.symm_apply_apply, sub_add_cancel_left, mul_neg,
    mul_left_comm, Circle.conj_coe_mul_self, mul_one, Complex.neg_im, Complex.ofReal_im, neg_zero]

/-- The states lying on the line in their own direction through a given point are null. -/
private theorem prod_setOf_im_conj_mul_eq_zero (a : ℂ) :
    (volume.comap ((↑) : T.carrier → ℂ)).prod circleArcLength
      {p | (conj (p.2 : ℂ) * ((p.1 : ℂ) - a)).im = 0} = 0 := by
  have hc : IsClosed {p : T.carrier × Circle | (conj (p.2 : ℂ) * ((p.1 : ℂ) - a)).im = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  rw [Measure.prod_apply_symm hc.measurableSet, lintegral_eq_zero_iff'
    (measurable_measure_prodMk_right hc.measurableSet).aemeasurable]
  refine Filter.Eventually.of_forall fun v => ?_
  -- For a fixed direction, this is a translated line.
  let L : ℂ →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.mulLeft ℝ (conj (v : ℂ))
  have hL (z : ℂ) : L z = (conj (v : ℂ) * z).im := rfl
  have hne : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have h : L (Complex.I * v) = 0 := LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top)
    rw [hL, mul_left_comm, Circle.conj_coe_mul_self] at h
    simp at h
  change volume.comap ((↑) : T.carrier → ℂ) {x | (conj (v : ℂ) * ((x : ℂ) - a)).im = 0} = 0
  rw [comap_subtypeVal_apply T.isClosed_carrier.measurableSet]
  refine measure_mono_null (t := (fun z => z - a) ⁻¹' (LinearMap.ker L : Set ℂ)) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact LinearMap.mem_ker.2 ((hL _).trans hx)
  · simp only [sub_eq_add_neg, measure_preimage_add_right]
    exact Measure.addHaar_submodule _ _ hne

variable (T) in
/-- **The singular set is `μ_P`-null.** -/
theorem liouville_singularSet : T.liouville T.singularSet = 0 := by
  have : Countable T.vertexSet := T.finite_vertexSet.countable.to_subtype
  set A : Set (T.carrier × Circle) := ⋃ (g : T.unfoldingGroup) (c : T.vertexSet),
    {p | (conj (p.2 : ℂ) * ((p.1 : ℂ) - (g : ℂ ≃ᵃⁱ[ℝ] ℂ).symm c)).im = 0}
  have hA : (volume.comap ((↑) : T.carrier → ℂ)).prod circleArcLength A = 0 :=
    measure_iUnion_null fun g => measure_iUnion_null fun c => prod_setOf_im_conj_mul_eq_zero _
  -- The states with interior position reaching a vertex lie in `A`.
  have hsub (p : T.carrier × Circle) (hp : (p.1 : ℂ) ∉ frontier T.carrier)
      (h : PhaseSpace.mk p ∈ T.forwardSingularSet) : p ∈ A := by
    obtain ⟨p', hp', h⟩ := h
    have hpos : p'.1 = p.1 := by simpa using congrArg PhaseSpace.position hp'
    have hpp : p' = p := ((phaseRel_iff_of_forall_notMem fun s hs =>
      hp (T.sideInterior_subset_frontier s (hpos ▸ hs))).1 (PhaseSpace.mk_eq_mk.1 hp')).symm
    subst hpp
    rcases h with h | ⟨s, hs, -⟩ | ⟨hin, n, hn⟩
    · exact (hp (T.vertexSet_subset_frontier h)).elim
    · exact (hp (T.sideInterior_subset_frontier s hs)).elim
    · obtain ⟨g, hg, c, hc, h⟩ :=
        PointsInward.exists_im_conj_mul_eq_zero (q := ((p'.1 : ℂ), p'.2)) hin hn
      exact mem_iUnion₂.2 ⟨⟨g, hg⟩, ⟨c, hc⟩, h⟩
  have hcover : T.singularSet ⊆ {z | (PhaseSpace.position z : ℂ) ∈ frontier T.carrier} ∪
      (T.singularSet ∩ {z | (PhaseSpace.position z : ℂ) ∈ frontier T.carrier}ᶜ) := by
    intro z hz
    by_cases h : (PhaseSpace.position z : ℂ) ∈ frontier T.carrier
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  refine measure_mono_null hcover (measure_union_null
    T.liouville_setOf_position_mem_frontier_eq_zero ?_)
  have hF : MeasurableSet {z : T.PhaseSpace | (PhaseSpace.position z : ℂ) ∈ frontier T.carrier} :=
    (measurable_subtypeVal.comp PhaseSpace.measurable_position) isClosed_frontier.measurableSet
  rw [liouville_apply T (T.measurableSet_singularSet.inter hF.compl)]
  refine mul_eq_zero_of_right _ (measure_mono_null ?_ hA)
  rintro p ⟨hp | hp, hpf⟩
  · exact hsub p (by simpa using hpf) hp
  · have h := hsub (p.1, -p.2) (by simpa using hpf) (by simpa using hp)
    simp only [A, mem_iUnion, mem_ofPred_eq, Circle.coe_neg, map_neg, neg_mul, Complex.neg_im,
      neg_eq_zero] at h ⊢
    exact h

end PolygonalTable

end TauCeti
