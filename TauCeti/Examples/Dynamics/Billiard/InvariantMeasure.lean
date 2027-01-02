/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.Flow.Liouville
import TauCeti.Dynamics.Billiard.PolygonalTable.Flow.Continuity
import TauCeti.MeasureTheory.Group.Circle.LinearIsometry
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Invariant and noninvariant measures of polygonal billiards

* Free motion `(x, v) ↦ (x + t v, v)` in the plane preserves `Leb ⊗ dθ`, the case without
  reflections of the invariance of the Liouville measure.
* For no polygonal table `P` and no direction `v₀` is the measure `Leb_P ⊗ δ_{v₀}` on the phase
  space invariant under the billiard flow
  (`TauCeti.Examples.not_vaddInvariantMeasure_prod_dirac`): the reflections change the direction.
  For the proof, a regular state `(x₀, v₀)` with interior position is reflected once, and soon
  afterwards it is in the interior with a direction other than `v₀`. The states of this kind form
  an open null set, but by continuity of the flow on the regular states, almost every state
  `(x, v₀)` with `x` near `x₀` is carried into it.
-/

open MeasureTheory Set Topology

public section

namespace TauCeti.Examples

open PolygonalTable

/-- Free motion in the plane preserves `Leb ⊗ dθ`. -/
example (t : ℝ) : MeasurePreserving (fun q : ℂ × Circle => (q.1 + t * (q.2 : ℂ), q.2))
    (volume.prod circleArcLength) (volume.prod circleArcLength) :=
  measurePreserving_add_mul t (AffineIsometryEquiv.refl ℝ ℂ) (MeasurePreserving.id _)

/-- A regular state with interior position and direction `v₀` is at some time in the interior with a
direction other than `v₀`. -/
private theorem exists_vadd_inwardRep_ne {T : PolygonalTable} {x : T.carrier} {v₀ : Circle}
    (hx : (x : ℂ) ∈ interior T.carrier) (hz : PhaseSpace.mk (x, v₀) ∉ T.singularSet) :
    ∃ t : ℝ, ((t +ᵥ PhaseSpace.mk (x, v₀)).position : ℂ) ∈ interior T.carrier ∧
      (t +ᵥ PhaseSpace.mk (x, v₀)).inwardRep.2 ≠ v₀ := by
  have hin : T.PointsInward x v₀ := pointsInward_of_mem_interior hx v₀
  have hrep : (PhaseSpace.mk (x, v₀)).inwardRep = ((x : ℂ), v₀) :=
    PhaseSpace.inwardRep_mk_of_pointsInward (p := (x, v₀)) hin
  have hreg := (notMem_singularSet_iff.1 hz).1
  rw [hrep] at hreg
  have hb := hreg.bounce
  have hτ := hb.pointsInward.flightTime_pos
  set u := T.flightTime (T.bounce ((x : ℂ), v₀)).1 (T.bounce ((x : ℂ), v₀)).2 / 2
  have hu0 : 0 < u := half_pos hτ
  have htraj : T.trajectory ((x : ℂ), v₀) (T.flightTime x v₀ + u) =
      ((T.bounce ((x : ℂ), v₀)).1 + u * ((T.bounce ((x : ℂ), v₀)).2 : ℂ),
        (T.bounce ((x : ℂ), v₀)).2) := by
    have h := hreg.trajectory_collisionTime_add 1 hu0.le
    rw [collisionTime_one, collisionState_one] at h
    exact h.trans (trajectory_of_mem_Ico_flightTime ⟨hu0.le, half_lt_self hτ⟩)
  have hrep' : ((T.flightTime x v₀ + u) +ᵥ PhaseSpace.mk (x, v₀)).inwardRep =
      ((T.bounce ((x : ℂ), v₀)).1 + u * ((T.bounce ((x : ℂ), v₀)).2 : ℂ),
        (T.bounce ((x : ℂ), v₀)).2) := by
    rw [PhaseSpace.inwardRep_vadd hz (add_pos hin.flightTime_pos hu0).le, hrep, htraj]
  refine ⟨T.flightTime x v₀ + u, ?_, ?_⟩
  · rw [← PhaseSpace.inwardRep_fst, hrep']
    exact hb.pointsInward.add_mul_mem_interior ⟨hu0, half_lt_self hτ⟩
  · rw [hrep']
    have hv : T.hitPoint x v₀ ∉ T.vertexSet := by
      simpa only [bounce_fst] using hb.notMem_vertexSet
    obtain ⟨s, hs, -⟩ := T.existsUnique_mem_sideInterior hin.hitPoint_mem_frontier hv
    change (T.bounce ((x : ℂ), v₀)).2 ≠ v₀
    rw [bounce_snd, reflectAt_of_mem_sideInterior hs]
    exact fun h => hin.im_conj_direction_mul_ne_zero hs
      ((Billiard.directionReflection_eq_self_iff _ _).1 h)

/-- The states in the interior with a direction other than `v₀`, as a set of pairs. -/
private theorem mk_preimage_setOf_inwardRep_ne (T : PolygonalTable) (v₀ : Circle) :
    PhaseSpace.mk ⁻¹' {w : T.PhaseSpace | (w.position : ℂ) ∈ interior T.carrier ∧
      w.inwardRep.2 ≠ v₀} =
      {p : T.carrier × Circle | (p.1 : ℂ) ∈ interior T.carrier ∧ p.2 ≠ v₀} := by
  ext p
  simp only [mem_preimage, mem_ofPred_eq, PhaseSpace.position_mk]
  refine and_congr_right fun hp => ?_
  rw [PhaseSpace.inwardRep_mk_of_pointsInward (p := p) (pointsInward_of_mem_interior hp p.2)]

/-- The states in the interior with a direction other than `v₀` form an open set. -/
private theorem isOpen_setOf_inwardRep_ne (T : PolygonalTable) (v₀ : Circle) :
    IsOpen {w : T.PhaseSpace | (w.position : ℂ) ∈ interior T.carrier ∧ w.inwardRep.2 ≠ v₀} := by
  rw [← PhaseSpace.isQuotientMap_mk.isOpen_preimage, mk_preimage_setOf_inwardRep_ne]
  exact (isOpen_interior.preimage (continuous_subtypeVal.comp continuous_fst)).inter
    (isOpen_compl_singleton.preimage continuous_snd)

/-- The measure `Leb_P ⊗ δ_{v₀}` on the phase space is the image of `Leb_P` under
`x ↦ (x, v₀)`. -/
private theorem map_mk_prod_dirac {T : PolygonalTable} (κ : Measure T.carrier) [SFinite κ]
    (v₀ : Circle) : (κ.prod (Measure.dirac v₀)).map PhaseSpace.mk =
      κ.map fun x => PhaseSpace.mk (x, v₀) := by
  rw [Measure.prod_dirac,
    Measure.map_map PhaseSpace.measurable_mk (measurable_id'.prodMk measurable_const)]
  rfl

/-- **The measure `Leb_P ⊗ δ_{v₀}` is not invariant under the billiard flow**, for any polygonal
table `P` and any direction `v₀`: reflections change the direction. -/
theorem not_vaddInvariantMeasure_prod_dirac (T : PolygonalTable) (v₀ : Circle) :
    ¬ VAddInvariantMeasure ℝ T.PhaseSpace
      (((volume.comap ((↑) : T.carrier → ℂ)).prod (Measure.dirac v₀)).map PhaseSpace.mk) := by
  intro hinv
  set κ : Measure T.carrier := volume.comap ((↑) : T.carrier → ℂ)
  have : SFinite κ := inferInstanceAs (SFinite (volume.comap ((↑) : T.carrier → ℂ)))
  have hf : Measurable fun x : T.carrier => PhaseSpace.mk (x, v₀) :=
    PhaseSpace.measurable_mk.comp (measurable_id.prodMk measurable_const)
  rw [map_mk_prod_dirac] at hinv
  have hsing : κ {x | PhaseSpace.mk (x, v₀) ∈ T.singularSet} = 0 :=
    T.volume_setOf_mk_mem_singularSet_eq_zero v₀
  obtain ⟨x₀, hx₀, hreg⟩ : ∃ x : T.carrier, (x : ℂ) ∈ interior T.carrier ∧
      PhaseSpace.mk (x, v₀) ∉ T.singularSet := by
    obtain ⟨x, hx⟩ := T.nonempty_interior
    obtain ⟨y, -, hy⟩ := T.exists_mk_notMem_singularSet v₀ isOpen_univ (mem_univ x)
      (interior_subset hx)
    exact ⟨y, hy⟩
  obtain ⟨t, ht₁, ht₂⟩ := exists_vadd_inwardRep_ne hx₀ hreg
  -- The open set of states in the interior with a direction other than `v₀`.
  set N : Set T.PhaseSpace :=
    {w | (w.position : ℂ) ∈ interior T.carrier ∧ w.inwardRep.2 ≠ v₀}
  have hNo : IsOpen N := isOpen_setOf_inwardRep_ne T v₀
  have hNm : MeasurableSet N :=
    PhaseSpace.measurableSet_iff.2 (hNo.preimage PhaseSpace.continuous_mk).measurableSet
  have hN0 : κ ((fun x => PhaseSpace.mk (x, v₀)) ⁻¹' ((fun z => t +ᵥ z) ⁻¹' N)) = 0 := by
    have h := hinv.measure_preimage_vadd t hNm
    rw [Measure.map_apply hf (measurable_const_vadd t hNm), Measure.map_apply hf hNm] at h
    rw [h]
    refine measure_mono_null (fun x hx => ?_) (measure_empty (μ := κ))
    have hx' : (x, v₀) ∈ PhaseSpace.mk ⁻¹' N := hx
    rw [mk_preimage_setOf_inwardRep_ne] at hx'
    exact hx'.2 rfl
  -- Near `x₀`, the flow carries the regular states with direction `v₀` into this set.
  obtain ⟨U, hU, hzU, hUN⟩ := mem_nhdsWithin.1
    ((continuousOn_const_vadd t _ hreg).preimage_mem_nhdsWithin
      (hNo.mem_nhds ⟨ht₁, ht₂⟩))
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 (hU.preimage
    (PhaseSpace.continuous_mk.comp (continuous_id.prodMk continuous_const) :
      Continuous fun x : T.carrier => PhaseSpace.mk (x, v₀)))
  have hx₀W : x₀ ∈ ((↑) : T.carrier → ℂ) ⁻¹' W := hWU ▸ hzU
  refine ((hW.preimage continuous_subtypeVal).measure_pos κ ⟨x₀, hx₀W⟩).ne'
    (measure_mono_null (fun x hx => ?_) (measure_union_null hN0 hsing))
  have hxU : PhaseSpace.mk (x, v₀) ∈ U := by
    rw [hWU] at hx
    exact hx
  by_cases hxS : PhaseSpace.mk (x, v₀) ∈ T.singularSet
  · exact Or.inr hxS
  · exact Or.inl (hUN ⟨hxU, hxS⟩)

end TauCeti.Examples
