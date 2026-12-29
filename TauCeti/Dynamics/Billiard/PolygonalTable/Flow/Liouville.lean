/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.Flow
public import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Dynamics.Billiard.PolygonalTable.Frontier
import TauCeti.Dynamics.Billiard.PolygonalTable.Measurable
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.PiecewiseImage

/-!
# The billiard flow preserves the Liouville measure

The Liouville probability measure `μ_P` of a polygonal table is invariant under the billiard flow
(`TauCeti.PolygonalTable.instVAddInvariantMeasureLiouville`).

For a time `t ≥ 0`, the trajectory of a forward regular state `(x, v)` is at the time `t` in the
state `(g (x + t v), g₀ v)`, for an element `g` of the unfolding group with linear part `g₀`
(`TauCeti.PolygonalTable.IsForwardRegular.exists_mem_unfoldingGroup_trajectory`). For a fixed `g`
this map is a motion along straight lines followed by an affine isometry in the position and an
isometry in the direction, so it preserves `Leb ⊗ dθ`
(`TauCeti.Billiard.measurePreserving_add_mul`). The unfolding group is countable, so the
forward regular states split into countably many measurable pieces on which the time-`t` map is one
of these maps. Hence the time-`t` map does not increase the measure of a set
(`TauCeti.PolygonalTable.volume_prod_image_trajectory_le`). Since `μ_P` is a probability measure and
the flow consists of bijections, applying this to a set and to its complement gives equality.

The time reversal `J` preserves `μ_P` as well (`TauCeti.PolygonalTable.measurePreserving_flip`), and
it reverses the flow (`TauCeti.PolygonalTable.PhaseSpace.flip_vadd`).

## References

* N. Chernov, R. Markarian, *Chaotic Billiards*, Mathematical Surveys and Monographs 127, AMS
  (2006), Chapter 2.
* C. Boldrighini, M. Keane, F. Marchetti, *Billiards in polygons*, Ann. Probab. 6 (1978),
  Section 2.
-/

public section

open MeasureTheory Set

namespace TauCeti

namespace Billiard

/-- **Unfolded motion preserves `Leb ⊗ dθ`.** Moving `(x, v)` for the time `t` along the straight
line in its direction, and then applying an affine isometry `g` to the position and a map `ψ`
preserving arclength to the direction, preserves the product of the area and arclength measures. For
`g = 1` and `ψ = id` this is the free motion `(x, v) ↦ (x + t v, v)`. -/
theorem measurePreserving_add_mul (t : ℝ) (g : ℂ ≃ᵃⁱ[ℝ] ℂ) {ψ : Circle → Circle}
    (hψ : MeasurePreserving ψ circleArcLength circleArcLength) :
    MeasurePreserving (fun q : ℂ × Circle => (g (q.1 + t * (q.2 : ℂ)), ψ q.2))
      (volume.prod circleArcLength) (volume.prod circleArcLength) := by
  have h : MeasurePreserving (fun p : Circle × ℂ => (ψ p.1, g (p.2 + t * (p.1 : ℂ))))
      (circleArcLength.prod volume) (circleArcLength.prod volume) := by
    refine hψ.skew_product (g := fun v x => g (x + t * (v : ℂ))) ?_
      (Filter.Eventually.of_forall fun v => ?_)
    · have hc : Continuous fun p : Circle × ℂ => g (p.2 + t * (p.1 : ℂ)) :=
        g.continuous.comp (by fun_prop)
      exact hc.measurable
    · exact (g.measurePreserving.comp
        (measurePreserving_add_right volume ((t : ℂ) * (v : ℂ)))).map_eq
  exact (Measure.measurePreserving_swap.comp h).comp Measure.measurePreserving_swap

end Billiard

namespace PolygonalTable

variable {T : PolygonalTable}

/-- `volume_prod_image_trajectory_le` for measurable sets. -/
private theorem volume_prod_image_trajectory_le_of_measurableSet {S : Set (ℂ × Circle)}
    (hS : MeasurableSet S) (hreg : ∀ q ∈ S, T.IsForwardRegular q) (t : ℝ) :
    (volume.prod circleArcLength) ((fun q => T.trajectory q t) '' S) ≤
      (volume.prod circleArcLength) S := by
  choose ψ hψ hψm using fun g : T.unfoldingGroup =>
    Billiard.exists_measurePreserving_circle (g : ℂ ≃ᵃⁱ[ℝ] ℂ).linearIsometryEquiv
  have hΦ (g : T.unfoldingGroup) := Billiard.measurePreserving_add_mul t (g : ℂ ≃ᵃⁱ[ℝ] ℂ) (hψm g)
  have hinj (g : T.unfoldingGroup) : Function.Injective fun q : ℂ × Circle =>
      ((g : ℂ ≃ᵃⁱ[ℝ] ℂ) (q.1 + t * (q.2 : ℂ)), ψ g q.2) := by
    intro p q h
    have h₂ : p.2 = q.2 := by
      have h' : (ψ g p.2 : ℂ) = ψ g q.2 := congrArg (fun z : ℂ × Circle => (z.2 : ℂ)) h
      rw [hψ, hψ] at h'
      exact Circle.ext ((g : ℂ ≃ᵃⁱ[ℝ] ℂ).linearIsometryEquiv.injective h')
    have h₁ : p.1 + t * (p.2 : ℂ) = q.1 + t * (q.2 : ℂ) :=
      (g : ℂ ≃ᵃⁱ[ℝ] ℂ).injective (congrArg Prod.fst h)
    rw [h₂] at h₁
    exact Prod.ext (add_right_cancel h₁) h₂
  have htr : Measurable fun q : ℂ × Circle => T.trajectory q t :=
    (measurable_trajectory (T := T)).comp (measurable_const.prodMk measurable_id)
  refine measure_image_le_of_forall_exists_eq (ι := T.unfoldingGroup)
    (Φ := fun g q => ((g : ℂ ≃ᵃⁱ[ℝ] ℂ) (q.1 + t * (q.2 : ℂ)), ψ g q.2))
    (fun g => hS.inter (measurableSet_eq_fun htr (hΦ g).measurable)) (fun q hq => ?_)
    fun g s _ => ?_
  · obtain ⟨g, hg, h₁, h₂⟩ : ∃ g ∈ T.unfoldingGroup,
        (T.trajectory q t).1 = g (q.1 + t * (q.2 : ℂ)) ∧
          ((T.trajectory q t).2 : ℂ) = g.linearIsometryEquiv q.2 := by
      rcases le_or_gt 0 t with ht | ht
      · exact (hreg q hq).exists_mem_unfoldingGroup_trajectory ht
      · rw [trajectory_of_neg q ht]
        exact ⟨1, one_mem _, rfl, rfl⟩
    exact ⟨⟨g, hg⟩, Prod.ext h₁ (Circle.ext (h₂.trans (hψ ⟨g, hg⟩ q.2).symm))⟩
  · have h := (hΦ g).measure_preimage_emb
      ((hΦ g).measurable.measurableEmbedding (hinj g))
      ((fun q : ℂ × Circle => ((g : ℂ ≃ᵃⁱ[ℝ] ℂ) (q.1 + t * (q.2 : ℂ)), ψ g q.2)) '' s)
    rw [preimage_image_eq _ (hinj g)] at h
    exact h.ge

/-- **Trajectories do not increase `Leb ⊗ dθ`.** For a set `S` of forward regular states, the set
of the states reached at the time `t` from `S` has at most the measure of `S`. -/
theorem volume_prod_image_trajectory_le {S : Set (ℂ × Circle)}
    (hreg : ∀ q ∈ S, T.IsForwardRegular q) (t : ℝ) :
    (volume.prod circleArcLength) ((fun q => T.trajectory q t) '' S) ≤
      (volume.prod circleArcLength) S := by
  -- Enlarge `S` to a measurable set of forward regular states with the same measure.
  have hS := (measurableSet_toMeasurable (volume.prod circleArcLength) S).inter
    (measurableSet_setOf_isForwardRegular (T := T))
  calc (volume.prod circleArcLength) ((fun q => T.trajectory q t) '' S)
      ≤ (volume.prod circleArcLength) ((fun q => T.trajectory q t) ''
          (toMeasurable (volume.prod circleArcLength) S ∩ {q | T.IsForwardRegular q})) :=
        measure_mono (image_mono fun q hq => ⟨subset_toMeasurable _ _ hq, hreg q hq⟩)
    _ ≤ (volume.prod circleArcLength)
          (toMeasurable (volume.prod circleArcLength) S ∩ {q | T.IsForwardRegular q}) :=
        volume_prod_image_trajectory_le_of_measurableSet hS (fun _ hq => hq.2) t
    _ ≤ (volume.prod circleArcLength) S :=
        (measure_mono inter_subset_left).trans (measure_toMeasurable S).le

/-- The measure `Leb_P ⊗ dθ` of a set of pairs `(x, v)` with `x` in the table is its measure as a
subset of `ℂ × Circle`. -/
private theorem comap_volume_prod_apply (B : Set (T.carrier × Circle)) :
    (volume.comap ((↑) : T.carrier → ℂ)).prod circleArcLength B =
      (volume.prod circleArcLength) (Prod.map ((↑) : T.carrier → ℂ) id '' B) := by
  have hm := T.isClosed_carrier.measurableSet
  have hι : MeasurePreserving (Prod.map ((↑) : T.carrier → ℂ) id)
      ((volume.comap ((↑) : T.carrier → ℂ)).prod circleArcLength)
      ((volume.restrict T.carrier).prod circleArcLength) :=
    (measurePreserving_subtypeVal hm).prod (MeasurePreserving.id _)
  have hιe : MeasurableEmbedding (Prod.map ((↑) : T.carrier → ℂ) (id : Circle → Circle)) :=
    (MeasurableEmbedding.subtypeVal hm).prodMap .id
  have hres : (volume.restrict T.carrier).prod circleArcLength =
      (volume.prod circleArcLength).restrict (T.carrier ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hsub : Prod.map ((↑) : T.carrier → ℂ) id '' B ⊆ T.carrier ×ˢ univ := by
    rintro _ ⟨p, -, rfl⟩
    exact ⟨p.1.property, mem_univ _⟩
  have h := hι.measure_preimage_emb hιe (Prod.map ((↑) : T.carrier → ℂ) id '' B)
  rwa [preimage_image_eq _ hιe.injective, hres, Measure.restrict_eq_self _ hsub] at h

/-- A regular state with interior position that is in the set `A` at the time `-t`, for `t ≥ 0`, is
reached at the time `t` along the trajectory of a forward regular state representing a state of
`A`. -/
private theorem mem_image_trajectory_of_neg_vadd_mem {t : ℝ} (ht : 0 ≤ t) {A : Set T.PhaseSpace}
    {p : T.carrier × Circle} (hp : PhaseSpace.mk p ∉ T.singularSet)
    (hpi : (p.1 : ℂ) ∈ interior T.carrier) (hpA : -t +ᵥ PhaseSpace.mk p ∈ A) :
    Prod.map ((↑) : T.carrier → ℂ) id p ∈ (fun q => T.trajectory q t) ''
      (Prod.map ((↑) : T.carrier → ℂ) id '' (PhaseSpace.mk ⁻¹' A) ∩
        {q | T.IsForwardRegular q}) := by
  obtain ⟨z, hz⟩ : ∃ z, z = -t +ᵥ PhaseSpace.mk p := ⟨_, rfl⟩
  rw [← hz] at hpA
  have hzS : z ∉ T.singularSet := by rwa [hz, vadd_mem_singularSet_iff]
  have hzp : t +ᵥ z = PhaseSpace.mk p := by rw [hz, vadd_neg_vadd]
  refine ⟨z.inwardRep, ⟨⟨(z.position, z.inwardRep.2), ?_, ?_⟩,
    (notMem_singularSet_iff.1 hzS).1⟩, ?_⟩
  · rwa [mem_preimage, PhaseSpace.mk_position_inwardRep]
  · exact Prod.ext (PhaseSpace.inwardRep_fst z).symm rfl
  · change T.trajectory z.inwardRep t = _
    rw [← PhaseSpace.inwardRep_vadd hzS ht, hzp,
      PhaseSpace.inwardRep_mk_of_pointsInward (p := p) (pointsInward_of_mem_interior hpi p.2)]
    rfl

/-- Moving a measurable set of states forward for the time `t ≥ 0` does not increase its Liouville
measure. -/
private theorem liouville_preimage_neg_vadd_le {t : ℝ} (ht : 0 ≤ t) {A : Set T.PhaseSpace}
    (hA : MeasurableSet A) :
    T.liouville ((fun z => -t +ᵥ z) ⁻¹' A) ≤ T.liouville A := by
  set D : Set T.PhaseSpace := (fun z => -t +ᵥ z) ⁻¹' A
  have hD : MeasurableSet D := measurable_const_vadd (-t) hA
  -- Leave out the singular states and the states on the frontier.
  set N : Set T.PhaseSpace :=
    T.singularSet ∪ {z | (PhaseSpace.position z : ℂ) ∈ frontier T.carrier}
  have hN : MeasurableSet N := T.measurableSet_singularSet.union
    ((measurable_subtypeVal.comp PhaseSpace.measurable_position)
      isClosed_frontier.measurableSet)
  have hN0 : T.liouville N = 0 := measure_union_null T.liouville_singularSet_eq_zero
    T.liouville_setOf_position_mem_frontier_eq_zero
  set S : Set (ℂ × Circle) :=
    Prod.map ((↑) : T.carrier → ℂ) id '' (PhaseSpace.mk ⁻¹' A) ∩ {q | T.IsForwardRegular q}
  have hsub : Prod.map ((↑) : T.carrier → ℂ) id '' (PhaseSpace.mk ⁻¹' (D \ N)) ⊆
      (fun q => T.trajectory q t) '' S := by
    rintro _ ⟨p, ⟨hpD, hpN⟩, rfl⟩
    refine mem_image_trajectory_of_neg_vadd_mem ht (fun h => hpN (Or.inl h)) ?_ hpD
    by_contra hi
    refine hpN (Or.inr ?_)
    rw [mem_ofPred_eq, PhaseSpace.position_mk]
    exact ⟨subset_closure p.1.property, hi⟩
  rw [← measure_sdiff_null (s := D) hN0, liouville_apply T (hD.diff hN), liouville_apply T hA,
    comap_volume_prod_apply, comap_volume_prod_apply]
  refine mul_le_mul' le_rfl ?_
  calc (volume.prod circleArcLength)
        (Prod.map ((↑) : T.carrier → ℂ) id '' (PhaseSpace.mk ⁻¹' (D \ N)))
      ≤ (volume.prod circleArcLength) ((fun q => T.trajectory q t) '' S) := measure_mono hsub
    _ ≤ (volume.prod circleArcLength) S :=
        volume_prod_image_trajectory_le (S := S) (fun _ hq => hq.2) t
    _ ≤ _ := measure_mono inter_subset_left

/-- The Liouville measure is invariant under the flow at the time `-t`, for `t ≥ 0`. -/
private theorem liouville_preimage_neg_vadd {t : ℝ} (ht : 0 ≤ t) {A : Set T.PhaseSpace}
    (hA : MeasurableSet A) : T.liouville ((fun z => -t +ᵥ z) ⁻¹' A) = T.liouville A := by
  have hm : Measurable fun z : T.PhaseSpace => -t +ᵥ z := measurable_const_vadd (-t)
  have : IsProbabilityMeasure (T.liouville.map fun z => -t +ᵥ z) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hle : (T.liouville.map fun z => -t +ᵥ z) ≤ T.liouville :=
    Measure.le_iff.2 fun s hs => by
      rw [Measure.map_apply hm hs]
      exact liouville_preimage_neg_vadd_le ht hs
  rw [← Measure.map_apply hm hA, Measure.eq_of_le_of_isProbabilityMeasure hle]

/-- **The billiard flow preserves the Liouville measure** `μ_P` of a polygonal table. -/
instance instVAddInvariantMeasureLiouville :
    VAddInvariantMeasure ℝ T.PhaseSpace T.liouville where
  measure_preimage_vadd t A hA := by
    rcases le_total t 0 with ht | ht
    · simpa only [neg_neg] using liouville_preimage_neg_vadd (neg_nonneg.2 ht) hA
    · -- The flow at the time `t` is the inverse of the flow at the time `-t`.
      have hpre : (fun z : T.PhaseSpace => -t +ᵥ z) ⁻¹' ((fun z => t +ᵥ z) ⁻¹' A) = A := by
        ext z
        simp only [mem_preimage, vadd_neg_vadd]
      rw [← liouville_preimage_neg_vadd ht (measurable_const_vadd t hA), hpre]

end PolygonalTable

end TauCeti
