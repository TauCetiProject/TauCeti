/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.Cluster
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Topology.ConnectedComponents

/-!
# The renormalisation event of a union of balls

Let `μ` be a configuration on `E × ℝ`, read as a family of open balls. The *renormalisation event*
`μ.RenormEvent x α` at the point `x` and the scale `α` says that the connected component of `x` in
the union of `ball x α` with the balls centred in `ball x (10 * α)` is not contained in
`ball x (8 * α)`. It depends only on the balls centred in `ball x (10 * α)`, so for a Poisson
configuration the events at two points at distance at least `20 * α` are independent.

This file proves the two inclusions between events from which Gouéré's renormalisation inequality
follows by taking probabilities. Both hold for every configuration and every `α > 0`.

* If the cluster of the origin has diameter at least `18 * α`, then either `μ.RenormEvent 0 α`
  holds, or some ball centred outside `ball 0 (10 * α)` meets `ball 0 (9 * α)`.
* If `μ.RenormEvent x (10 * α)` holds, then either some ball centred in `ball x (100 * α)` has
  radius at least `α`, or, for each of the two spheres around `x` of radii `10 * α` and `80 * α`
  and each set of points whose closed `α`-neighbourhood contains it, the event `μ.RenormEvent k α`
  holds at some point `k` of the set.

It also compares the event with annulus crossings, which is how the renormalisation probability
controls the probability that a component of the ball union crosses a large annulus.

* If `μ.RenormEvent 0 α` holds, then a point of norm `α` and a point of norm `2 * α` lie in one
  component of the ball union.
* If a point of norm `10 * α` and a point of norm `20 * α` lie in one component of the ball union,
  then for each set of points whose closed `α`-neighbourhood contains the sphere of radius
  `10 * α`, either `μ.RenormEvent k α` holds at some point `k` of the set, or some ball centred
  outside `ball k (10 * α)` meets `ball k (9 * α)`.

The inclusions whose conclusion is a renormalisation event rest on a criterion for the event
(`MeasureTheory.Measure.renormEvent_of_isPreconnected`): it holds as soon as some preconnected set
starts within distance `α` of `x`, leaves `ball x (8 * α)`, and is covered, as long as it stays in
`closedBall x (8 * α)`, by the balls centred in `ball x (10 * α)`. Its converse
(`MeasureTheory.Measure.RenormEvent.exists_isPreconnected`) gives the annulus crossing from
`μ.RenormEvent 0 α`, and is also used for the second inclusion on the sphere of radius `10 * α`.

## Main definitions

* `MeasureTheory.Measure.RenormEvent`: the renormalisation event.

## Main results

* `MeasureTheory.Measure.renormEvent_restrict_iff`: the event depends only on the balls centred in
  `ball x (10 * α)`.
* `MeasureTheory.Measure.renormEvent_map_prodMap_isometryEquiv_iff`: the event is transported by
  the isometries of the space, in particular by translations.
* `MeasureTheory.Measure.measurableSet_setOf_renormEvent`: the event is measurable.
* `MeasureTheory.Measure.renormEvent_zero_of_le_clusterDiam`: the first inclusion.
* `MeasureTheory.Measure.RenormEvent.exists_mem_of_sphere_ten`,
  `MeasureTheory.Measure.RenormEvent.exists_mem_of_sphere_eighty`: the second inclusion, on the
  sphere of radius `10 * α` and on that of radius `80 * α`.
* `MeasureTheory.Measure.RenormEvent.crossesAnnulus`,
  `MeasureTheory.Measure.CrossesAnnulus.exists_renormEvent_or_measure_ne_zero`: the comparison
  with annulus crossings.

## References

* J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36 (2008), 1209–1220: the event `G(x, α)` of Section 3, and Lemmas 3.2 and 3.3 for
  the two inclusions. The proofs there follow chains of balls; here they compare connected sets.
* J.-B. Gouéré and M. Théret, *Positivity of the time constant in a continuous model of first
  passage percolation*, Electron. J. Probab. 22 (2017): Proposition 12, for the comparison with
  annulus crossings.
-/

public section

open Set Metric

open scoped ENNReal

namespace MeasureTheory.Measure

variable {E : Type*} [MeasurableSpace E]

/-- The restriction of `μ` to the balls centred in `s` gives the balls with radius in `t` the mass
`μ (s ×ˢ t)`. -/
private theorem restrict_prod_univ_apply_univ_prod (μ : Measure (E × ℝ)) (s : Set E) {t : Set ℝ}
    (ht : MeasurableSet t) : μ.restrict (s ×ˢ univ) (univ ×ˢ t) = μ (s ×ˢ t) := by
  rw [restrict_apply (.prod .univ ht), prod_inter_prod, univ_inter, inter_univ]

section PseudoMetric

variable [PseudoMetricSpace E] {μ ν : Measure (E × ℝ)} {x : E} {α : ℝ}

/-- The **renormalisation event** at the point `x` and the scale `α`: the connected component of
`x` in the union of `ball x α` with the balls centred in `ball x (10 * α)` is not contained in
`ball x (8 * α)`. -/
def RenormEvent (μ : Measure (E × ℝ)) (x : E) (α : ℝ) : Prop :=
  ¬ connectedComponentIn ((μ.restrict (ball x (10 * α) ×ˢ univ)).ballUnion ∪ ball x α) x ⊆
    ball x (8 * α)

theorem renormEvent_iff : μ.RenormEvent x α ↔
    ¬ connectedComponentIn ((μ.restrict (ball x (10 * α) ×ˢ univ)).ballUnion ∪ ball x α) x ⊆
      ball x (8 * α) := .rfl

/-- The renormalisation event is preserved when the configuration grows. -/
theorem RenormEvent.mono (h : μ.RenormEvent x α) (hμν : μ ≤ ν) : ν.RenormEvent x α := by
  rw [renormEvent_iff] at h ⊢
  refine fun hν ↦ h ((connectedComponentIn_mono x ?_).trans hν)
  gcongr

/-- Balls of positive radius centred in `ball x (10 * α)` that have mass `0` contribute nothing to
the ball union in the renormalisation event. -/
private theorem ballUnion_restrict_eq_empty (h : μ (ball x (10 * α) ×ˢ Ioi 0) = 0) :
    (μ.restrict (ball x (10 * α) ×ˢ univ)).ballUnion = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy ↦ mem_ballUnion_iff.1 hy ?_
  refine measure_mono_null (t := univ ×ˢ Ioi 0)
    (fun p hp ↦ ⟨mem_univ _, dist_nonneg.trans_lt hp⟩) ?_
  rwa [restrict_prod_univ_apply_univ_prod μ _ measurableSet_Ioi]

/-- Adding balls does not change the renormalisation event when none of the new balls of positive
radius has its centre in `ball x (10 * α)`. -/
theorem renormEvent_add_iff_of_measure_eq_zero (h : ν (ball x (10 * α) ×ˢ Ioi 0) = 0) :
    (μ + ν).RenormEvent x α ↔ μ.RenormEvent x α := by
  rw [renormEvent_iff, renormEvent_iff, restrict_add, ballUnion_add,
    ballUnion_restrict_eq_empty h, union_empty]

/-- The renormalisation event fails when no ball of positive radius has its centre in
`ball x (10 * α)`. -/
theorem not_renormEvent_of_measure_eq_zero (h : μ (ball x (10 * α) ×ˢ Ioi 0) = 0) :
    ¬ μ.RenormEvent x α := by
  rw [renormEvent_iff, not_not, ballUnion_restrict_eq_empty h, empty_union]
  refine (connectedComponentIn_subset _ _).trans fun y hy ↦ ?_
  have := pos_of_mem_ball hy
  exact ball_subset_ball (by linarith) hy

/-- The renormalisation event fails for the configuration without balls. -/
@[simp]
theorem not_renormEvent_zero : ¬ (0 : Measure (E × ℝ)).RenormEvent x α :=
  not_renormEvent_of_measure_eq_zero rfl

/-- The renormalisation event fails at a scale `α ≤ 0`. -/
theorem RenormEvent.pos (h : μ.RenormEvent x α) : 0 < α := by
  by_contra! hα
  refine not_renormEvent_of_measure_eq_zero ?_ h
  rw [ball_eq_empty.2 (by linarith), empty_prod, measure_empty]

/-- The renormalisation event at `x` and `α` depends only on the balls centred in
`ball x (10 * α)`. -/
theorem renormEvent_restrict_iff {s : Set (E × ℝ)} (hs : ball x (10 * α) ×ˢ univ ⊆ s) :
    (μ.restrict s).RenormEvent x α ↔ μ.RenormEvent x α := by
  rw [renormEvent_iff, renormEvent_iff, restrict_restrict_of_subset hs]

/-- Moving the centres of the balls by an isometry moves the renormalisation event. -/
@[simp]
theorem renormEvent_map_prodMap_isometryEquiv_iff {F : Type*} [PseudoMetricSpace F]
    [MeasurableSpace F] [BorelSpace E] [BorelSpace F] (e : E ≃ᵢ F) :
    (μ.map (Prod.map e id)).RenormEvent (e x) α ↔ μ.RenormEvent x α := by
  rcases le_or_gt α 0 with hα | hα
  · exact iff_of_false (fun h ↦ hα.not_gt h.pos) fun h ↦ hα.not_gt h.pos
  have hm : Measurable (Prod.map e id : E × ℝ → F × ℝ) := e.continuous.measurable.prodMap
    measurable_id
  have hpre : (Prod.map e id : E × ℝ → F × ℝ) ⁻¹' (ball (e x) (10 * α) ×ˢ univ) =
      ball x (10 * α) ×ˢ univ := by
    rw [← e.isometry.preimage_ball x (10 * α)]
    exact prod_preimage_left.symm
  set V := (μ.restrict (ball x (10 * α) ×ˢ univ)).ballUnion ∪ ball x α with hV
  -- The set whose component is taken moves with `e`, and so does the component.
  have hVe : ((μ.map (Prod.map e id)).restrict (ball (e x) (10 * α) ×ˢ univ)).ballUnion ∪
      ball (e x) α = e '' V := by
    rw [restrict_map hm (isOpen_ball.measurableSet.prod .univ), hpre,
      ballUnion_map_prodMap_isometryEquiv, hV, image_union, e.image_ball]
  have hx : x ∈ V := .inr (mem_ball_self hα)
  have hC : connectedComponentIn (e '' V) (e x) = e '' connectedComponentIn V x :=
    (e.toHomeomorph.image_connectedComponentIn hx).symm
  rw [renormEvent_iff, renormEvent_iff, hVe, hC, ← e.image_ball,
    image_subset_image_iff e.injective]

/-- **The renormalisation event is measurable.** -/
theorem measurableSet_setOf_renormEvent [LocallyConnectedSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E] (x : E) (α : ℝ) :
    MeasurableSet {μ : Measure (E × ℝ) | μ.RenormEvent x α} := by
  have hm : Measurable fun μ : Measure (E × ℝ) ↦
      μ.restrict (ball x (10 * α) ×ˢ univ) + dirac (x, α) :=
    (measurable_restrict (isOpen_ball.measurableSet.prod .univ)).add_const _
  -- The set whose component is taken is the ball union of that configuration.
  have hU (μ : Measure (E × ℝ)) :
      (μ.restrict (ball x (10 * α) ×ˢ univ) + dirac (x, α)).ballUnion =
        (μ.restrict (ball x (10 * α) ×ˢ univ)).ballUnion ∪ ball x α := by
    rw [ballUnion_add, ballUnion_dirac]
  have hevent : {μ : Measure (E × ℝ) | μ.RenormEvent x α} =
      (fun μ : Measure (E × ℝ) ↦ μ.restrict (ball x (10 * α) ×ˢ univ) + dirac (x, α)) ⁻¹'
        {μ : Measure (E × ℝ) | ∃ z ∈ ({x} : Set E), ∃ y ∈ (ball x (8 * α))ᶜ,
          y ∈ connectedComponentIn μ.ballUnion z} := by
    ext μ
    simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff, exists_eq_left, mem_compl_iff, hU,
      renormEvent_iff, not_subset]
    exact exists_congr fun y ↦ and_comm
  rw [hevent]
  exact hm (measurableSet_setOf_exists_mem_connectedComponentIn_ballUnion {x} (ball x (8 * α))ᶜ)

/-- **A witness for the renormalisation event.** If `μ.RenormEvent x α` holds, then some
preconnected set covered by the balls centred in `ball x (10 * α)` meets the sphere of radius `α`
around `x` and is not contained in `ball x (8 * α)`. Conversely, in a real seminormed space such a
set gives the event, by `MeasureTheory.Measure.renormEvent_of_isPreconnected`. -/
theorem RenormEvent.exists_isPreconnected [LocallyConnectedSpace E] (h : μ.RenormEvent x α) :
    ∃ P : Set E, IsPreconnected P ∧ (P ∩ sphere x α).Nonempty ∧ ¬ P ⊆ ball x (8 * α) ∧
      P ⊆ (μ.restrict (ball x (10 * α) ×ˢ univ)).ballUnion := by
  have hα := h.pos
  rw [renormEvent_iff, not_subset] at h
  obtain ⟨y, hyC, hy⟩ := h
  set V := (μ.restrict (ball x (10 * α) ×ˢ univ)).ballUnion ∪ ball x α
  have hVo : IsOpen V := (isOpen_ballUnion _).union isOpen_ball
  set C := connectedComponentIn V x
  rw [mem_ball, not_lt] at hy
  have hxC : x ∈ C := mem_connectedComponentIn (.inr (mem_ball_self hα))
  have hyS : y ∉ closedBall x α := fun h ↦ by rw [mem_closedBall] at h; linarith
  -- Follow the component `U` of `y` in `C` outside the closed ball of radius `α`: it reaches the
  -- sphere at a point `p`, and `insert p U` is the witness.
  obtain ⟨p, ⟨hpx, hpC⟩, hp⟩ :=
    (isPreconnected_connectedComponentIn : IsPreconnected C)
      |>.exists_mem_inter_closure_connectedComponentIn_sdiff (S := closedBall x α)
        (hVo.connectedComponentIn.sdiff isClosed_closedBall) (z := y) (u := x)
        ⟨hyC, hyS⟩ hxC fun h ↦ (connectedComponentIn_subset _ _ h).2 (mem_closedBall_self hα.le)
  set U := connectedComponentIn (C \ closedBall x α) y
  have hUsub : U ⊆ C \ closedBall x α := connectedComponentIn_subset _ _
  have hyU : y ∈ U := mem_connectedComponentIn ⟨hyC, hyS⟩
  have hpge : α ≤ dist p x := by
    refine closure_minimal (t := {q | α ≤ dist q x}) (fun q hq ↦ ?_)
      (isClosed_le continuous_const (continuous_id.dist continuous_const)) hp
    have := (hUsub hq).2
    rw [mem_closedBall, not_le] at this
    exact this.le
  refine ⟨insert p U, isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
    (insert_subset hp subset_closure), ⟨p, mem_insert _ _, le_antisymm hpx hpge⟩,
    fun hsub ↦ ?_, ?_⟩
  · have := mem_ball.1 (hsub (mem_insert_of_mem _ hyU))
    linarith
  · rintro q (rfl | hq)
    · exact (connectedComponentIn_subset _ _ hpC).resolve_right fun h ↦ hpge.not_gt h
    · exact (connectedComponentIn_subset _ _ (hUsub hq).1).resolve_right fun h ↦
        (hUsub hq).2 (ball_subset_closedBall h)

end PseudoMetric

section Normed

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure (E × ℝ)} {x : E} {α : ℝ}

/-- **A criterion for the renormalisation event.** Let `P` be a preconnected set which contains a
point at distance at most `α` from `x` and is not contained in `ball x (8 * α)`. If the points of
`P` in `closedBall x (8 * α)` are covered by the balls centred in `ball x (10 * α)`, then
`μ.RenormEvent x α` holds. These hypotheses force `α > 0`. -/
theorem renormEvent_of_isPreconnected {P : Set E} (hP : IsPreconnected P)
    (hPx : (P ∩ closedBall x α).Nonempty) (hP8 : ¬ P ⊆ ball x (8 * α))
    (hcover : P ∩ closedBall x (8 * α) ⊆ (μ.restrict (ball x (10 * α) ×ˢ univ)).ballUnion) :
    μ.RenormEvent x α := by
  obtain ⟨z, hzP, hzx⟩ := hPx
  have hzU := hcover ⟨hzP, closedBall_subset_closedBall
    (by linarith [dist_nonneg.trans (mem_closedBall.1 hzx)]) hzx⟩
  -- Some ball centred in `ball x (10 * α)` contains `z`, so `α` is positive.
  have hα : 0 < α := by
    by_contra! hα
    rw [ball_eq_empty.2 (by linarith), empty_prod, restrict_empty, ballUnion_zero] at hzU
    exact notMem_empty z hzU
  rw [renormEvent_iff]
  set V := (μ.restrict (ball x (10 * α) ×ˢ univ)).ballUnion ∪ ball x α
  intro hC
  have hzV : z ∈ V := .inl hzU
  -- `z` lies in the closure of `ball x α`, hence in the component of `x`.
  have hz : z ∈ connectedComponentIn V x := by
    rw [← closure_connectedComponentIn_inter_self]
    refine ⟨closure_mono ?_ ((closure_ball x hα.ne').ge hzx), hzV⟩
    exact (convex_ball x α).isPreconnected.subset_connectedComponentIn (mem_ball_self hα)
      subset_union_right
  -- So `P` stays in that component, which it can leave only outside `V`.
  refine hP8 (Subset.trans ?_ hC)
  rw [connectedComponentIn_eq hz] at hC ⊢
  refine hP.subset_connectedComponentIn_of_inter_closure_subset
    ((isOpen_ballUnion _).union isOpen_ball) hzP hzV fun p hp ↦ .inl (hcover ⟨hp.1, ?_⟩)
  exact closure_ball_subset_closedBall (closure_mono hC hp.2)

/-- The covering step common to the first inclusion and to annulus crossings: when no ball centred
outside `ball k (10 * α)` meets `ball k (9 * α)`, the criterion for `μ.RenormEvent k α` needs only a
cover by the whole ball union, because the balls which reach `closedBall k (8 * α)` have their
centre in `ball k (10 * α)`. -/
private theorem renormEvent_of_isPreconnected_of_far {k : E}
    (hfar : μ {p | 10 * α ≤ dist p.1 k ∧ dist p.1 k < 9 * α + p.2} = 0) {P : Set E}
    (hP : IsPreconnected P) (hPk : (P ∩ closedBall k α).Nonempty) (hP8 : ¬ P ⊆ ball k (8 * α))
    (hPU : P ⊆ μ.ballUnion) : μ.RenormEvent k α := by
  refine renormEvent_of_isPreconnected hP hPk hP8 fun q hq ↦
    mem_ballUnion_restrict_of_measure_sdiff_eq_zero (hPU hq.1) (measure_mono_null ?_ hfar)
  rintro ⟨c, r⟩ ⟨hc, hcs⟩
  have hqk := mem_closedBall.1 hq.2
  simp only [mem_prod, mem_ball, mem_univ, and_true, not_lt] at hcs
  simp only [mem_ofPred_eq] at hc ⊢
  exact ⟨hcs, by linarith [dist_triangle c q k, dist_comm q c, dist_nonneg (x := q) (y := k)]⟩

/-- **A large cluster forces a renormalisation event.** Let `α > 0`. If the cluster of the
origin has diameter at least `18 * α`, and no ball centred outside `ball 0 (10 * α)` meets
`ball 0 (9 * α)`, then `μ.RenormEvent 0 α` holds. -/
theorem renormEvent_zero_of_le_clusterDiam (hα : 0 < α)
    (hD : ENNReal.ofReal (18 * α) ≤ μ.clusterDiam)
    (hfar : μ {p | 10 * α ≤ ‖p.1‖ ∧ ‖p.1‖ < 9 * α + p.2} = 0) : μ.RenormEvent 0 α := by
  rw [clusterDiam_def, originCluster_def] at hD
  have h0 : (0 : E) ∈ μ.ballUnion := by
    by_contra h0
    rw [connectedComponentIn_eq_empty h0, ediam_empty, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at hD
    linarith
  refine renormEvent_of_isPreconnected_of_far (by simpa only [dist_zero_right] using hfar)
    isPreconnected_connectedComponentIn
    ⟨0, mem_connectedComponentIn h0, mem_closedBall_self hα.le⟩ (fun hS ↦ ?_)
    (connectedComponentIn_subset _ _)
  have := hD.trans ((ediam_mono hS).trans ediam_ball_le)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  linarith

/-- The step common to the two spheres in the second inclusion: when no ball centred in
`ball x (100 * α)` has radius at least `α`, the criterion for `μ.RenormEvent k α` needs only a cover
by the balls centred in `ball x (100 * α)`, because those which reach `closedBall k (8 * α)` have
their centre in `ball k (10 * α)`. -/
private theorem renormEvent_of_isPreconnected_of_small {k : E}
    (hsmall : μ (ball x (100 * α) ×ˢ Ici α) = 0) {P : Set E} (hP : IsPreconnected P)
    (hPk : (P ∩ closedBall k α).Nonempty) (hP8 : ¬ P ⊆ ball k (8 * α))
    (hcover : P ∩ closedBall k (8 * α) ⊆
      (μ.restrict (ball x (10 * (10 * α)) ×ˢ univ)).ballUnion) : μ.RenormEvent k α := by
  have h100 : ball x (10 * (10 * α)) = ball x (100 * α) := by ring_nf
  rw [h100] at hcover
  suffices h : (μ.restrict (ball x (100 * α) ×ˢ univ)).RenormEvent k α from
    h.mono restrict_le_self
  refine renormEvent_of_isPreconnected hP hPk hP8 fun p hp ↦
    mem_ballUnion_restrict_of_measure_sdiff_eq_zero (hcover hp) ?_
  refine measure_mono_null (t := univ ×ˢ Ici α) ?_ ?_
  · rintro ⟨c, r⟩ ⟨hc, hcs⟩
    have hpk := mem_closedBall.1 hp.2
    simp only [mem_prod, mem_ball, mem_univ, and_true, not_lt] at hcs
    simp only [mem_ofPred_eq] at hc
    refine ⟨mem_univ _, mem_Ici.2 ?_⟩
    linarith [dist_triangle_left c k p, dist_nonneg (x := p) (y := k)]
  · rwa [restrict_prod_univ_apply_univ_prod μ _ measurableSet_Ici]

/-- **The second inclusion, on the inner sphere.** Suppose that `μ.RenormEvent x (10 * α)` holds
and that no ball centred in `ball x (100 * α)` has radius at least `α`. If every point of the
sphere of radius `10 * α` around `x` is within distance `α` of a point of `N`, then
`μ.RenormEvent k α` holds for some `k ∈ N`. The points of `N` need not lie on the sphere. -/
theorem RenormEvent.exists_mem_of_sphere_ten (h : μ.RenormEvent x (10 * α))
    (hsmall : μ (ball x (100 * α) ×ˢ Ici α) = 0) {N : Set E}
    (hN : ∀ z ∈ sphere x (10 * α), ∃ k ∈ N, dist z k ≤ α) : ∃ k ∈ N, μ.RenormEvent k α := by
  obtain ⟨P, hP, ⟨p, hpP, hpx⟩, hP80, hPW⟩ := h.exists_isPreconnected
  obtain ⟨k, hkN, hpk⟩ := hN p hpx
  refine ⟨k, hkN, renormEvent_of_isPreconnected_of_small hsmall hP ⟨p, hpP, hpk⟩ (fun hsub ↦ ?_)
    fun q hq ↦ hPW hq.1⟩
  -- `P` reaches distance `80 * α` from `x`, while `k` is within `11 * α` of `x`.
  obtain ⟨q, hqP, hq⟩ := not_subset.1 hP80
  rw [mem_ball, not_lt] at hq
  have := mem_ball.1 (hsub hqP)
  have := h.pos
  linarith [dist_triangle q k x, dist_triangle_left k x p, mem_sphere.1 hpx]

/-- **The second inclusion, on the outer sphere.** Suppose that `μ.RenormEvent x (10 * α)` holds
and that no ball centred in `ball x (100 * α)` has radius at least `α`. If every point of the
sphere of radius `80 * α` around `x` is within distance `α` of a point of `N`, then
`μ.RenormEvent k α` holds for some `k ∈ N`. The points of `N` need not lie on the sphere. -/
theorem RenormEvent.exists_mem_of_sphere_eighty (h : μ.RenormEvent x (10 * α))
    (hsmall : μ (ball x (100 * α) ×ˢ Ici α) = 0) {N : Set E}
    (hN : ∀ z ∈ sphere x (80 * α), ∃ k ∈ N, dist z k ≤ α) : ∃ k ∈ N, μ.RenormEvent k α := by
  have hα : 0 < α := by linarith [h.pos]
  rw [renormEvent_iff, not_subset] at h
  obtain ⟨y, hyC, hy⟩ := h
  rw [mem_ball, not_lt] at hy
  have hxC := mem_connectedComponentIn (F := (μ.restrict (ball x (10 * (10 * α)) ×ˢ univ)).ballUnion
    ∪ ball x (10 * α)) (.inr (mem_ball_self (by linarith)))
  -- The component of `x` is connected, so it crosses the sphere of radius `80 * α`.
  obtain ⟨z, hzC, hz⟩ := isPreconnected_connectedComponentIn.intermediate_value hxC hyC
    (continuous_id.dist continuous_const).continuousOn (f := fun q ↦ dist q x)
    ⟨by simp only [dist_self]; linarith, (by linarith : 80 * α ≤ dist y x)⟩
  obtain ⟨k, hkN, hzk⟩ := hN z hz
  have hkx : 79 * α ≤ dist k x := by linarith [dist_triangle z k x, mem_sphere.1 hz]
  refine ⟨k, hkN, renormEvent_of_isPreconnected_of_small hsmall
    isPreconnected_connectedComponentIn ⟨z, hzC, hzk⟩ (fun hsub ↦ ?_) fun q hq ↦ ?_⟩
  · have := mem_ball'.1 (hsub hxC)
    linarith
  · refine (connectedComponentIn_subset _ _ hq.1).resolve_right fun hqx ↦ ?_
    have hqk := mem_closedBall'.1 hq.2
    rw [mem_ball] at hqx
    linarith [dist_triangle k q x]

end Normed

/-! ### Annulus crossings -/

section Seminormed

variable [SeminormedAddCommGroup E] {μ : Measure (E × ℝ)} {α : ℝ}

/-- **A renormalisation event at the origin crosses an annulus.** If `μ.RenormEvent 0 α` holds,
then a point of norm `α` and a point of norm `2 * α` lie in one connected component of the ball
union of `μ`. -/
theorem RenormEvent.crossesAnnulus [LocallyConnectedSpace E] (h : μ.RenormEvent 0 α) :
    μ.CrossesAnnulus α := by
  have hα := h.pos
  obtain ⟨P, hP, ⟨p, hpP, hp⟩, hP8, hPW⟩ := h.exists_isPreconnected
  obtain ⟨q, hqP, hq⟩ := not_subset.1 hP8
  rw [mem_ball_zero_iff, not_lt] at hq
  rw [mem_sphere_zero_iff_norm] at hp
  -- The norm is continuous on the preconnected set `P`, so it takes the value `2 * α` there.
  obtain ⟨z, hzP, hz⟩ := hP.intermediate_value hpP hqP continuous_norm.continuousOn
    (show 2 * α ∈ Icc ‖p‖ ‖q‖ from ⟨by linarith, by linarith⟩)
  exact crossesAnnulus_iff.2 ⟨p, z, hp, hz, hP.subset_connectedComponentIn hpP
    (hPW.trans (ballUnion_mono restrict_le_self)) hzP⟩

/-- **An annulus crossing forces a renormalisation event or a far ball.** Suppose that a point of
norm `10 * α` and a point of norm `20 * α` lie in one connected component of the ball union of `μ`,
and that every point of the sphere of radius `10 * α` around the origin is within distance `α` of a
point of `N`. Then, for some `k ∈ N`, either `μ.RenormEvent k α` holds or some ball centred at
distance at least `10 * α` from `k` meets `ball k (9 * α)`. The points of `N` need not lie on the
sphere. -/
theorem CrossesAnnulus.exists_renormEvent_or_measure_ne_zero [NormedSpace ℝ E]
    (h : μ.CrossesAnnulus (10 * α))
    {N : Set E} (hN : ∀ z ∈ sphere 0 (10 * α), ∃ k ∈ N, dist z k ≤ α) :
    ∃ k ∈ N, μ.RenormEvent k α ∨
      μ {p | 10 * α ≤ dist p.1 k ∧ dist p.1 k < 9 * α + p.2} ≠ 0 := by
  obtain ⟨x, y, hx, hy, hyC⟩ := crossesAnnulus_iff.1 h
  obtain ⟨k, hkN, hxk⟩ := hN x (mem_sphere_zero_iff_norm.2 hx)
  refine ⟨k, hkN, or_iff_not_imp_right.2 fun hfar ↦ ?_⟩
  have hα : 0 ≤ α := by linarith [norm_nonneg x]
  have hxU : x ∈ μ.ballUnion := connectedComponentIn_nonempty_iff.1 ⟨y, hyC⟩
  rw [← dist_zero_right] at hx hy
  -- The component of `x` starts within `α` of `k` and reaches distance `9 * α` from `k`; a ball
  -- meeting it in `closedBall k (8 * α)` is centred in `ball k (10 * α)`, or it is a far ball.
  refine renormEvent_of_isPreconnected_of_far (not_not.1 hfar) isPreconnected_connectedComponentIn
    ⟨x, mem_connectedComponentIn hxU, mem_closedBall.2 hxk⟩ (fun hsub ↦ ?_)
    (connectedComponentIn_subset _ _)
  have := mem_ball.1 (hsub hyC)
  linarith [dist_triangle y k 0, dist_triangle k x 0, dist_comm x k]

end Seminormed

end MeasureTheory.Measure
