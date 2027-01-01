/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Basic
public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Crossing.Law
import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Excursion
import TauCeti.MeasureTheory.Measure.Domination
import TauCeti.MeasureTheory.Measure.NatCast
import TauCeti.Probability.MarkovChain.StrongMarkov.DisjointHits

/-!
# Decimation of the random walk on the Sierpiński gasket

Run the simple random walk on the level-`(n + 1)` graph of the Sierpiński gasket from a vertex `x`
of level `n`, and watch it at its successive disjoint hits of `V_n`: the first time `σ₀ = 0`, and
then the first time `σ_(k+1)` after `σ_k` at which it is at a point of `V_n` other than the one at
time `σ_k`. Then the points reached form the simple random walk on the level-`n` graph from `x`.
The durations `σ_(k+1) - σ_k` are independent of these points and of each other, and each has the
crossing-time law `ν` of `TauCeti.SierpinskiGasket.crossingLaw`, whose mean is `5`. So the walk on
the next graph is the same walk, slowed down by independent random durations. This self-similarity
is the basis for the scaling of the walks, in which time is divided by `5^n` at level `n`.
Almost surely all the disjoint hits exist
(`TauCeti.SierpinskiGasket.ae_walkLaw_forall_disjointHits_levelSet_ne_top`).

The law of one step of the watched walk is the law of an excursion
(`markovChainLaw_hittingAfter_vertices_sdiff_singleton_eq_add_two_and_mem`), and the statement about
whole paths follows from it by the strong Markov property
(`MeasureTheory.Measure.markovChainLaw_map_prodMk_skeleton_durations_eq_prod`). The vertices of
levels `n` and `n + 1` are different types, so the points reached are compared with the walk of
level `n` as paths in the plane.

## Main results

* `TauCeti.SierpinskiGasket.map_skeleton_durations_succ`: the joint law of the points reached and
  the durations.

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, Lemma 2.15 and the paragraph
  after Lemma 2.16.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace TauCeti.SierpinskiGasket

variable {n : ℕ}

/-- For a path that starts at a vertex `x` of level `n`, the disjoint hit `σ₁` of `V_n` is the first
time at which it is in `V_n \ {x}`. -/
private theorem disjointHits_levelSet_succ_one {x : ↥(vertices (n + 1))}
    (hx : (x : Plane) ∈ vertices n) {ω : ℕ → ↥(vertices (n + 1))} (h0 : ω 0 = x) :
    disjointHits (levelSet n (n + 1)) ω 1 =
      Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {x}) 0 := by
  have hset : levelSet n (n + 1) = {v : ↥(vertices (n + 1)) | (v : Plane) ∈ vertices n} :=
    ext fun _ ↦ mem_levelSet
  rw [disjointHits_succ_of_eq (disjointHits_zero_of_mem (by rw [h0]; exact mem_levelSet.2 hx)),
    h0, hset]
  refine Function.hittingAfter_eq_of_le_hittingAfter zero_le_one
    (Function.le_hittingAfter fun s _ hs ↦ WithTop.coe_le_coe.2 (Nat.one_le_iff_ne_zero.2 ?_))
  rintro rfl
  exact hs.2 h0

/-- The mass that one step of the watched walk from `x` gives to the point `z` and the time `k + 2`
is at least the product of the masses under the two laws. -/
private theorem map_walk_singleton_mul_crossingLaw_singleton_le (x : ↥(vertices n))
    (z : ↥(vertices (n + 1))) (k : ℕ) :
    ((levelNetwork n).walk x).map (inclusion (vertices_subset_vertices_succ n)) {z} *
        crossingLaw {k + 2} ≤
      walkLaw (n + 1) (inclusion (vertices_subset_vertices_succ n) x)
        {ω | skeleton (levelSet n (n + 1)) ω 1 = z ∧
          disjointHits (levelSet n (n + 1)) ω 1 = (k + 2 : ℕ)} := by
  set ι := inclusion (vertices_subset_vertices_succ n)
  have hx : (ι x : Plane) ∈ vertices n := x.property
  have hpre : ι ⁻¹' {z} = {y : ↥(vertices n) | (y : Plane) ∈ ({(z : Plane)} : Set Plane)} := by
    ext y
    simp [ι, Subtype.ext_iff]
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton z), hpre,
    crossingLaw_singleton_add_two, mul_comm, mul_comm ((3 / 4 : ℝ) ^ k)]
  refine (markovChainLaw_hittingAfter_vertices_sdiff_singleton_eq_add_two_and_mem hx k
    {(z : Plane)}).symm.trans_le ?_
  rw [← walkLaw_def]
  refine measure_mono_ae ?_
  filter_upwards [ae_walkLaw_apply_zero (ι x)] with ω h0 hω
  have h1 := (disjointHits_levelSet_succ_one hx h0).trans hω.1
  exact ⟨(skeleton_of_eq h1).trans (Subtype.ext hω.2), h1⟩

/-- **One step of the watched walk.** From a vertex `x` of level `n`, the next point of `V_n`
reached by the walk of level `n + 1` has the law of one step from `x` of the walk of level `n`. It
is independent of the time needed to reach it, whose law is the crossing-time law. -/
private theorem map_skeleton_one_disjointHits_one (x : ↥(vertices n)) :
    (walkLaw (n + 1) (inclusion (vertices_subset_vertices_succ n) x)).map
        (fun ω ↦ (skeleton (levelSet n (n + 1)) ω 1, disjointHits (levelSet n (n + 1)) ω 1)) =
      (((levelNetwork n).walk x).map (inclusion (vertices_subset_vertices_succ n))).prod
        (crossingLaw.map WithTop.some) := by
  have hA : MeasurableSet (levelSet n (n + 1)) := (toFinite _).measurableSet
  have hm : Measurable fun ω : ℕ → ↥(vertices (n + 1)) ↦
      (skeleton (levelSet n (n + 1)) ω 1, disjointHits (levelSet n (n + 1)) ω 1) :=
    ((measurable_pi_apply 1).comp (measurable_skeleton hA)).prodMk (measurable_disjointHits hA 1)
  have := (Measure.isProbabilityMeasure_map_iff (μ := (levelNetwork n).walk x)
    (measurable_of_countable (inclusion (vertices_subset_vertices_succ n))).aemeasurable).2
    inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := crossingLaw)
    (measurable_of_countable (Nat.cast : ℕ → WithTop ℕ)).aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff
    (μ := walkLaw (n + 1) (inclusion (vertices_subset_vertices_succ n) x)) hm.aemeasurable).2
    inferInstance
  rw [← funext Nat.cast_withTop]
  -- Two probability measures are equal as soon as one is bounded by the other. The space is
  -- countable, so it is enough to compare them at points, and the right-hand side has all its mass
  -- at the points `(z, k + 2)`.
  refine (Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff_singleton.2 fun p ↦ ?_)).symm
  obtain ⟨z, t⟩ := p
  rw [← singleton_prod_singleton, Measure.prod_prod]
  by_cases ht : ∃ k : ℕ, ((k + 2 : ℕ) : WithTop ℕ) = t
  · obtain ⟨k, rfl⟩ := ht
    rw [Measure.map_natCast_singleton, singleton_prod_singleton,
      Measure.map_apply hm (measurableSet_singleton _)]
    refine (map_walk_singleton_mul_crossingLaw_singleton_le x z k).trans_eq ?_
    congr 1
    ext ω
    simp
  · rw [map_natCast_crossingLaw_singleton_eq_zero (not_exists.1 ht), mul_zero]
    exact zero_le

/-- **Decimation.** Run the walk on the level-`(n + 1)` graph from a point `x` of `V_n`, and watch
it at its successive disjoint hits of `V_n`. The points reached and the durations between the hits
are independent. The points reached form the walk on the level-`n` graph started at `x`, and the
durations are independent with the crossing-time law `crossingLaw`. The points are compared as paths
in the plane. -/
theorem map_skeleton_durations_succ {x : ↥(vertices n)} {x' : ↥(vertices (n + 1))}
    (hx : (x' : Plane) = x) :
    (walkLaw (n + 1) x').map (fun ω ↦
        (fun k ↦ ((skeleton (levelSet n (n + 1)) ω k : ↥(vertices (n + 1))) : Plane),
          durations (levelSet n (n + 1)) ω)) =
      ((walkLaw n x).map fun ω k ↦ (ω k : Plane)).prod
        (Measure.infinitePi fun _ ↦ crossingLaw) := by
  obtain rfl : x' = inclusion (vertices_subset_vertices_succ n) x := Subtype.ext hx
  have hA : MeasurableSet (levelSet n (n + 1)) := (toFinite _).measurableSet
  have hval (m : ℕ) : Measurable fun (ω : ℕ → ↥(vertices m)) k ↦ (ω k : Plane) := by fun_prop
  have h := Measure.markovChainLaw_map_prodMk_skeleton_durations_eq_prod (Measure.dirac x)
    (κ := (levelNetwork (n + 1)).walk) hA
    (measurable_of_countable (inclusion (vertices_subset_vertices_succ n)))
    (fun y ↦ mem_levelSet.2 y.property) fun y ↦ by
      rw [← walkLaw_def]
      exact map_skeleton_one_disjointHits_one y
  rw [Measure.map_dirac, ← walkLaw_def, ← walkLaw_def] at h
  -- Read both sides in the plane.
  have h' := congrArg (Measure.map
    (Prod.map (fun (ω : ℕ → ↥(vertices (n + 1))) k ↦ (ω k : Plane)) id)) h
  rw [Measure.map_map ((hval _).prodMap measurable_id)
    ((measurable_skeleton hA).prodMk (measurable_durations hA)),
    ← Measure.map_prod_map _ _ (hval _) measurable_id, Measure.map_id,
    Measure.map_map (hval _) (by fun_prop)] at h'
  exact h'

end TauCeti.SierpinskiGasket
