/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Basic
public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Crossing.Law
import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Excursion
import TauCeti.Data.Nat.Cast.WithTop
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
(`TauCeti.SierpinskiGasket.map_hittingAfter_prodMk_exit_vertices_sdiff_singleton`), and the
statement about whole paths follows from it by the strong Markov property
(`MeasureTheory.Measure.markovChainLaw_map_prodMk_skeleton_durations_eq_prod`). The vertices of
levels `n` and `n + 1` are different types, so the points reached are compared with the walk of
level `n` as paths in the plane.

## Main results

* `TauCeti.SierpinskiGasket.map_skeleton_one_disjointHits_one`: the joint law of the first new point
  reached and of the time needed to reach it.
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

/-- **One step of the watched walk.** From a vertex `x` of level `n`, the next point of `V_n`
reached by the walk of level `n + 1` has the law of one step from `x` of the walk of level `n`. It
is independent of the time needed to reach it, whose law is the crossing-time law. -/
theorem map_skeleton_one_disjointHits_one (x : ↥(vertices n)) :
    (walkLaw (n + 1) (inclusion (vertices_subset_vertices_succ n) x)).map
        (fun ω ↦ (skeleton (levelSet n (n + 1)) ω 1, disjointHits (levelSet n (n + 1)) ω 1)) =
      (((levelNetwork n).walk x).map (inclusion (vertices_subset_vertices_succ n))).prod
        (crossingLaw.map WithTop.some) := by
  set ι := inclusion (vertices_subset_vertices_succ n)
  have hset : levelSet n (n + 1) = {v : ↥(vertices (n + 1)) | (v : Plane) ∈ vertices n} :=
    ext fun _ ↦ mem_levelSet
  have hτ : Measurable fun ω : ℕ → ↥(vertices (n + 1)) ↦
      Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {ι x}) 0 :=
    measurable_hittingAfter_coord (toFinite _).measurableSet 0
  have hm : Measurable fun ω : ℕ → ↥(vertices (n + 1)) ↦
      (Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {ι x}) 0,
        ω ((Function.hittingAfter ω ({v | (v : Plane) ∈ vertices n} \ {ι x}) 0).untopD 0)) :=
    hτ.prodMk (measurable_id.eval_index ((measurable_of_countable (WithTop.untopD 0)).comp hτ))
  -- This is the law of an excursion, with the two coordinates exchanged: for a path that starts at
  -- `x`, the disjoint hit `σ₁` is the first time at which it is in `V_n` away from `x`.
  have h := congrArg (Measure.map Prod.swap)
    (map_hittingAfter_prodMk_exit_vertices_sdiff_singleton (x := ι x) x.property)
  rw [Measure.prod_swap, Measure.map_map measurable_swap hm,
    funext Nat.cast_withTop, ← walkLaw_def] at h
  refine (Measure.map_congr ?_).trans h
  filter_upwards [ae_walkLaw_apply_zero (ι x),
    ae_walkLaw_forall_disjointHits_levelSet_ne_top n (ι x)] with ω h0 hfin
  obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast (hfin 1)
  have h1 := disjointHits_one_of_mem (A := levelSet n (n + 1)) (ω := ω)
    (h0 ▸ mem_levelSet.2 x.property)
  rw [ht, h0, hset] at h1
  simp only [Function.comp_apply, Prod.swap_prod_mk, ← h1, skeleton_of_eq ht, ht, Nat.cast_withTop,
    WithTop.untopD_coe]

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
