/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Basic
public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Crossing.Law
import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Decimation
import TauCeti.Probability.Process.HittingTime.Nested

/-!
# Nesting of the random walks on the Sierpiński gasket across levels

Let `m ≤ n`, run the simple random walk on the level-`n` graph of the Sierpiński gasket from a
vertex `x` of level `m`, and watch it at its successive disjoint hits of `V_m`. Then the points
reached form the simple random walk on the level-`m` graph from `x`. The durations between the hits
are independent of these points and of each other, and each has the law `ν_(n-m)` of generation
`n - m` of the Galton–Watson process with offspring law `TauCeti.SierpinskiGasket.crossingLaw`
started from one individual (`TauCeti.SierpinskiGasket.map_skeleton_durations`). This is also the
law of the crossing time of the level-`(n - m)` graph
(`TauCeti.SierpinskiGasket.map_crossingTime`), and its mean is `5^(n-m)`. So, in law, the walk on a
finer graph is the walk on a coarser one, slowed down by independent random durations.

For `n = m + 1` this is the decimation theorem
(`TauCeti.SierpinskiGasket.map_skeleton_durations_succ`), and the general case follows by induction
on `n`: a path watched on `V_m` is the path watched on `V_n`, watched in turn on `V_m`, and the law
of the result is that of `ProbabilityTheory.HasLaw.prodMk_skeleton_durations_of_subset`.

For a single step, the walk on the level-`n` graph from `x` first reaches a point of `V_m` other
than `x` at time `d` and at the neighbour `z` of `x` in the level-`m` graph with probability
`ν_(n-m) {d}` divided by the number of neighbours of `x` in that graph
(`TauCeti.SierpinskiGasket.walkLaw_real_disjointHits_one_eq_and_skeleton_one_eq`).

## Main results

* `TauCeti.SierpinskiGasket.map_skeleton_durations`: the joint law of the points of `V_m` reached by
  the walk of level `n` and of the durations between them.
* `TauCeti.SierpinskiGasket.walkLaw_real_disjointHits_one_eq_and_skeleton_one_eq`: the joint law of
  the first new point of `V_m` reached and of the time needed to reach it.

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, (2.9) and Proposition 2.17,
  where the nesting is stated without proof.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace TauCeti.SierpinskiGasket

variable {m n : ℕ}

/-- The watched path, read in the plane, is the path in the plane watched on `V_m`. -/
private theorem skeleton_durations_vertices_coe (m : ℕ) (ω : ℕ → ↥(vertices n)) :
    (skeleton (vertices m : Set Plane) fun k ↦ (ω k : Plane),
        durations (vertices m : Set Plane) fun k ↦ (ω k : Plane)) =
      (fun k ↦ ((skeleton (levelSet m n) ω k : ↥(vertices n)) : Plane),
        durations (levelSet m n) ω) := by
  have hpre : (Subtype.val : ↥(vertices n) → Plane) ⁻¹' vertices m = levelSet m n :=
    ext fun _ ↦ mem_levelSet.symm
  have hinj : InjOn (Subtype.val : ↥(vertices n) → Plane) (Subtype.val ⁻¹' vertices m) :=
    Subtype.val_injective.injOn
  have hs := hinj.skeleton_comp ω
  have hd := hinj.durations_comp ω
  rw [hpre] at hs hd
  exact Prod.ext hs hd

/-- The law of the watched walk, as a statement about the path law of the walk in the plane. -/
private theorem hasLaw_skeleton_durations_vertices_iff {x : ↥(vertices n)}
    {η : Measure ((ℕ → Plane) × (ℕ → ℕ))} :
    HasLaw (fun y ↦ (skeleton (vertices m : Set Plane) y, durations (vertices m : Set Plane) y)) η
        ((walkLaw n x).map fun ω k ↦ (ω k : Plane)) ↔
      (walkLaw n x).map (fun ω ↦
        (fun k ↦ ((skeleton (levelSet m n) ω k : ↥(vertices n)) : Plane),
          durations (levelSet m n) ω)) = η := by
  have hA : MeasurableSet (vertices m : Set Plane) := (toFinite _).measurableSet
  have hm : Measurable fun y : ℕ → Plane ↦
      (skeleton (vertices m : Set Plane) y, durations (vertices m : Set Plane) y) :=
    (measurable_skeleton hA).prodMk (measurable_durations hA)
  have hval : Measurable fun (ω : ℕ → ↥(vertices n)) k ↦ (ω k : Plane) := by fun_prop
  have hmap := Measure.map_map (μ := walkLaw n x) hm hval
  simp only [Function.comp_def, skeleton_durations_vertices_coe] at hmap
  rw [← hmap]
  exact ⟨fun h ↦ h.map_eq, fun h ↦ ⟨hm.aemeasurable, h⟩⟩

/-- No generation of the Galton–Watson process with offspring law `crossingLaw` is empty. -/
private theorem gwKernel_pow_crossingLaw_one_singleton_zero (n : ℕ) :
    (crossingLaw.gwKernel ^ n) 1 {0} = 0 :=
  measure_eq_zero_iff_ae_notMem.2 <| by
    filter_upwards [ae_two_pow_mul_le_gwKernel_pow_crossingLaw n 1] with t ht h0
    rw [mem_singleton_iff.1 h0] at ht
    simp at ht

/-- **Nesting across levels.** For `m ≤ n`, run the walk on the level-`n` graph from a point `x` of
`V_m`, and watch it at its successive disjoint hits of `V_m`. The points reached and the durations
between the hits are independent. The points reached form the walk on the level-`m` graph started at
`x`, and the durations are independent with the law of generation `n - m` of the Galton–Watson
process with offspring law `crossingLaw` started from one individual. The points are compared as
paths in the plane. -/
theorem map_skeleton_durations (hmn : m ≤ n) {x : ↥(vertices m)} {x' : ↥(vertices n)}
    (hx : (x' : Plane) = x) :
    (walkLaw n x').map (fun ω ↦
        (fun k ↦ ((skeleton (levelSet m n) ω k : ↥(vertices n)) : Plane),
          durations (levelSet m n) ω)) =
      ((walkLaw m x).map fun ω k ↦ (ω k : Plane)).prod
        (Measure.infinitePi fun _ ↦ (crossingLaw.gwKernel ^ (n - m)) 1) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    -- On its own level the walk moves at every step, so every time is a disjoint hit.
    obtain rfl : x' = x := Subtype.ext hx
    have hval : Measurable fun (ω : ℕ → ↥(vertices m)) k ↦ (ω k : Plane) := by fun_prop
    have h1 : (fun _ : ℕ ↦ (crossingLaw.gwKernel ^ (m - m)) 1) = fun _ ↦ Measure.dirac 1 := by
      simp [Kernel.one_def, Kernel.id_apply]
    rw [h1, Measure.infinitePi_dirac fun _ : ℕ ↦ 1, Measure.prod_dirac,
      Measure.map_map (by fun_prop) hval]
    refine Measure.map_congr ?_
    filter_upwards [ae_walkLaw_forall_apply_succ_ne x'] with ω hω
    have hA (k : ℕ) : ω k ∈ levelSet m m := by simp
    simp only [skeleton_eq_self hA hω, funext (durations_eq_one hA hω), Function.comp_apply]
  | succ n hmn ih =>
    have hxn : (x : Plane) ∈ vertices n := monotone_vertices hmn x.property
    have hstep := hasLaw_skeleton_durations_vertices_iff.2
      (map_skeleton_durations_succ (x := ⟨x, hxn⟩) hx)
    have hnest := hstep.prodMk_skeleton_durations_of_subset (X := id) (monotone_vertices hmn)
      (toFinite _).measurableSet
      (hasLaw_skeleton_durations_vertices_iff.2 (ih (x' := ⟨x, hxn⟩) rfl))
      fun _ ↦ gwKernel_pow_crossingLaw_one_singleton_zero _
    rw [Nat.succ_sub hmn, Nat.succ_eq_add_one, ← Measure.gwKernel_pow_apply_bind_convolutionPower]
    exact hasLaw_skeleton_durations_vertices_iff.1 hnest

/-- The walk in the plane is at each neighbour of its starting point with the same probability after
one step. -/
private theorem map_coe_walkLaw_real_apply_one_eq {x : ↥(vertices n)} {z : Plane}
    (hz : z ∈ neighbors n x) :
    ((walkLaw n x).map fun ω k ↦ (ω k : Plane)).real {y | y 1 = z} =
      ((neighbors n x).card : ℝ)⁻¹ := by
  have hzn : z ∈ vertices n := mem_vertices_of_mem_neighbors (mem_neighbors_comm.1 hz)
  have hpre : (fun (ω : ℕ → ↥(vertices n)) k ↦ (ω k : Plane)) ⁻¹' {y | y 1 = z} =
      (fun ω ↦ ω 1) ⁻¹' {⟨z, hzn⟩} := by
    ext ω
    simp [Subtype.ext_iff]
  rw [map_measureReal_apply (by fun_prop)
      (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const), hpre,
    ← map_measureReal_apply (measurable_pi_apply 1) (measurableSet_singleton _), walkLaw_def,
    markovChainLaw_dirac_map_eval_one, measureReal_def, levelNetwork_walk_apply_singleton,
    ite_eq_left (mem_neighbors.1 hz), ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- **One step of the nested walk.** For `m ≤ n`, run the walk on the level-`n` graph from a point
`x` of `V_m`, and let `z` be a neighbour of `x` in the level-`m` graph. The probability that the
first point of `V_m` other than `x` that the walk reaches is `z`, and that it is reached at time
`d`, is the mass of `d` in generation `n - m` of the Galton–Watson process with offspring law
`crossingLaw`, divided by the number of neighbours of `x` in the level-`m` graph. -/
theorem walkLaw_real_disjointHits_one_eq_and_skeleton_one_eq (hmn : m ≤ n) {x : ↥(vertices n)}
    {z : Plane} (hz : z ∈ neighbors m x) (d : ℕ) :
    (walkLaw n x).real {ω | disjointHits (levelSet m n) ω 1 = d ∧
        ((skeleton (levelSet m n) ω 1 : ↥(vertices n)) : Plane) = z} =
      ((crossingLaw.gwKernel ^ (n - m)) 1).real {d} / (neighbors m x).card := by
  have hx : (x : Plane) ∈ vertices m := mem_vertices_of_mem_neighbors hz
  have hA : MeasurableSet (levelSet m n) := (toFinite _).measurableSet
  have hF : Measurable fun ω : ℕ → ↥(vertices n) ↦
      (fun k ↦ ((skeleton (levelSet m n) ω k : ↥(vertices n)) : Plane),
        durations (levelSet m n) ω) :=
    (Measurable.of_eval fun k ↦ measurable_subtypeVal.comp
      ((measurable_pi_apply k).comp (measurable_skeleton hA))).prodMk (measurable_durations hA)
  have hs : MeasurableSet {y : ℕ → Plane | y 1 = z} :=
    measurableSet_eq_fun (measurable_pi_apply 1) measurable_const
  have he : MeasurableSet {e : ℕ → ℕ | e 0 = d} :=
    measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  -- The first disjoint hit is at time `0`, so the next one is at the time given by the duration.
  have hE : {ω | disjointHits (levelSet m n) ω 1 = d ∧
        ((skeleton (levelSet m n) ω 1 : ↥(vertices n)) : Plane) = z} =ᵐ[walkLaw n x]
      (fun ω ↦ (fun k ↦ ((skeleton (levelSet m n) ω k : ↥(vertices n)) : Plane),
        durations (levelSet m n) ω)) ⁻¹' ({y | y 1 = z} ×ˢ {e | e 0 = d}) := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [ae_walkLaw_apply_zero x, ae_walkLaw_forall_disjointHits_levelSet_ne_top m x]
      with ω h0 hfin
    have h1 := disjointHits_add_durations (hfin 1)
    rw [disjointHits_zero_of_mem (h0 ▸ mem_levelSet.2 hx), Nat.cast_zero, zero_add] at h1
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, ← h1, Nat.cast_inj, and_comm]
  have hdur : (Measure.infinitePi fun _ : ℕ ↦ (crossingLaw.gwKernel ^ (n - m)) 1).real
      {e | e 0 = d} = ((crossingLaw.gwKernel ^ (n - m)) 1).real {d} :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (crossingLaw.gwKernel ^ (n - m)) 1)
      0).measureReal_preimage (measurableSet_singleton d).nullMeasurableSet
  rw [measureReal_congr hE, ← map_measureReal_apply hF (hs.prod he),
    map_skeleton_durations hmn (x := ⟨x, hx⟩) rfl, measureReal_prod_prod, hdur,
    map_coe_walkLaw_real_apply_one_eq (x := ⟨x, hx⟩) hz, div_eq_inv_mul]

end TauCeti.SierpinskiGasket
