/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.UniformOn
public import TauCeti.Analysis.SierpinskiGasket.Neighbors
public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Crossing.Law
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Crossing.Time
import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Excursion
import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.MeasureTheory.Measure.Domination
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# The first crossing of the level-one graph of the Sierpiński gasket

The random walk of the level-`1` network of the gasket is the simple random walk on the level-`1`
graph, because all edges have the same conductance. Started at the corner `p₀`, it crosses the graph
when it first hits `{p₁, p₂}`. This file finds the joint law of the time and of the end point of
the crossing (`map_hittingAfter_prodMk_exit_levelNetwork_one_walk`):

* the crossing time has the law `crossingLaw` of `2 + G`, for `G` geometric on `{0, 1, 2, …}` with
  success probability `1/4`. This is the case `n = 1` of the law of the crossing time of the
  level-`n` graph (`map_crossingTime_one`), so its mean is `5` and its variance is `12`
  (`integral_crossingTime`, `variance_crossingTime`);
* the crossing ends at `p₁` and at `p₂` with probability `1/2` each
  (`map_exit_levelNetwork_one_walk`), independently of the crossing time
  (`indepFun_hittingAfter_exit_levelNetwork_one_walk`).

The mean `5` is the time scaling factor of the random walks on the level graphs: the walk on the
level-`(n+1)` graph, watched on the vertices of level `n`, crosses copies of the level-`1` graph.

This is the excursion from `p₀` at level `0`: the corners `p₁` and `p₂` are the vertices of level
`0` other than `p₀`. So the joint law is the case `n = 0`, `x = p₀` of the law of an excursion
(`map_hittingAfter_prodMk_exit_vertices_sdiff_singleton`), together with the fact that one step from
`p₀` of the walk on the triangle is uniform on `{p₁, p₂}`.

## References

* M. T. Barlow, *Diffusions on fractals*, in: Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Mathematics 1690, Springer, 1998, 1–121, Lemma 2.16.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.SierpinskiGasket

/-! ### The joint law of the crossing time and the exit point -/

/-- The vertices of level `0` other than `p₀` are `p₁` and `p₂`. -/
private theorem vertices_zero_sdiff_corner_zero :
    {v : ↥(vertices 1) | (v : Plane) ∈ vertices 0} \ {cornerVertex 1 0} =
      {cornerVertex 1 1, cornerVertex 1 2} := by
  ext v
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_vertices_zero, Set.mem_singleton_iff,
    Set.mem_insert_iff, Subtype.ext_iff, coe_cornerVertex]
  constructor
  · rintro ⟨⟨i, hi⟩, h0⟩
    fin_cases i
    · exact absurd hi.symm h0
    · exact .inl hi.symm
    · exact .inr hi.symm
  · rintro (h | h) <;> rw [h]
    · exact ⟨⟨1, rfl⟩, corner_injective.ne (by decide)⟩
    · exact ⟨⟨2, rfl⟩, corner_injective.ne (by decide)⟩

private theorem measurable_crossing :
    Measurable fun ω : ℕ → ↥(vertices 1) ↦
      Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0 :=
  measurable_hittingAfter_coord .of_discrete 0

private theorem measurable_exit :
    Measurable fun ω : ℕ → ↥(vertices 1) ↦
      ω ((Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0).untopD 0) :=
  measurable_id.eval_index ((measurable_of_countable (WithTop.untopD 0)).comp measurable_crossing)

private theorem isProbabilityMeasure_uniformOn_exit :
    IsProbabilityMeasure (uniformOn {cornerVertex 1 1, cornerVertex 1 2}) :=
  isProbabilityMeasure_uniformOn (Set.toFinite _) (Set.insert_nonempty _ _)

private theorem uniformOn_exit_singleton {z : ↥(vertices 1)}
    (hz : z = cornerVertex 1 1 ∨ z = cornerVertex 1 2) :
    uniformOn {cornerVertex 1 1, cornerVertex 1 2} {z} = 2⁻¹ := by
  classical
  have hne : cornerVertex 1 1 ≠ cornerVertex 1 2 :=
    fun h ↦ corner_injective.ne (by decide : (1 : Fin 3) ≠ 2) (by
      simpa using congrArg Subtype.val h)
  have h := Finset.uniformOn_coe_finset_apply_singleton {cornerVertex 1 1, cornerVertex 1 2} z
  rw [ite_eq_left (by simpa using hz), Finset.card_pair hne] at h
  simpa using h

/-- One step from `p₀` of the walk on the triangle is uniform on `{p₁, p₂}`. -/
private theorem map_inclusion_levelNetwork_zero_walk :
    ((levelNetwork 0).walk (cornerVertex 0 0)).map
        (Set.inclusion (vertices_subset_vertices_succ 0)) =
      uniformOn {cornerVertex 1 1, cornerVertex 1 2} := by
  have hU := isProbabilityMeasure_uniformOn_exit
  have hι := measurable_of_countable (Set.inclusion (vertices_subset_vertices_succ 0))
  refine (Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff_singleton.2 fun z ↦ ?_)).symm
  by_cases hz : z = cornerVertex 1 1 ∨ z = cornerVertex 1 2
  · have hstep (i : Fin 3) (hi : corner i ∈ neighbors 0 (corner 0)) :
        ((levelNetwork 0).walk (cornerVertex 0 0)).map
          (Set.inclusion (vertices_subset_vertices_succ 0)) {cornerVertex 1 i} = 2⁻¹ := by
      have hpre : Set.inclusion (vertices_subset_vertices_succ 0) ⁻¹' {cornerVertex 1 i} =
          {cornerVertex 0 i} := by
        ext y
        simp [Subtype.ext_iff]
      rw [Measure.map_apply hι (measurableSet_singleton _), hpre,
        levelNetwork_walk_apply_singleton, ite_eq_left (by simpa using mem_neighbors.1 hi),
        coe_cornerVertex, card_neighbors_corner, Nat.cast_ofNat]
    rw [uniformOn_exit_singleton hz]
    rcases hz with rfl | rfl
    · exact (hstep 1 (by simp [neighbors_zero_corner])).ge
    · exact (hstep 2 (by simp [neighbors_zero_corner])).ge
  · rw [(uniformOn_eq_zero_iff (Set.toFinite _)).2 (by simpa using hz)]
    exact zero_le

/-- For the walk on the level-`1` graph started at `p₀`, the probability that the first hit of
`{p₁, p₂}` is at time `k + 2` and at a given one of the two points is `(1/4) (3/4)^k / 2`. -/
theorem markovChainLaw_levelNetwork_one_real_hittingAfter_eq_and_eq {z : ↥(vertices 1)}
    (hz : z = cornerVertex 1 1 ∨ z = cornerVertex 1 2) (k : ℕ) :
    (markovChainLaw (Measure.dirac (cornerVertex 1 0)) (levelNetwork 1).walk).real
        {ω | Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0 = (k + 2 : ℕ) ∧
          ω (k + 2) = z} = 1 / 4 * (3 / 4) ^ k / 2 := by
  have hz' : (z : Plane) ∈ neighbors 0 (cornerVertex 1 0) := by
    rcases hz with rfl | rfl <;> simp [neighbors_zero_corner]
  have h := markovChainLaw_hittingAfter_vertices_sdiff_singleton_eq_add_two_and_eq hz' k
  rw [vertices_zero_sdiff_corner_zero, coe_cornerVertex, card_neighbors_corner] at h
  rw [measureReal_def, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [div_eq_mul_inv]

/-- **The level-one crossing.** For the walk on the level-`1` graph started at `p₀`, the time of the
first hit of `{p₁, p₂}` and the point `p₁` or `p₂` that is hit have as joint law the product of the
law `crossingLaw` of `2 + G`, with `G` geometric of success probability `1/4`, and the uniform law
on `{p₁, p₂}`. -/
theorem map_hittingAfter_prodMk_exit_levelNetwork_one_walk :
    (markovChainLaw (Measure.dirac (cornerVertex 1 0)) (levelNetwork 1).walk).map
        (fun ω ↦ (Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0,
          ω ((Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0).untopD 0))) =
      (crossingLaw.map (Nat.cast : ℕ → WithTop ℕ)).prod
        (uniformOn {cornerVertex 1 1, cornerVertex 1 2}) := by
  have h := map_hittingAfter_prodMk_exit_vertices_sdiff_singleton (n := 0) (x := cornerVertex 1 0)
    (by simp)
  have hcorner (hx : (cornerVertex 1 0 : Plane) ∈ vertices 0) :
      (⟨cornerVertex 1 0, hx⟩ : ↥(vertices 0)) = cornerVertex 0 0 := Subtype.ext (by simp)
  rwa [vertices_zero_sdiff_corner_zero, hcorner, map_inclusion_levelNetwork_zero_walk] at h

/-- For the walk on the level-`1` graph started at `p₀`, the probability that the first hit of
`{p₁, p₂}` is at time `k + 2` is `(1/4) (3/4)^k`. -/
theorem markovChainLaw_levelNetwork_one_real_hittingAfter_eq_add_two (k : ℕ) :
    (markovChainLaw (Measure.dirac (cornerVertex 1 0)) (levelNetwork 1).walk).real
      {ω | Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0 = (k + 2 : ℕ)} =
        1 / 4 * (3 / 4) ^ k := by
  have h := walkLaw_real_crossingTime_eq 1 (k + 2)
  rw [pow_one, Measure.gwKernel_one, crossingLaw_real_singleton_add_two, mul_comm] at h
  simpa only [walkLaw_def, crossingTime_def] using h

/-- The walk on the level-`1` graph started at `p₀` first hits `{p₁, p₂}` at `p₁` and at `p₂` with
probability `1/2` each. -/
theorem map_exit_levelNetwork_one_walk :
    (markovChainLaw (Measure.dirac (cornerVertex 1 0)) (levelNetwork 1).walk).map
        (fun ω ↦ ω ((Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0).untopD 0)) =
      uniformOn {cornerVertex 1 1, cornerVertex 1 2} := by
  have h := congrArg Measure.snd map_hittingAfter_prodMk_exit_levelNetwork_one_walk
  rw [Measure.snd_map_prodMk measurable_crossing measurable_exit] at h
  exact h.trans Measure.snd_prod

/-- For the walk on the level-`1` graph started at `p₀`, the point where `{p₁, p₂}` is first hit is
independent of the time of the hit. -/
theorem indepFun_hittingAfter_exit_levelNetwork_one_walk :
    IndepFun (fun ω ↦ Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0)
      (fun ω ↦ ω ((Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0).untopD 0))
      (markovChainLaw (Measure.dirac (cornerVertex 1 0)) (levelNetwork 1).walk) := by
  have htime := map_crossingTime_one
  rw [walkLaw_def, funext (crossingTime_def 1)] at htime
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_crossing.aemeasurable
    measurable_exit.aemeasurable, map_exit_levelNetwork_one_walk, htime,
    map_hittingAfter_prodMk_exit_levelNetwork_one_walk]

end TauCeti.SierpinskiGasket
