/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import TauCeti.Analysis.SierpinskiGasket.Neighbors
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.Process.Markov.Chain
public import TauCeti.Topology.UnitInterval.Quarter
import TauCeti.Analysis.SierpinskiGasket.Renormalisation
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.MarkovChain.HitBefore

/-!
# The first crossing of the level-one graph of the Sierpiński gasket

The random walk of the level-`1` network of the gasket is the simple random walk on the level-`1`
graph, because all edges have the same conductance. Started at the corner `p₀`, it crosses the graph
when it first hits `{p₁, p₂}`. This file finds the joint law of the time and of the end point of
the crossing (`map_hittingAfter_prodMk_exit_levelNetwork_one_walk`):

* the crossing time is finite almost surely and has the law of `2 + G`, for `G` geometric on
  `{0, 1, 2, …}` with success probability `1/4` (`map_hittingAfter_levelNetwork_one_walk`), so its
  mean is `5` and its variance is `12`;
* the crossing ends at `p₁` and at `p₂` with probability `1/2` each
  (`map_exit_levelNetwork_one_walk`), independently of the crossing time
  (`indepFun_hittingAfter_exit_levelNetwork_one_walk`).

The mean `5` is the time scaling factor of the random walks on the level graphs: the walk on the
level-`(n+1)` graph, watched on the vertices of level `n`, crosses copies of the level-`1` graph.

Write `qᵢ` for the midpoint of the side opposite `pᵢ`. From `p₀` the walk moves to `q₁` or `q₂`,
from which it moves to a corner or to one of the two other midpoints. So the probabilities of a
first hit of `{p₁, p₂}` at time `d` and at a given one of its two points, from the starting points
`p₀`, `q₀` and, added up, `q₁` and `q₂`, satisfy a linear recursion in `d` with an explicit
solution.

## References

* M. T. Barlow, *Diffusions on fractals*, in: Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Mathematics 1690, Springer, 1998, 1–121, Lemma 2.16.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.SierpinskiGasket

/-! ### One step of the walk -/

/-- The mean of a function of the plane after one step of the walk of the level network from `x` is
its mean over the neighbours of `x`. -/
private theorem integral_levelNetwork_walk {n : ℕ} (f : Plane → ℝ) (x : ↥(vertices n)) :
    ∫ y, f y ∂(levelNetwork n).walk x =
      (∑ y ∈ neighbors n x, f y) / (neighbors n x).card := by
  classical
  have hw : (levelNetwork n).weight x = (5 / 3 : ℝ) ^ n * (neighbors n x).card := by
    simp only [ElectricalNetwork.weight_def, finsum_eq_sum_of_fintype, levelNetwork_cond]
    rw [← Finset.sum_filter, sum_filter_mem_edges_eq_sum_neighbors x.val fun _ ↦ (5 / 3 : ℝ) ^ n]
    simp [mul_comm]
  have hc : 0 < (neighbors n x).card := by
    by_cases hx₀ : x.val ∈ vertices 0
    · obtain ⟨i, hi⟩ := mem_vertices_zero.1 hx₀
      simp [← hi]
    · simp [card_neighbors_of_notMem_vertices_zero x.property hx₀]
  rw [(levelNetwork n).integral_walk (fun y : ↥(vertices n) ↦ f y) (by rw [hw]; positivity),
    hw, finsum_eq_sum_of_fintype]
  simp only [levelNetwork_cond, ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum, sum_filter_mem_edges_eq_sum_neighbors,
    mul_div_mul_left _ _ (by positivity)]

/-! ### Sums over neighbours at level one -/

private theorem sum_neighbors_one_corner_zero (g : Plane → ℝ) :
    ∑ y ∈ neighbors 1 (corner 0), g y =
      g (midpoint ℝ (corner 0) (corner 1)) + g (midpoint ℝ (corner 2) (corner 0)) := by
  classical
  have h : neighbors 1 (corner 0) = {cellMap 0 (corner 1), cellMap 0 (corner 2)} := by
    simpa using neighbors_corner 1 0
  rw [h, Finset.sum_pair ((cellMap_injective 0).ne (corner_injective.ne (by decide))),
    cellMap_apply, cellMap_apply, midpoint_comm (corner 0) (corner 2)]

private theorem midpoint_mem_vertices_one (i : Fin 3) :
    midpoint ℝ (corner (i + 1)) (corner (i + 2)) ∈ vertices 1 := by
  simpa using wordMap_midpoint_mem_vertices_succ (m := 0) Fin.elim0 i

private theorem midpoint_notMem_vertices_zero (i : Fin 3) :
    midpoint ℝ (corner (i + 1)) (corner (i + 2)) ∉ vertices 0 := by
  simpa using wordMap_midpoint_notMem_vertices (m := 0) Fin.elim0 i

private theorem sum_neighbors_one_midpoint (i : Fin 3) (g : Plane → ℝ) :
    ∑ y ∈ neighbors 1 (midpoint ℝ (corner (i + 1)) (corner (i + 2))), g y =
      g (corner (i + 1)) + (g (corner (i + 2)) + (g (midpoint ℝ (corner (i + 2)) (corner i)) +
        g (midpoint ℝ (corner i) (corner (i + 1))))) := by
  simpa using sum_neighbors_succ_wordMap_midpoint (m := 0) Fin.elim0 i g

/-! ### The recursion for the exit probabilities -/

/-- The probability that the walk on the level-`1` graph started at `x` first hits `{p₁, p₂}` at
time `d` and at the point `z`, as a function of the plane, `0` outside `V₁`. -/
private def exitProb (z : ↥(vertices 1)) (d : ℕ) (x : Plane) : ℝ :=
  open Classical in
  if hx : x ∈ vertices 1 then
    (markovChainLaw (Measure.dirac ⟨x, hx⟩) (levelNetwork 1).walk).real
      {ω | Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0 = d ∧ ω d = z}
  else 0

private theorem exitProb_coe (z : ↥(vertices 1)) (d : ℕ) (x : ↥(vertices 1)) :
    exitProb z d x = (markovChainLaw (Measure.dirac x) (levelNetwork 1).walk).real
      {ω | Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0 = d ∧ ω d = z} := by
  simp [exitProb]

/-- One step of the walk from a vertex other than `p₁` and `p₂`. -/
private theorem exitProb_succ (z : ↥(vertices 1)) (d : ℕ) {x : Plane} (hx : x ∈ vertices 1)
    (h₁ : x ≠ corner 1) (h₂ : x ≠ corner 2) :
    exitProb z (d + 1) x = (∑ y ∈ neighbors 1 x, exitProb z d y) / (neighbors 1 x).card := by
  have hxA : (⟨x, hx⟩ : ↥(vertices 1)) ∉ ({cornerVertex 1 1, cornerVertex 1 2} : Set _) := by
    simp [Subtype.ext_iff, h₁, h₂]
  have h := markovChainLaw_dirac_hittingAfter_eq_add_one_and_mem_of_notMem
    (κ := (levelNetwork 1).walk) .of_discrete (measurableSet_singleton z) hxA d
  simp only [Set.mem_singleton_iff] at h
  rw [← integral_levelNetwork_walk (exitProb z d) ⟨x, hx⟩]
  refine (exitProb_coe z (d + 1) ⟨x, hx⟩).trans ?_
  rw [measureReal_def, h, ← integral_toReal
    (measurable_of_countable _).aemeasurable (.of_forall fun _ ↦ measure_lt_top _ _)]
  exact integral_congr_ae (.of_forall fun y ↦ (exitProb_coe z d y).symm)

/-- At time `0` the walk is at its starting point. -/
private theorem exitProb_zero_of_ne {z : ↥(vertices 1)} {x : Plane} (hx : x ≠ z) :
    exitProb z 0 x = 0 := by
  by_cases hV : x ∈ vertices 1
  · rw [exitProb_coe z 0 ⟨x, hV⟩, measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (levelNetwork 1).walk ⟨x, hV⟩] with ω hω h
    exact hx (congrArg Subtype.val (hω.symm.trans h.2))
  · simp [exitProb, hV]

private theorem exitProb_zero_self {z : ↥(vertices 1)}
    (hz : z = cornerVertex 1 1 ∨ z = cornerVertex 1 2) : exitProb z 0 z = 1 := by
  rw [exitProb_coe, ← probReal_univ (μ := markovChainLaw (Measure.dirac z) (levelNetwork 1).walk)]
  refine measureReal_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [markovChainLaw_dirac_ae_apply_zero (levelNetwork 1).walk z] with ω hω
  exact iff_of_true ⟨Function.hittingAfter_eq_natCast_iff.2 ⟨le_rfl, by rwa [hω], by simp⟩, hω⟩
    (Set.mem_univ ω)

/-- Started at `p₁` or `p₂`, the walk has crossed at time `0`. -/
private theorem exitProb_succ_of_mem (z : ↥(vertices 1)) (d : ℕ) {i : Fin 3}
    (hi : i = 1 ∨ i = 2) : exitProb z (d + 1) (corner i) = 0 := by
  rw [← coe_cornerVertex 1, exitProb_coe, measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
  filter_upwards [markovChainLaw_dirac_ae_apply_zero (levelNetwork 1).walk (cornerVertex 1 i)]
    with ω hω h
  have h0 := (Function.hittingAfter_eq_natCast_iff.1 h.1).2.2 0 (by simp)
  rw [hω] at h0
  rcases hi with rfl | rfl <;> simp at h0

private theorem fin_three_add :
    (1 + 1 : Fin 3) = 2 ∧ (1 + 2 : Fin 3) = 0 ∧ (2 + 1 : Fin 3) = 0 ∧ (2 + 2 : Fin 3) = 1 := by
  decide

/-- One step of the walk from `p₀`. -/
private theorem exitProb_succ_corner_zero (z : ↥(vertices 1)) (d : ℕ) :
    exitProb z (d + 1) (corner 0) = (exitProb z d (midpoint ℝ (corner 0) (corner 1)) +
      exitProb z d (midpoint ℝ (corner 2) (corner 0))) / 2 := by
  rw [exitProb_succ z d (corner_mem_vertices 1 0) (corner_injective.ne (by decide))
    (corner_injective.ne (by decide)), sum_neighbors_one_corner_zero, card_neighbors_corner,
    Nat.cast_ofNat]

/-- One step of the walk from the midpoint `qᵢ`. -/
private theorem exitProb_succ_midpoint (z : ↥(vertices 1)) (d : ℕ) (i : Fin 3) :
    exitProb z (d + 1) (midpoint ℝ (corner (i + 1)) (corner (i + 2))) =
      (exitProb z d (corner (i + 1)) + (exitProb z d (corner (i + 2)) +
        (exitProb z d (midpoint ℝ (corner (i + 2)) (corner i)) +
          exitProb z d (midpoint ℝ (corner i) (corner (i + 1)))))) / 4 := by
  have hne (j : Fin 3) : midpoint ℝ (corner (i + 1)) (corner (i + 2)) ≠ corner j :=
    fun h ↦ midpoint_notMem_vertices_zero i (h ▸ corner_mem_vertices 0 j)
  rw [exitProb_succ z d (midpoint_mem_vertices_one i) (hne 1) (hne 2),
    sum_neighbors_one_midpoint, card_neighbors_of_notMem_vertices_zero
      (midpoint_mem_vertices_one i) (midpoint_notMem_vertices_zero i), Nat.cast_ofNat]

private theorem exitProb_zero_midpoint {z : ↥(vertices 1)}
    (hz : z = cornerVertex 1 1 ∨ z = cornerVertex 1 2) (i : Fin 3) :
    exitProb z 0 (midpoint ℝ (corner (i + 1)) (corner (i + 2))) = 0 := by
  refine exitProb_zero_of_ne fun h ↦ midpoint_notMem_vertices_zero i ?_
  rcases hz with rfl | rfl <;> simp [h]

private theorem exitProb_zero_corner {z : ↥(vertices 1)}
    (hz : z = cornerVertex 1 1 ∨ z = cornerVertex 1 2) :
    exitProb z 0 (corner 0) = 0 ∧ exitProb z 0 (corner 1) + exitProb z 0 (corner 2) = 1 := by
  have hs := exitProb_zero_self hz
  have hne (i j : Fin 3) (hij : i ≠ j) : exitProb (cornerVertex 1 i) 0 (corner j) = 0 :=
    exitProb_zero_of_ne (by simpa using corner_injective.ne hij.symm)
  rcases hz with rfl | rfl
  · rw [coe_cornerVertex] at hs
    rw [hs, hne 1 0 (by decide), hne 1 2 (by decide)]
    norm_num
  · rw [coe_cornerVertex] at hs
    rw [hs, hne 2 0 (by decide), hne 2 1 (by decide)]
    norm_num

/-- **The recursion solved.** Added up over the starting points `q₁` and `q₂`, the probability of a
first hit at time `d + 1` and at a given one of the points `p₁`, `p₂` is `(1/4) (3/4)^d`. The second
statement, on the starting points `p₀` and `q₀`, closes the induction. -/
private theorem exitProb_add_exitProb {z : ↥(vertices 1)}
    (hz : z = cornerVertex 1 1 ∨ z = cornerVertex 1 2) (d : ℕ) :
    exitProb z (d + 1) (midpoint ℝ (corner 2) (corner 0)) +
        exitProb z (d + 1) (midpoint ℝ (corner 0) (corner 1)) = 1 / 4 * (3 / 4) ^ d ∧
      exitProb z (d + 1) (corner 0) + exitProb z (d + 1) (midpoint ℝ (corner 1) (corner 2)) =
        1 / 4 * (3 / 4) ^ d := by
  have hp (d : ℕ) := exitProb_succ_corner_zero z d
  have h₀ (d : ℕ) := exitProb_succ_midpoint z d 0
  have h₁ (d : ℕ) := exitProb_succ_midpoint z d 1
  have h₂ (d : ℕ) := exitProb_succ_midpoint z d 2
  simp only [Fin.isValue, zero_add, fin_three_add] at h₀ h₁ h₂
  induction d with
  | zero =>
    have hq (i : Fin 3) := exitProb_zero_midpoint hz i
    have hq₀ := hq 0
    have hq₁ := hq 1
    have hq₂ := hq 2
    simp only [Fin.isValue, zero_add, fin_three_add] at hq₀ hq₁ hq₂
    have hc := exitProb_zero_corner hz
    rw [h₁, h₂, h₀, hp, hq₀, hq₁, hq₂, hc.1]
    constructor <;> linarith [hc.2]
  | succ d ih =>
    have t₁ := exitProb_succ_of_mem z d (Or.inl rfl : (1 : Fin 3) = 1 ∨ (1 : Fin 3) = 2)
    have t₂ := exitProb_succ_of_mem z d (Or.inr rfl : (2 : Fin 3) = 1 ∨ (2 : Fin 3) = 2)
    have h₀' := h₀ (d + 1)
    have h₁' := h₁ (d + 1)
    have h₂' := h₂ (d + 1)
    rw [t₁, t₂] at h₀'
    rw [t₂] at h₁'
    rw [t₁] at h₂'
    rw [pow_succ]
    constructor <;> linarith [ih.1, ih.2, hp (d + 1)]

/-! ### The joint law of the crossing time and the exit point -/

private theorem quarter_ne_zero : unitInterval.quarter ≠ 0 := by
  simp [← unitInterval.coe_ne_zero]

private theorem map_geometricMeasure_singleton (k : ℕ) :
    ((geometricMeasure unitInterval.quarter).map fun j ↦ ((j + 2 : ℕ) : WithTop ℕ))
      {((k + 2 : ℕ) : WithTop ℕ)} = ENNReal.ofReal (1 / 4 * (3 / 4) ^ k) := by
  have hk : (fun j : ℕ ↦ ((j + 2 : ℕ) : WithTop ℕ)) ⁻¹' {((k + 2 : ℕ) : WithTop ℕ)} = {k} := by
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Nat.cast_inj]
    omega
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hk]
  refine (geometricMeasure_singleton quarter_ne_zero k).trans ?_
  norm_num [mul_comm]

private theorem measurable_crossing :
    Measurable fun ω : ℕ → ↥(vertices 1) ↦
      Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0 :=
  measurable_hittingAfter_coord .of_discrete 0

private theorem measurable_exit :
    Measurable fun ω : ℕ → ↥(vertices 1) ↦
      ω ((Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0).untopD 0) := by
  have h : Measurable fun p : (ℕ → ↥(vertices 1)) × ℕ ↦ p.1 p.2 :=
    measurable_from_prod_countable_left fun k ↦ measurable_pi_apply k
  exact h.comp (measurable_id.prodMk
    ((measurable_of_countable (WithTop.untopD 0)).comp measurable_crossing))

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
  have h := uniformOn_apply_finset (s := {cornerVertex 1 1, cornerVertex 1 2}) (t := {z})
  rw [Finset.card_pair hne, Finset.inter_singleton_of_mem (by simpa using hz)] at h
  simpa using h

/-- For the walk on the level-`1` graph started at `p₀`, the probability that the first hit of
`{p₁, p₂}` is at time `k + 2` and at a given one of the two points is `(1/4) (3/4)^k / 2`. -/
theorem markovChainLaw_levelNetwork_one_real_hittingAfter_eq_and_eq {z : ↥(vertices 1)}
    (hz : z = cornerVertex 1 1 ∨ z = cornerVertex 1 2) (k : ℕ) :
    (markovChainLaw (Measure.dirac (cornerVertex 1 0)) (levelNetwork 1).walk).real
        {ω | Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0 = (k + 2 : ℕ) ∧
          ω (k + 2) = z} = 1 / 4 * (3 / 4) ^ k / 2 := by
  rw [← exitProb_coe, coe_cornerVertex, exitProb_succ_corner_zero,
    ← (exitProb_add_exitProb hz k).1]
  ring

private theorem crossing_preimage (d : ℕ) (z : ↥(vertices 1)) :
    (fun ω : ℕ → ↥(vertices 1) ↦
        (Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0,
          ω ((Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0).untopD 0))) ⁻¹'
        ({(d : WithTop ℕ)} ×ˢ {z}) =
      {ω | Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0 = d ∧ ω d = z} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  exact and_congr_right fun h ↦ by rw [h]; rfl

/-- **The level-one crossing.** For the walk on the level-`1` graph started at `p₀`, the time of the
first hit of `{p₁, p₂}` and the point `p₁` or `p₂` that is hit have as joint law the product of the
law of `2 + G`, with `G` geometric of success probability `1/4`, and the uniform law on
`{p₁, p₂}`. -/
theorem map_hittingAfter_prodMk_exit_levelNetwork_one_walk :
    (markovChainLaw (Measure.dirac (cornerVertex 1 0)) (levelNetwork 1).walk).map
        (fun ω ↦ (Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0,
          ω ((Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0).untopD 0))) =
      ((geometricMeasure unitInterval.quarter).map
        fun k ↦ ((k + 2 : ℕ) : WithTop ℕ)).prod
        (uniformOn {cornerVertex 1 1, cornerVertex 1 2}) := by
  have hU := isProbabilityMeasure_uniformOn_exit
  have hm := measurable_crossing.prodMk measurable_exit
  -- Two probability measures are equal as soon as one is bounded by the other. The space is
  -- countable, so it is enough to compare them at points, and the right-hand side has all its mass
  -- at the points `(k + 2, z)` with `z = p₁` or `z = p₂`.
  refine (Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff.2 fun s _ ↦ ?_)).symm
  rw [← Measure.tsum_indicator_apply_singleton _ s .of_discrete,
    ← Measure.tsum_indicator_apply_singleton _ s .of_discrete]
  refine tsum_le_tsum fun p ↦ Set.indicator_le_indicator ?_
  obtain ⟨t, z⟩ := p
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  by_cases hz : z = cornerVertex 1 1 ∨ z = cornerVertex 1 2
  · by_cases ht : ∃ k : ℕ, ((k + 2 : ℕ) : WithTop ℕ) = t
    · obtain ⟨k, rfl⟩ := ht
      rw [map_geometricMeasure_singleton, uniformOn_exit_singleton hz,
        Measure.map_apply hm .of_discrete, crossing_preimage, ← ofReal_measureReal,
        markovChainLaw_levelNetwork_one_real_hittingAfter_eq_and_eq hz k,
        ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, ← div_eq_mul_inv]
    · have h0 : (fun k : ℕ ↦ ((k + 2 : ℕ) : WithTop ℕ)) ⁻¹' {t} = ∅ :=
        Set.eq_empty_of_forall_notMem fun k hk ↦ ht ⟨k, hk⟩
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton t), h0,
        measure_empty, zero_mul]
      exact zero_le
  · rw [(uniformOn_eq_zero_iff (Set.toFinite _)).2 (by simpa using hz), mul_zero]
    exact zero_le

/-- **The law of the level-one crossing time.** For the walk on the level-`1` graph started at
`p₀`, the time of the first hit of `{p₁, p₂}` has the law of `2 + G`, with `G` geometric of success
probability `1/4`; in particular it is finite almost surely. -/
theorem map_hittingAfter_levelNetwork_one_walk :
    (markovChainLaw (Measure.dirac (cornerVertex 1 0)) (levelNetwork 1).walk).map
        (fun ω ↦ Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0) =
      (geometricMeasure unitInterval.quarter).map
        fun k ↦ ((k + 2 : ℕ) : WithTop ℕ) := by
  have hU := isProbabilityMeasure_uniformOn_exit
  have h := congrArg Measure.fst map_hittingAfter_prodMk_exit_levelNetwork_one_walk
  rwa [Measure.fst_map_prodMk measurable_crossing measurable_exit, Measure.fst_prod] at h

/-- For the walk on the level-`1` graph started at `p₀`, the probability that the first hit of
`{p₁, p₂}` is at time `k + 2` is `(1/4) (3/4)^k`. -/
theorem markovChainLaw_levelNetwork_one_real_hittingAfter_eq_add_two (k : ℕ) :
    (markovChainLaw (Measure.dirac (cornerVertex 1 0)) (levelNetwork 1).walk).real
      {ω | Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0 = (k + 2 : ℕ)} =
        1 / 4 * (3 / 4) ^ k := by
  have h := map_geometricMeasure_singleton k
  rw [← map_hittingAfter_levelNetwork_one_walk,
    Measure.map_apply measurable_crossing .of_discrete] at h
  exact (congrArg ENNReal.toReal h).trans (ENNReal.toReal_ofReal (by positivity))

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
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_crossing.aemeasurable
    measurable_exit.aemeasurable, map_hittingAfter_levelNetwork_one_walk,
    map_exit_levelNetwork_one_walk, map_hittingAfter_prodMk_exit_levelNetwork_one_walk]

/-! ### Mean and variance of the crossing time -/

private theorem cast_untopD_add_two :
    (fun k : ℕ ↦ ((((k + 2 : ℕ) : WithTop ℕ).untopD 0 : ℕ) : ℝ)) = fun k : ℕ ↦ (k : ℝ) + 2 :=
  funext fun k ↦ Nat.cast_add k 2

/-- The mean of the time in which the walk on the level-`1` graph started at `p₀` first hits
`{p₁, p₂}` is `5`. -/
theorem integral_hittingAfter_levelNetwork_one_walk :
    ∫ ω, (((Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0).untopD 0 : ℕ) : ℝ)
      ∂markovChainLaw (Measure.dirac (cornerVertex 1 0)) (levelNetwork 1).walk = 5 := by
  have hf : Measurable fun t : WithTop ℕ ↦ ((t.untopD 0 : ℕ) : ℝ) := measurable_of_countable _
  have h := integral_id_map_cast_geometricMeasure (p := unitInterval.quarter)
  rw [integral_map (measurable_of_countable _).aemeasurable (by fun_prop)] at h
  rw [← integral_map (f := fun t : WithTop ℕ ↦ ((t.untopD 0 : ℕ) : ℝ))
    measurable_crossing.aemeasurable hf.aestronglyMeasurable,
    map_hittingAfter_levelNetwork_one_walk,
    integral_map (measurable_of_countable _).aemeasurable hf.aestronglyMeasurable,
    cast_untopD_add_two, integral_add integrable_cast_geometricMeasure (integrable_const _)]
  refine (congrArg (· + _) h).trans ?_
  norm_num

/-- The variance of the time in which the walk on the level-`1` graph started at `p₀` first hits
`{p₁, p₂}` is `12`. -/
theorem variance_hittingAfter_levelNetwork_one_walk :
    Var[fun ω ↦
        (((Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0).untopD 0 : ℕ) : ℝ);
      markovChainLaw (Measure.dirac (cornerVertex 1 0)) (levelNetwork 1).walk] = 12 := by
  have hf : Measurable fun t : WithTop ℕ ↦ ((t.untopD 0 : ℕ) : ℝ) := measurable_of_countable _
  have h := variance_map (μ := markovChainLaw (Measure.dirac (cornerVertex 1 0))
    (levelNetwork 1).walk) hf.aemeasurable measurable_crossing.aemeasurable
  rw [Function.comp_def] at h
  rw [← h, map_hittingAfter_levelNetwork_one_walk,
    variance_map hf.aemeasurable (measurable_of_countable _).aemeasurable, Function.comp_def,
    cast_untopD_add_two, variance_add_const (measurable_of_countable _).aestronglyMeasurable,
    variance_natCast_geometricMeasure]
  norm_num

end TauCeti.SierpinskiGasket
