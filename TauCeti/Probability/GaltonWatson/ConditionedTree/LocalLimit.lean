/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.ConditionedTree.Basic
public import TauCeti.Probability.GaltonWatson.KestenTree.Basic
public import TauCeti.Combinatorics.Tree.Plane.WeakConvergence
import TauCeti.Probability.GaltonWatson.CylinderFormula
import TauCeti.Probability.GaltonWatson.OffspringSum.Conditioning
import TauCeti.Probability.GaltonWatson.Extinction

/-!
# The local limit of size-conditioned critical BGW trees

For any critical offspring law other than the point mass at one, the Bienaymé–Galton–Watson
tree conditioned on its number of vertices converges locally to Kesten's tree. The sizes tend to
infinity through the class `1` modulo the offspring span. No variance assumption is needed.

The cylinder formula expresses a truncation probability in terms of the first conditioned
offspring numbers. These converge jointly to independent offspring numbers, so the limiting
cylinder mass is the BGW cylinder mass multiplied by the number of vertices in its last
generation. This is precisely the size-biasing formula for Kesten's tree.

`MeasureTheory.Measure.tendsto_integral_sizeConditionedLaw` states the result on finite plane
trees, tested by bounded continuous functions of their locally finite realizations.
`MeasureTheory.Measure.tendsto_integral_cond_vertexCount` states it directly for the BGW law
conditioned on its vertex count. Initial sizes of probability zero do not affect either limit.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1, Theorem 7.1 (i) and §15, pp. 67–69.
* R. Abraham and J.-F. Delmas, *An introduction to Bienaymé–Galton–Watson trees and their local
  limits*, arXiv:1506.05571v3, Corollary 3.21, p. 23.
* I. Kortchemski, *random-trees-lean* v1.0.1, Apache-2.0: the earlier formalization proves the
  truncation limit under finite variance
  (`BGW.Spine.tendsto_cond_sizeEvent_truncate_of_finiteVariance`) and in a stable domain of
  attraction (`BGW.Spine.tendsto_cond_sizeEvent_truncate_of_stableDomain`).
  The argument here uses the conditioned-offspring limit and assumes only criticality.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology BoundedContinuousFunction

namespace MeasureTheory.Measure

/-- **The local limit on truncation cylinders** (Janson, §15). For a critical offspring law
other than the point mass at one, the truncation of the tree conditioned on a large admissible
size converges in law to the same truncation of Kesten's tree. -/
theorem tendsto_sizeConditionedLaw_truncate_kestenLaw (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) (h : ℕ) (t : PlaneTree Unit) :
    Tendsto (fun j : ℕ ↦ ν.sizeConditionedLaw (ν.offspringSpan * j + 1)
        {s | s.toLocallyFinite.truncate h = t}) atTop
      (𝓝 (kestenLaw ν {T : LocallyFiniteTree | T.truncate h = t})) := by
  by_cases ht : t.height ≤ h
  swap
  · have hempty : {T : LocallyFiniteTree | T.truncate h = t} = ∅ := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro heq
      exact ht (heq ▸ LocallyFiniteTree.height_truncate_le h T)
    have hempty' : {s : PlaneTree Unit | s.toLocallyFinite.truncate h = t} = ∅ := by
      simpa only [Set.preimage_ofPred_eq, Set.preimage_empty] using
        congrArg (fun A ↦ PlaneTree.toLocallyFinite ⁻¹' A) hempty
    simp only [hempty, hempty', measure_empty]
    exact tendsto_const_nhds
  let w := t.degreesDepthLT h
  have hprefix := tendsto_cond_offspring_prefix ν hcrit h1 (fun i : Fin w.length ↦ w[(i : ℕ)])
  have hc : Tendsto (fun j : ℕ ↦ (infinitePi fun _ : ℕ ↦ ν)[|{x : ℕ → ℕ |
      ∑ i ∈ Finset.range (ν.offspringSpan * j + 1), x i + 1 = ν.offspringSpan * j + 1}]
        (PiNat.wordCylinder w)) atTop (𝓝 ((w.map fun k ↦ ν {k}).prod)) := by
    rw [← PiNat.wordCylinder_ofFn, List.ofFn_getElem] at hprefix
    have hprod : (∏ i : Fin w.length, ν {w[(i : ℕ)]}) =
        (w.map fun k ↦ ν {k}).prod := by
      rw [← List.prod_ofFn]
      exact congrArg List.prod (List.ofFn_getElem_eq_map w (fun k ↦ ν {k}))
    rwa [hprod] at hprefix
  have hlim := tendsto_sizeConditionedLaw_truncate ν ht
    (tendsto_offspringSpan_mul_add_one (ν := ν) (by simp [hcrit])) hc
  rw [kestenLaw_truncate (by simp [hcrit]) (by simp [hcrit]), hcrit, one_pow, div_one,
    bgwLaw_truncate ν ht]
  simpa only [w, PlaneTree.degreesDepthLT_def, List.map_map, Function.comp_def] using hlim

/-- **The local limit of the BGW law conditioned on its size** (Abraham–Delmas, Corollary 3.21;
Janson, Theorem 7.1). For a critical offspring law other than the point mass at one, conditioning
the tree to have `d * j + 1` vertices gives Kesten's tree in the limit as `j → ∞`, where `d` is
the offspring span. No moment beyond the mean is assumed. For a measure `ν` that is not a
probability law, both tree laws are zero and the statement holds through these junk values. -/
theorem tendsto_integral_cond_vertexCount (ν : Measure ℕ)
    (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun j : ℕ ↦ ∫ T, g T ∂(bgwLaw ν)[|{T : LocallyFiniteTree |
        T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)}]) atTop
      (𝓝 (∫ T, g T ∂kestenLaw ν)) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp only [bgwLaw_of_not_isProbabilityMeasure hν,
      kestenLaw_of_not_isProbabilityMeasure hν, ProbabilityTheory.cond, restrict_zero, smul_zero,
      integral_zero_measure]
    exact tendsto_const_nhds
  have hpos := eventually_bgwLaw_vertexCount_ne_zero
    (apply_singleton_zero_ne_zero_of_offspringMean_le_one hcrit.le h1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hpos
  -- Discard the finitely many admissible sizes whose conditioning events might be null.
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  let μ (j : ℕ) := (bgwLaw ν)[|{T : LocallyFiniteTree |
    T.vertexCount = (ν.offspringSpan * (j + N) + 1 : ℕ)}]
  have (j : ℕ) : IsProbabilityMeasure (μ j) := cond_isProbabilityMeasure (hN _ (by omega))
  apply (tendsto_integral_iff_truncate μ (kestenLaw ν)).2 _ g
  intro h t
  have hlim := (tendsto_sizeConditionedLaw_truncate_kestenLaw ν hcrit h1 h t).comp
    (tendsto_add_atTop_nat N)
  simpa only [μ, ← map_toLocallyFinite_sizeConditionedLaw, Function.comp_def,
    map_apply measurable_from_top (LocallyFiniteTree.measurableSet_setOf_truncate_eq h t),
    Set.preimage_ofPred_eq] using hlim

/-- **The local limit of size-conditioned critical BGW trees** (Janson, Theorem 7.1 (i)).
Transported to locally finite trees, the size-conditioned laws converge weakly to Kesten's tree
along sizes congruent to one modulo the offspring span. Only the mean is assumed finite. -/
theorem tendsto_integral_sizeConditionedLaw (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun j : ℕ ↦ ∫ t, g t.toLocallyFinite
        ∂ν.sizeConditionedLaw (ν.offspringSpan * j + 1)) atTop
      (𝓝 (∫ T, g T ∂kestenLaw ν)) := by
  have hlim := tendsto_integral_cond_vertexCount ν hcrit h1 g
  simpa only [← map_toLocallyFinite_sizeConditionedLaw,
    integral_map measurable_from_top.aemeasurable g.continuous.aestronglyMeasurable] using hlim

end MeasureTheory.Measure
