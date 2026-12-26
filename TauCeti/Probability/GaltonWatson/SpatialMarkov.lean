/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Graft
public import TauCeti.Combinatorics.Tree.Plane.OffSubtree
public import TauCeti.Probability.GaltonWatson.ConditionedTree

import TauCeti.Analysis.SpecificLimits.NatCastDivSub
import TauCeti.Combinatorics.Tree.Plane.FirstPassage
import TauCeti.Combinatorics.Tree.Plane.SimplyGenerated.Graft
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.ConditionalProbability.Fiber
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Probability.GaltonWatson.OffspringSum.Conditioning
import TauCeti.Probability.GaltonWatson.SubtreeIndependence

/-!
# The spatial Markov property of size-conditioned Bienaymé–Galton–Watson trees

Let `T_n` be a Bienaymé–Galton–Watson (BGW) tree with offspring law `ν` conditioned to have `n`
vertices. Let `x` be a vertex of a finite plane tree `t`, and let `d` be the word of the numbers of
children of the `ℓ` vertices of `t` that do not extend `x`. This file studies the event that `T_n`
agrees with `t` off the subtree at `x`, that is, that `T_n` is a graft of `t` at `x`.

* Given this event, when it has positive probability, the subtree of `T_n` at `x` is a BGW tree
  conditioned to have `n - ℓ` vertices.
* For `n > ℓ`, the event has probability
  `(n / (n - ℓ)) P(ξ_1 = d_1, …, ξ_ℓ = d_ℓ | ξ_1 + ⋯ + ξ_n = n - 1)`, where `ξ_1, ξ_2, …` are
  independent of law `ν`.
* So when `ν` is critical and is not the point mass at `1`, this probability converges to
  `ν {d_1} ⋯ ν {d_ℓ}` as `n → ∞` along the sizes `n ≡ 1` modulo the span of `ν`. No moment of `ν`
  beyond the mean is assumed.

When `x` is a leaf, these events are the sets `𝕋(t, x)` of Abraham–Delmas, and the limit is the
probability that Kesten's tree associated with `ν` lies in `𝕋(t, x)`
(`MeasureTheory.Measure.kestenLaw_graftSet`, `MeasureTheory.Measure.bgwLaw_graftSet`). These
probabilities, together with those of the single finite trees, determine convergence in distribution
to Kesten's tree (`TauCeti.tendsto_integral_kestenLaw_iff_graftSet`).

## Main results

* `MeasureTheory.Measure.cond_range_graft_sizeConditionedLaw`: **the spatial Markov property**.
* `MeasureTheory.Measure.sizeConditionedLaw_range_graft_eq_bgwLaw_div`: the probability of being a
  graft of `t` at `x`, in terms of the size of the BGW tree without conditioning.
* `MeasureTheory.Measure.mul_sizeConditionedLaw_range_graft_eq` and
  `MeasureTheory.Measure.sizeConditionedLaw_range_graft_eq`: the same probability in terms of
  conditioned offspring numbers, in multiplied and in divided form.
* `MeasureTheory.Measure.tendsto_sizeConditionedLaw_range_graft`: its limit, given the limit of the
  probability that the conditioned offspring numbers start with `d`.
* `MeasureTheory.Measure.tendsto_sizeConditionedLaw_range_graft_of_offspringMean_eq_one`: its limit
  for critical `ν`.
* `MeasureTheory.Measure.cond_vertexCount_bgwLaw_graftSet` and
  `MeasureTheory.Measure.tendsto_cond_vertexCount_bgwLaw_graftSet`: the same probability and limit
  for the BGW tree, as a random locally finite tree, conditioned to have `n` vertices.
* `MeasureTheory.Measure.tendsto_cond_vertexCount_mem_bgwLaw_graftSet`: the limit for the BGW tree
  conditioned to have its number of vertices in a set of sizes that tends to infinity.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Bienaymé–Galton–Watson trees and their
  local limits*, arXiv:1506.05571v3, §3.1.2, (23)–(25), pp. 15–16, for the events `𝕋(t, x)`, and
  the proof of Theorem 3.7, p. 20, where the limit is deduced from the ratios of the probabilities
  of the conditioning events. The proof here uses conditioned offspring numbers instead. Remark
  3.9, p. 19, passes from exact sizes to sizes at least `n` by averaging, as here for sets of sizes.
* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Theorem 10.7, p. 35, for the conditioned numbers, and
  Lemma 14.9, p. 65, for the same formula with the vertices of small depth.
* I. Kortchemski, *random-trees-lean* v1.1.3, module `BGW.Spine.SizeLocalLimitGeneral`, theorem
  `BGW.Spine.tendsto_cond_sizeEvent_truncate_of_stableDomain`: an earlier Lean formalization of the
  limit of size-conditioned BGW trees on truncations, for offspring laws in a stable domain. The
  results here are on sets of grafts, and the proofs are not adapted from it.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace MeasureTheory.Measure

open TauCeti TauCeti.PlaneTree

variable {t : PlaneTree Unit} {x : List ℕ}

/-- **The spatial Markov property of size-conditioned BGW trees.** Let `x` be a vertex of `t`, and
let `ℓ` be the number of vertices of `t` that do not extend `x`. Given that the BGW tree conditioned
to have `ℓ + m` vertices is a graft of `t` at `x`, an event assumed to have positive probability,
the grafted tree is the BGW tree conditioned to have `m` vertices. -/
theorem cond_range_graft_sizeConditionedLaw {ν : Measure ℕ} (hx : x ∈ t.vertices) {m : ℕ}
    (h : ν.sizeConditionedLaw ((t.degreesOffSubtree x).length + m)
      (Set.range (t.graft x)) ≠ 0) :
    (ν.sizeConditionedLaw ((t.degreesOffSubtree x).length + m))[|Set.range (t.graft x)] =
      (ν.sizeConditionedLaw m).map (t.graft x) := by
  rw [sizeConditionedLaw_def] at h
  rw [sizeConditionedLaw_def, sizeConditionedLaw_def, cond_range_graft_simplyGeneratedLaw hx h]

/-- Let `x` be a vertex of `t`, and let `ℓ` be the number of vertices of `t` that do not extend `x`.
The BGW tree conditioned to have `ℓ + m` vertices is a graft of `t` at `x` with probability
`∏ ν {k_u} * P(|T| = m) / P(|T| = ℓ + m)`, over these `ℓ` vertices `u`, where `k_u` is the number of
children of `u` and `|T|` is the number of vertices of the BGW tree without conditioning. Both sides
are zero when `P(|T| = ℓ + m) = 0`. -/
theorem sizeConditionedLaw_range_graft_eq_bgwLaw_div (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hx : x ∈ t.vertices) (m : ℕ) :
    ν.sizeConditionedLaw ((t.degreesOffSubtree x).length + m) (Set.range (t.graft x)) =
      ((t.degreesOffSubtree x).map fun k ↦ ν {k}).prod *
          bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = m} /
        bgwLaw ν {T : LocallyFiniteTree |
          T.vertexCount = ((t.degreesOffSubtree x).length + m : ℕ)} := by
  rw [sizeConditionedLaw_def, simplyGeneratedLaw_range_graft _ hx, bgwLaw_vertexCount,
    bgwLaw_vertexCount]

/-- Let `x` be a vertex of `t`, and let `ℓ` be the number of vertices of `t` that do not extend `x`.
The BGW tree conditioned to have `n ≤ ℓ` vertices is almost surely not a graft of `t` at `x`. -/
theorem sizeConditionedLaw_range_graft_of_le (ν : Measure ℕ) (hx : x ∈ t.vertices) {n : ℕ}
    (hn : n ≤ (t.degreesOffSubtree x).length) :
    ν.sizeConditionedLaw n (Set.range (t.graft x)) = 0 := by
  rw [sizeConditionedLaw_def, simplyGeneratedLaw_range_graft_of_le _ hx hn]

/-- Let `x` be a vertex of `t`, let `d` be the word of the numbers of children of the vertices of
`t` that do not extend `x`, and let `n = d.length + m`. The probability that the BGW tree
conditioned to have `n` vertices is a graft of `t` at `x`, multiplied by `m`, is `n` times the
probability that `n` independent offspring numbers conditioned on adding up to `n - 1` start with
the word `d`. When the conditioning event has probability zero, both sides are zero. -/
theorem mul_sizeConditionedLaw_range_graft_eq (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hx : x ∈ t.vertices) (m : ℕ) :
    (m : ℝ≥0∞) * ν.sizeConditionedLaw ((t.degreesOffSubtree x).length + m)
        (Set.range (t.graft x)) =
      ((t.degreesOffSubtree x).length + m : ℕ) *
        (infinitePi fun _ : ℕ ↦ ν)[|{y : ℕ → ℕ |
          ∑ i ∈ Finset.range ((t.degreesOffSubtree x).length + m), y i + 1 =
            (t.degreesOffSubtree x).length + m}] (PiNat.wordCylinder (t.degreesOffSubtree x)) := by
  -- The word `d` has sum `ℓ`, so the numbers after it have to add up to `m - 1`.
  have hset : {y : ℕ → ℕ | ∑ i ∈ Finset.range m, y i + ((t.degreesOffSubtree x).sum + 1) =
      (t.degreesOffSubtree x).length + m} = {y | ∑ i ∈ Finset.range m, y i + 1 = m} := by
    ext y
    simp only [Set.mem_ofPred_eq, sum_degreesOffSubtree hx]
    omega
  rw [sizeConditionedLaw_def, simplyGeneratedLaw_range_graft _ hx, natCast_mul_cond_wordCylinder,
    hset, ← natCast_mul_partitionFunction_eq_infinitePi, ← mul_div_assoc, mul_left_comm]

/-- The divided form of `MeasureTheory.Measure.mul_sizeConditionedLaw_range_graft_eq`. Let `x` be a
vertex of `t`, and let `ℓ` be the number of vertices of `t` that do not extend `x`. The BGW tree
conditioned to have `n` vertices is a graft of `t` at `x` with probability `n / (n - ℓ)` times the
probability that `n` independent offspring numbers conditioned on adding up to `n - 1` start with
the degrees of these `ℓ` vertices. For `n ≤ ℓ` both probabilities are `0`. -/
theorem sizeConditionedLaw_range_graft_eq (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hx : x ∈ t.vertices) (n : ℕ) :
    ν.sizeConditionedLaw n (Set.range (t.graft x)) =
      n / (n - (t.degreesOffSubtree x).length : ℕ) *
        (infinitePi fun _ : ℕ ↦ ν)[|{y : ℕ → ℕ | ∑ i ∈ Finset.range n, y i + 1 = n}]
          (PiNat.wordCylinder (t.degreesOffSubtree x)) := by
  obtain hn | hn := le_or_gt n (t.degreesOffSubtree x).length
  · -- the first `n` degrees add up to at least `n`
    have hempty : {y : ℕ → ℕ | ∑ i ∈ Finset.range n, y i + 1 = n} ∩
        PiNat.wordCylinder (t.degreesOffSubtree x) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y ⟨hy, hyd⟩ ↦ ?_
      rw [Set.mem_ofPred_eq] at hy
      have := lukasiewiczPath_degreesOffSubtree_nonneg hx n
      rw [lukasiewiczPath_eq_forestWalk hyd hn, forestWalk_eq_sum, Finset.sum_sub_distrib,
        ← Nat.cast_sum] at this
      simp only [Finset.sum_const, Finset.card_range, nsmul_one] at this
      omega
    rw [sizeConditionedLaw_range_graft_of_le ν hx hn,
      cond_apply (measurableSet_eq_fun (by fun_prop) measurable_const), hempty]
    simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [add_assoc, Nat.add_sub_cancel_left, ← ENNReal.mul_div_right_comm,
    ENNReal.eq_div_iff (Nat.cast_ne_zero.2 m.succ_ne_zero) (ENNReal.natCast_ne_top _)]
  exact mul_sizeConditionedLaw_range_graft_eq ν hx (m + 1)

/-- Let `x` be a vertex of `t`. If, along sizes `n i → ∞`, the probability that the offspring
numbers conditioned on adding up to `n i - 1` start with the degrees of the vertices of `t` that do
not extend `x` converges to `c`, then so does the probability that the BGW tree conditioned to have
`n i` vertices is a graft of `t` at `x`. -/
theorem tendsto_sizeConditionedLaw_range_graft {ι : Type*} {l : Filter ι} (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hx : x ∈ t.vertices) {n : ι → ℕ} (hn : Tendsto n l atTop) {c : ℝ≥0∞}
    (hc : Tendsto (fun i ↦ (infinitePi fun _ : ℕ ↦ ν)[|{y : ℕ → ℕ |
      ∑ j ∈ Finset.range (n i), y j + 1 = n i}] (PiNat.wordCylinder (t.degreesOffSubtree x))) l
        (𝓝 c)) :
    Tendsto (fun i ↦ ν.sizeConditionedLaw (n i) (Set.range (t.graft x))) l (𝓝 c) := by
  have hmul := ENNReal.Tendsto.mul ((ENNReal.tendsto_natCast_div_natCast_sub_atTop
    (t.degreesOffSubtree x).length).comp hn) (.inl one_ne_zero) hc (.inr ENNReal.one_ne_top)
  rw [one_mul] at hmul
  exact hmul.congr fun i ↦ (sizeConditionedLaw_range_graft_eq ν hx (n i)).symm

/-- **The local limit on sets of grafts.** Let `ν` be a critical offspring law other than the point
mass at `1`, of span `d`, and let `x` be a vertex of `t`. The probability that the BGW tree
conditioned to have `n` vertices is a graft of `t` at `x` converges to the product of the masses
`ν {k_u}` over the vertices `u` of `t` that do not extend `x`, where `k_u` is the number of children
of `u`, as `n → ∞` along `n ≡ 1` modulo `d`. No moment beyond the mean is assumed. -/
theorem tendsto_sizeConditionedLaw_range_graft_of_offspringMean_eq_one (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1)
    (hx : x ∈ t.vertices) :
    Tendsto (fun j : ℕ ↦ ν.sizeConditionedLaw (ν.offspringSpan * j + 1) (Set.range (t.graft x)))
      atTop (𝓝 ((t.degreesOffSubtree x).map fun k ↦ ν {k}).prod) := by
  have hprefix := tendsto_cond_offspring_prefix ν hcrit h1 (t.degreesOffSubtree x).get
  simp only [← PiNat.wordCylinder_ofFn, List.get_eq_getElem, List.ofFn_getElem,
    Fin.prod_univ_fun_getElem _ fun k ↦ ν {k}] at hprefix
  exact tendsto_sizeConditionedLaw_range_graft ν hx
    (tendsto_offspringSpan_mul_add_one (by simp [hcrit])) hprefix

/-! ### Conditioned random locally finite trees -/

/-- The probability that the BGW tree, conditioned to have `n` vertices, agrees with the finite tree
`t` off the subtree at `x`, in terms of the size-conditioned law on finite plane trees. Both sides
are zero when the BGW tree has `n` vertices with probability zero. The address `x` need not be a
vertex of `t`. -/
theorem cond_vertexCount_bgwLaw_graftSet (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ)
    (t : PlaneTree Unit) (x : List ℕ) :
    (bgwLaw ν)[|{T : LocallyFiniteTree | T.vertexCount = n}] (t.toLocallyFinite.graftSet x) =
      ν.sizeConditionedLaw n (Set.range (t.graft x)) := by
  rw [← map_toLocallyFinite_sizeConditionedLaw, map_apply measurable_from_top
    (LocallyFiniteTree.measurableSet_graftSet _ x), preimage_toLocallyFinite_graftSet]

/-- **The local limit on sets of grafts, for random locally finite trees.** Let `ν` be a critical
offspring law other than the point mass at `1`, of span `d`, and let `x` be a vertex of the finite
tree `t`. The probability that the BGW tree conditioned to have `n` vertices agrees with `t` off the
subtree at `x` converges to the product of the masses `ν {k_u}` over the vertices `u` of `t` that do
not extend `x`, as `n → ∞` along `n ≡ 1` modulo `d`. -/
theorem tendsto_cond_vertexCount_bgwLaw_graftSet (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) (hx : x ∈ t.vertices) :
    Tendsto (fun j : ℕ ↦ (bgwLaw ν)[|{T : LocallyFiniteTree |
      T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)}] (t.toLocallyFinite.graftSet x))
      atTop (𝓝 (∏ u ∈ t.vertices.toFinset with ¬x <+: u, ν {t.degreeAt u})) := by
  simp only [cond_vertexCount_bgwLaw_graftSet]
  rw [← prod_map_degreesOffSubtree fun k ↦ ν {k}]
  exact tendsto_sizeConditionedLaw_range_graft_of_offspringMean_eq_one ν hcrit h1 hx

/-- **The local limit on sets of grafts, for sets of sizes.** Let `ν` be an offspring law of mean
one, let `x` be a vertex of the finite tree `t`, and let `A i` be sets of sizes that tend to
infinity: for every `n`, eventually all elements of `A i` are at least `n`. The probability that the
BGW tree agrees with `t` off the subtree at `x`, conditioned on having its number of vertices in
`A i`, converges to the same probability without conditioning, computed in
`MeasureTheory.Measure.bgwLaw_graftSet`. The conditioning events are assumed to have positive
probability eventually. The point mass at `1` is not excluded: its tree is the ray, and conditioning
does not change its law. -/
theorem tendsto_cond_vertexCount_mem_bgwLaw_graftSet (ν : Measure ℕ)
    (hcrit : ν.offspringMean = 1) {ι : Type*} {l : Filter ι} {A : ι → Set ℕ∞}
    (hA : Tendsto A l (𝓝 ⊤).smallSets)
    (hpos : ∀ᶠ i in l, bgwLaw ν {T : LocallyFiniteTree | T.vertexCount ∈ A i} ≠ 0)
    (hx : x ∈ t.vertices) :
    Tendsto (fun i ↦ (bgwLaw ν)[t.toLocallyFinite.graftSet x |
      {T : LocallyFiniteTree | T.vertexCount ∈ A i}]) l
        (𝓝 (bgwLaw ν (t.toLocallyFinite.graftSet x))) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [bgwLaw_of_not_isProbabilityMeasure hν, ProbabilityTheory.cond_eq_zero_of_meas_eq_zero,
      tendsto_const_nhds]
  have hmeas (S : Set ℕ∞) : MeasurableSet {T : LocallyFiniteTree | T.vertexCount ∈ S} :=
    LocallyFiniteTree.measurable_vertexCount .of_discrete
  by_cases h1 : ν {1} = 1
  · -- The tree is deterministic, so it satisfies every condition of positive probability.
    refine tendsto_const_nhds.congr' (hpos.mono fun i hi ↦ ?_)
    rw [eq_dirac_of_measure_singleton_eq_one h1, bgwLaw_dirac] at hi ⊢
    have hmem := (mem_ae_iff_prob_eq_one (hmeas (A i))).2
      (dirac_apply_eq_zero_or_one.resolve_left hi)
    simp only [cond_congr_ae (eventuallyEqSet_univ.2 hmem), cond_univ]
  -- The limit along the sizes `d * j + 1` is a limit along all sizes of positive probability.
  have hsize : Tendsto (fun n : ℕ∞ ↦ (bgwLaw ν)[t.toLocallyFinite.graftSet x |
      {T : LocallyFiniteTree | T.vertexCount = n}])
      (𝓝 ⊤ ⊓ 𝓟 {n | bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = n} ≠ 0})
        (𝓝 (bgwLaw ν (t.toLocallyFinite.graftSet x))) := by
    rw [bgwLaw_graftSet]
    exact Tendsto.mono_left
      (tendsto_map'_iff.2 (tendsto_cond_vertexCount_bgwLaw_graftSet ν hcrit h1 hx))
      (nhds_top_inf_principal_bgwLaw_vertexCount_ne_zero_le_map
        ((ae_isFinite_bgwLaw_iff ν).2 ⟨hcrit.le, h1⟩))
  -- The probability given a set of sizes is an average over these sizes. The events in `hsize` and
  -- in the goal are, by definition, preimages of `{n}` and `A i` under `vertexCount`.
  exact hsize.cond_preimage (f := LocallyFiniteTree.vertexCount)
    (.of_forall fun n ↦ (hmeas {n}).nullMeasurableSet) hA hpos
    (.of_forall fun i ↦ measure_ne_top _ _)

end MeasureTheory.Measure
