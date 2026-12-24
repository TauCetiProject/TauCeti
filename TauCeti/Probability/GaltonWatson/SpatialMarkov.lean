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
import TauCeti.Combinatorics.Tree.Plane.SimplyGenerated.Graft
import TauCeti.Probability.GaltonWatson.OffspringSum.Conditioning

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
probability that Kesten's tree associated with `ν` lies in `𝕋(t, x)`. These probabilities, together
with those of the single finite trees, determine convergence in distribution to Kesten's tree.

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

## References

* R. Abraham, J.-F. Delmas, *An introduction to Bienaymé–Galton–Watson trees and their
  local limits*, arXiv:1506.05571v3, §3.1.2, (23)–(25), pp. 15–16, for the events `𝕋(t, x)`, and
  the proof of Theorem 3.7, p. 20, where the limit is deduced from the ratios of the probabilities
  of the conditioning events. The proof here uses conditioned offspring numbers instead.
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
      rw [PiNat.mem_wordCylinder_iff] at hyd
      have hpath (k : ℕ) (hk : k ≤ n) : (t.degreesOffSubtree x).lukasiewiczPath k =
          (∑ i ∈ Finset.range k, y i : ℕ) - k := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.lukasiewiczPath_succ (hk.trans hn), ih (by omega), Finset.sum_range_succ,
            hyd k (hk.trans hn)]
          push_cast
          ring
      have := lukasiewiczPath_degreesOffSubtree_nonneg hx n
      rw [hpath n le_rfl] at this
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
  have hmeas : MeasurableSet (t.toLocallyFinite.graftSet x) :=
    (LocallyFiniteTree.isClopen_graftSet
      (t.isFinite_toLocallyFinite.finite_setOf_isVertex_not_prefix x)).isOpen.measurableSet
  rw [← map_toLocallyFinite_sizeConditionedLaw, map_apply measurable_from_top hmeas,
    preimage_toLocallyFinite_graftSet]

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

end MeasureTheory.Measure
