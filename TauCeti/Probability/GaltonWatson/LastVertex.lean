/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.HeightFunction
public import TauCeti.Probability.GaltonWatson.ConditionedTree
import TauCeti.Combinatorics.Tree.Plane.LastVertex
import TauCeti.Probability.GaltonWatson.Extinction
import TauCeti.Probability.GaltonWatson.KestenTree.Child
import TauCeti.Probability.GaltonWatson.SizeConditionedLimit

/-!
# The depth of the last vertex of a large size-conditioned tree

Let `ν` be an offspring law of mean one other than the point mass at `1`, and let `d` be its span.
Let `T_n` be the Bienaymé–Galton–Watson (BGW) tree of `ν` conditioned to have `n` vertices, and let
`H_0, …, H_{n - 1}` be the depths of its vertices in depth-first order. As `n → ∞` along `n ≡ 1`
modulo `d`, the only sizes that can have positive probability, the depth `H_{n - 1}` of the last
vertex converges in distribution, without any scaling and without any moment assumption beyond the
mean: with `p = ν {0}`,
`P(H_{n - 1} ≥ m) → (1 - p) ^ m + m p (1 - p) ^ (m - 1)`.
The limit is one less than the time of the second success in independent trials of success
probability `p`.

The last vertex is the end of the rightmost branch. The law of `T_n` is invariant under taking the
mirror image, so `H_{n - 1}` has the law of the length of the leftmost branch. This is a local
functional of the tree, and `T_n` converges to Kesten's tree for the local topology, so the limit is
the probability that the leftmost branch of Kesten's tree has length at least `m`.

In particular `H_{n - 1} / c_n → 0` in probability whenever `c_n → ∞`, for instance for
`c_n = √n`. So the scaling limit of the height function is the same for the usual convention
`H_n = 0` and for the convention `H_n = H_{n - 1}`: by
`TauCeti.PlaneTree.dist_interpolate_heights_heightFunction`, the two interpolated height functions
are at uniform distance `H_{n - 1}`. This says nothing about other values of `H_n`.

## Main statements

* `MeasureTheory.Measure.tendsto_sizeConditionedLaw_le_heights_getD_size_sub_one`: the limit law of
  `H_{n - 1}`.
* `MeasureTheory.Measure.tendsto_sizeConditionedLaw_le_heights_getD_size_sub_one_nhds_zero`: the
  depth `H_{n - 1}` is negligible with respect to every scale that tends to infinity.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), 245–311, §1.6, p. 265,
  for the height function of the conditioned tree and the convention `H_n = 0`.
-/

public section

open Filter MeasureTheory TauCeti TauCeti.LocallyFiniteTree
open scoped ENNReal Topology

namespace MeasureTheory.Measure

/-- **The depth of the last vertex of a large size-conditioned tree.** Let `ν` be an offspring law
of mean one other than the point mass at `1`, of span `d`. The last vertex in depth-first order of
the BGW tree conditioned to have `n` vertices has depth at least `m` with probability tending to
`(1 - p) ^ m + m p (1 - p) ^ (m - 1)`, where `p = ν {0}`, as `n → ∞` along `n ≡ 1` modulo `d`. For
the point mass at `1` every conditioned law is `0`, so the statement fails. -/
theorem tendsto_sizeConditionedLaw_le_heights_getD_size_sub_one (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) (m : ℕ) :
    Tendsto (fun j : ℕ ↦ ν.sizeConditionedLaw (ν.offspringSpan * j + 1)
      {t | m ≤ t.heights.getD (t.size - 1) 0}) atTop
      (𝓝 (ν {0}ᶜ ^ m + m * ν {0} * ν {0}ᶜ ^ (m - 1))) := by
  have hmirror (n : ℕ) : ν.sizeConditionedLaw n {t | m ≤ t.heights.getD (t.size - 1) 0} =
      ν.sizeConditionedLaw n (PlaneTree.toLocallyFinite ⁻¹'
        {T | T.IsVertex (List.replicate m 1)}) := by
    conv_rhs => rw [← map_mirror_sizeConditionedLaw, map_apply measurable_from_top .of_discrete]
    simp only [PlaneTree.le_heights_getD_size_sub_one_iff, Set.preimage_ofPred_eq,
      PlaneTree.isVertex_toLocallyFinite]
  have hzero : 1 - ν {0}ᶜ = ν {0} := by
    rw [← prob_compl_eq_one_sub (measurableSet_singleton 0).compl, compl_compl]
  have hkesten := kestenLaw_setOf_isVertex_replicate_one ν (by simp [hcrit]) (by simp [hcrit]) m
  simp only [hcrit, hzero, one_pow, Finset.sum_const, Finset.card_range, nsmul_one, div_one]
    at hkesten
  simp only [hmirror]
  convert tendsto_sizeConditionedLaw_preimage_toLocallyFinite ν hcrit h1
    (List.isClopen_setOf_isVertex (List.replicate m 1)) using 2
  rw [hkesten]
  ring

/-- **The last vertex is close to the root.** Let `ν` be an offspring law of mean one, of span
`d`. For every sequence `c` that tends to infinity, the last vertex in depth-first order of the BGW
tree conditioned to have `n = d j + 1` vertices has depth at least `c j` with probability tending to
`0`. No second moment is assumed. For the point mass at `1` every conditioned law is `0`, so the
statement is trivial. The hypothesis on the mean cannot be dropped: for `ν = ½ δ₀ + ½ δ₁` the
conditioned tree is the path, whose last vertex has depth `n - 1`. -/
theorem tendsto_sizeConditionedLaw_le_heights_getD_size_sub_one_nhds_zero (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hcrit : ν.offspringMean = 1) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) :
    Tendsto (fun j : ℕ ↦ ν.sizeConditionedLaw (ν.offspringSpan * j + 1)
      {t | c j ≤ t.heights.getD (t.size - 1) 0}) atTop (𝓝 0) := by
  by_cases h1 : ν {1} = 1
  · -- Then `ν` is the point mass at `1`, and every conditioned law is zero.
    have h0 : ν {0} = 0 :=
      measure_mono_null (by simp) ((prob_compl_eq_zero_iff (measurableSet_singleton 1)).2 h1)
    simp [sizeConditionedLaw_eq_zero_of_apply_singleton_zero_eq_zero h0]
  have hq : ν {0}ᶜ < 1 := by
    refine lt_of_le_of_ne prob_le_one fun h ↦ ?_
    exact apply_singleton_zero_ne_zero_of_offspringMean_le_one hcrit.le h1
      ((prob_compl_eq_one_iff (measurableSet_singleton 0)).1 h)
  -- The limit law has no mass at infinity.
  have hlim : Tendsto (fun m : ℕ ↦ ν {0}ᶜ ^ m + m * ν {0} * ν {0}ᶜ ^ (m - 1)) atTop (𝓝 0) := by
    have hqt : ν {0}ᶜ ≠ ∞ := measure_ne_top _ _
    have hr : (ν {0}ᶜ).toReal < 1 := by simpa using (ENNReal.toReal_lt_toReal hqt (by simp)).2 hq
    rw [← tendsto_add_atTop_iff_nat 1, ← ENNReal.tendsto_toReal_iff (by finiteness) (by simp)]
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg hr
    have hmul := tendsto_self_mul_const_pow_of_lt_one ENNReal.toReal_nonneg hr
    have h := ((hpow.const_mul ((ν {0}ᶜ).toReal + (ν {0}).toReal)).add
      (hmul.const_mul (ν {0}).toReal))
    simp only [mul_zero, add_zero] at h
    refine h.congr fun m ↦ ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, Nat.add_sub_cancel]
    push_cast
    ring
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := (hlim.eventually_lt_const hε).exists
  have hlaw := tendsto_sizeConditionedLaw_le_heights_getD_size_sub_one ν hcrit h1 m
  filter_upwards [hlaw.eventually_lt_const hm, hc.eventually_ge_atTop (m : ℝ)] with j hj hcj
  refine (measure_mono fun t ht ↦ ?_).trans hj.le
  exact_mod_cast hcj.trans ht

end MeasureTheory.Measure
