/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.JansonStefanssonWeight
public import TauCeti.Probability.GaltonWatson.ConditionedTree

import TauCeti.Analysis.Analytic.ENNRealSeries
import TauCeti.Probability.GaltonWatson.TiltedLaw.TotalWeight

/-!
# The offspring law of the Janson–Stefánsson tree of a Boltzmann map

Let `q : ℕ → ℝ≥0∞` be face weights for bipartite planar maps, let `w` be the weights
`TauCeti.CombinatorialMap.jsWeight q`, that is `w_0 = 1` and `w_k = C(2k - 1, k - 1) q_k` for
`k ≥ 1`, and let `Z` be the total weight of all plane trees for the weights `w`. Draw a rooted
pointed bipartite map with `n` edges with probability proportional to the product of the weights of
its faces, when the total weight of these maps is nonzero and finite. The plane tree that codes it
is the simply generated tree of `w` with `n + 1` vertices. This file shows that, when `Z` is finite,
the simply generated trees of `w` are the size-conditioned Bienaymé–Galton–Watson (BGW) trees with
the offspring law `p_0 = 1 / Z` and `p_k = w_k Z^(k-1)` for `k ≥ 1`. The statements are about trees
only, and the correspondence with maps does not enter them.

## Main definitions

* `TauCeti.CombinatorialMap.jsOffspringLaw q`: the law `p`. It is the zero measure when `Z = ∞`.

## Main results

* `TauCeti.CombinatorialMap.isProbabilityMeasure_jsOffspringLaw_iff`: `p` is a probability measure
  exactly when `q` is admissible.
* `TauCeti.CombinatorialMap.bgwLaw_jsOffspringLaw_singleton`: the BGW tree with offspring law `p` is
  the finite tree `t` with probability `w(t) / Z`.
* `TauCeti.CombinatorialMap.ae_isFinite_bgwLaw_jsOffspringLaw`: this tree is almost surely finite.
* `TauCeti.CombinatorialMap.offspringMean_jsOffspringLaw_le_one`: `p` has mean at most one.
* `TauCeti.CombinatorialMap.offspringMean_jsOffspringLaw_eq_one_iff`: the mean is one exactly when
  `Z² f'(Z) = 1`, where `f(z) = ∑ C(2k + 1, k) q_{k+1} z^k`.
* `TauCeti.CombinatorialMap.eq_jsPartition_iff_sq_mul_le_one`: among the solutions in `[0, ∞]` of
  `f(z) + z⁻¹ = 1`, the total weight `Z` is the one with `z² f'(z) ≤ 1`.
* `TauCeti.CombinatorialMap.IsAdmissible.sizeConditionedLaw_jsOffspringLaw`: the size-conditioned
  laws of `p` are the simply generated laws of `w`.

## References

* J.-F. Marckert, G. Miermont, *Invariance principles for random bipartite planar maps*, Ann.
  Probab. 35 (2007), 1642–1705, Proposition 1 and Definition 1.
* S. Janson, S. Ö. Stefánsson, *Scaling limits of random planar maps with a unique large face*, Ann.
  Probab. 43 (2015), 1045–1081, (3.1) and Appendix, (A.8)–(A.13) and Remark A.1.
* C. Marzouk, *On scaling limits of planar maps with stable face-degrees*, ALEA Lat. Am. J. Probab.
  Math. Stat. 15 (2018), 1089–1122, (2).
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti.PlaneTree TauCeti.Probability
open scoped ENNReal

namespace TauCeti.CombinatorialMap

variable {q : ℕ → ℝ≥0∞}

/-- The offspring law of the Janson–Stefánsson tree for the face weights `q`: the tilted law of the
weights `jsWeight q` at their total weight `Z = jsPartition q`. Its mass at `k` is
`jsWeight q k * Z ^ k / Z`, and it is the zero measure when `Z = ∞`. -/
noncomputable def jsOffspringLaw (q : ℕ → ℝ≥0∞) : Measure ℕ :=
  tiltedLaw (jsWeight q) (jsPartition q)

/-- The offspring law is the tilted law of `jsWeight q` at the total weight `jsPartition q`. -/
theorem jsOffspringLaw_def (q : ℕ → ℝ≥0∞) :
    jsOffspringLaw q = tiltedLaw (jsWeight q) (jsPartition q) := (rfl)

/-- The mass of the offspring law at `k`. -/
@[simp]
theorem jsOffspringLaw_singleton (q : ℕ → ℝ≥0∞) (k : ℕ) :
    jsOffspringLaw q {k} = jsWeight q k * jsPartition q ^ k / jsPartition q := by
  rw [jsOffspringLaw_def, tiltedLaw_singleton, tsum_mul_totalWeight_pow]

/-- The offspring law has mass `1 / Z` at `0` (Janson–Stefánsson, (A.8)). -/
theorem jsOffspringLaw_singleton_zero (q : ℕ → ℝ≥0∞) :
    jsOffspringLaw q {0} = (jsPartition q)⁻¹ := by
  simp

/-- For admissible face weights, the offspring law has mass `C(2k + 1, k) q_{k+1} Z^k` at `k + 1`
(Janson–Stefánsson, (A.8)). -/
theorem IsAdmissible.jsOffspringLaw_singleton_succ (hq : IsAdmissible q) (k : ℕ) :
    jsOffspringLaw q {k + 1} = (2 * k + 1).choose k * q (k + 1) * jsPartition q ^ k := by
  rw [jsOffspringLaw_singleton, jsWeight_succ, pow_succ, ← mul_assoc,
    ENNReal.mul_div_cancel_right (jsPartition_ne_zero q) (isAdmissible_iff.1 hq)]

/-- The offspring law is a probability measure exactly when the face weights are admissible
(Janson–Stefánsson, (A.9)). -/
theorem isProbabilityMeasure_jsOffspringLaw_iff :
    IsProbabilityMeasure (jsOffspringLaw q) ↔ IsAdmissible q := by
  rw [jsOffspringLaw_def, isProbabilityMeasure_tiltedLaw_iff, tsum_mul_totalWeight_pow,
    isAdmissible_iff, and_iff_right (jsPartition_ne_zero q)]

/-- An individual has no child with probability less than one exactly when some face degree `2k`
with `k ≥ 1` has nonzero weight. -/
theorem jsOffspringLaw_singleton_zero_lt_one_iff :
    jsOffspringLaw q {0} < 1 ↔ ∃ k ≠ 0, q k ≠ 0 := by
  rw [jsOffspringLaw_singleton_zero, ENNReal.inv_lt_one, one_lt_jsPartition_iff]

/-- The BGW tree with offspring law `jsOffspringLaw q` is the finite tree `t` with probability
`w(t) / Z`, where `w(t)` is the product weight of `t` for the weights `jsWeight q`
(Janson–Stefánsson, (A.10)). When `q` is not admissible, both sides are zero. -/
theorem bgwLaw_jsOffspringLaw_singleton (q : ℕ → ℝ≥0∞) (t : PlaneTree Unit) :
    bgwLaw (jsOffspringLaw q) {t.toLocallyFinite} = t.weight (jsWeight q) / jsPartition q := by
  rw [jsOffspringLaw_def, bgwLaw_tiltedLaw_singleton (tsum_mul_totalWeight_pow _)]

/-- The BGW tree with offspring law `jsOffspringLaw q` is almost surely finite. When `q` is not
admissible, its law is the zero measure and the statement is empty. -/
theorem ae_isFinite_bgwLaw_jsOffspringLaw (q : ℕ → ℝ≥0∞) :
    ∀ᵐ T ∂bgwLaw (jsOffspringLaw q), T.IsFinite := by
  rw [jsOffspringLaw_def]
  exact ae_isFinite_bgwLaw_tiltedLaw_totalWeight _

/-- The offspring law has mean at most one. When `q` is not admissible, it is the zero measure. -/
theorem offspringMean_jsOffspringLaw_le_one (q : ℕ → ℝ≥0∞) :
    (jsOffspringLaw q).offspringMean ≤ 1 := by
  rw [jsOffspringLaw_def]
  exact offspringMean_tiltedLaw_totalWeight_le_one _

/-- **The criterion for criticality.** The offspring law has mean one exactly when `Z² f'(Z) = 1`,
where `f'(z) = ∑ (k + 1) C(2k + 3, k + 1) q_{k+2} z^k` is the derivative of
`f(z) = ∑ C(2k + 1, k) q_{k+1} z^k` (Janson–Stefánsson, (A.13)). Both conditions fail when `q` is
not admissible. -/
theorem offspringMean_jsOffspringLaw_eq_one_iff :
    (jsOffspringLaw q).offspringMean = 1 ↔
      jsPartition q ^ 2 *
        ∑' k : ℕ, (k + 1) * ((2 * k + 3).choose (k + 1) * q (k + 2)) * jsPartition q ^ k = 1 := by
  by_cases hq : jsPartition q = ∞
  · have hmean : (jsOffspringLaw q).offspringMean = 0 := by
      rw [jsOffspringLaw_def, hq, offspringMean_tiltedLaw_top]
    rw [hmean, hq, ENNReal.top_pow two_ne_zero, ENNReal.top_mul']
    split_ifs <;> simp
  · have hZ := tsum_mul_totalWeight_pow (jsWeight q)
    simpa only [jsOffspringLaw_def, jsWeight_add_two, jsWeight_zero] using
      offspringMean_tiltedLaw_eq_one_iff (hZ.trans_ne (jsPartition_ne_zero q)) (hZ.trans_ne hq)

/-- **The total weight among the solutions.** Let `f(z) = ∑ C(2k + 1, k) q_{k+1} z^k`, with
derivative `f'(z) = ∑ (k + 1) C(2k + 3, k + 1) q_{k+2} z^k`. A solution `z` in `[0, ∞]` of
`f(z) + z⁻¹ = 1` is the total weight `Z` exactly when `z² f'(z) ≤ 1` (Marckert–Miermont,
Proposition 1). -/
theorem eq_jsPartition_iff_sq_mul_le_one {z : ℝ≥0∞}
    (hz : ∑' k, (2 * k + 1).choose k * q (k + 1) * z ^ k + z⁻¹ = 1) :
    z = jsPartition q ↔
      z ^ 2 * ∑' k : ℕ, (k + 1) * ((2 * k + 3).choose (k + 1) * q (k + 2)) * z ^ k ≤ 1 := by
  rcases eq_or_ne z ∞ with rfl | hz'
  · -- Here `f(∞) = 1`. So `f` is the constant `q 1 = 1`, and both sides hold.
    have hq (k : ℕ) : q (k + 2) = 0 := by
      have h := (le_tsum (fun k ↦ (2 * k + 1).choose k * q (k + 1) * (∞ : ℝ≥0∞) ^ k) (k + 1)).trans
        (le_self_add.trans hz.le)
      contrapose! h
      have hchoose : ((2 * (k + 1) + 1).choose (k + 1) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.choose_ne_zero_iff.2 (by lia))
      simp [ENNReal.mul_top (mul_ne_zero hchoose h)]
    have h1 : q 1 = 1 := by
      rw [ENNReal.tsum_mul_pow_eq_zero_add] at hz
      simpa [hq] using hz
    rw [jsPartition, totalWeight_eq_top_of_one_le_apply_one (by simp) (by simp [h1])]
    simp [hq]
  rw [← tsum_jsWeight_mul_pow_eq_self_iff hz'] at hz
  simpa only [jsWeight_add_two, jsWeight_zero] using
    eq_totalWeight_iff_sq_mul_le (by simp) hz hz'

/-- For admissible face weights, the size-conditioned laws of `jsOffspringLaw q` are the simply
generated laws of the weights `jsWeight q` (Janson–Stefánsson, (3.1) and Remark A.1). Both are the
zero measure at the sizes of zero weight. -/
theorem IsAdmissible.sizeConditionedLaw_jsOffspringLaw (hq : IsAdmissible q) (n : ℕ) :
    (jsOffspringLaw q).sizeConditionedLaw n = simplyGeneratedLaw (jsWeight q) n := by
  have hZ := tsum_mul_totalWeight_pow (jsWeight q)
  rw [jsOffspringLaw_def]
  exact (sizeConditionedLaw_tiltedLaw (jsWeight q) (jsPartition_ne_zero q)
    (hZ.trans_ne (jsPartition_ne_zero q)) (hZ.trans_ne (isAdmissible_iff.1 hq)) n).2.1

/-- For admissible face weights, the simply generated law at size `n` is a probability measure
exactly when the plane trees with `n` vertices have nonzero total weight. -/
theorem IsAdmissible.isProbabilityMeasure_simplyGeneratedLaw_jsWeight_iff (hq : IsAdmissible q)
    (n : ℕ) : IsProbabilityMeasure (simplyGeneratedLaw (jsWeight q) n) ↔
      partitionFunction (jsWeight q) n ≠ 0 := by
  rw [isProbabilityMeasure_simplyGeneratedLaw_iff, and_iff_left]
  exact ne_top_of_le_ne_top (isAdmissible_iff.1 hq) (partitionFunction_le_totalWeight _ n)

end TauCeti.CombinatorialMap
