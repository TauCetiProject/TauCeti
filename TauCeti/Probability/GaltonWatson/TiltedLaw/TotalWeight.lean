/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.TotalWeight
public import TauCeti.Probability.GaltonWatson.TiltedLaw.Basic
public import TauCeti.Probability.GaltonWatson.Tree

import TauCeti.Analysis.Analytic.ENNRealSeries
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Probability.ProductMeasure

/-!
# Tilted laws at the fixed points of the generating function

Let `w : ℕ → ℝ≥0∞` be a weight sequence and `Φ(z) = ∑ w_k z^k`. If `Φ(z) = z` with `0 < z < ∞`, the
tilted law of `w` at `z` has the masses `w_k z^(k-1)`, and the Bienaymé–Galton–Watson (BGW) tree
with this offspring law is a given finite tree `t` with probability `w(t) / z`, where `w(t)` is the
product weight of `t`. So it is finite with probability `Z / z`, where `Z` is the total weight of
all plane trees, the least fixed point of `Φ`.

This identifies `Z` among the finite fixed points of `Φ` when `w_0 ≠ 0`: it is the only one at which
the tilted law has mean at most one. This condition also reads `z² f'(z) ≤ w_0`, where
`f(z) = ∑ w_{k+1} z^k` and `f'` is the series of its derivative
(`TauCeti.Probability.offspringMean_tiltedLaw_le_one_iff`).

## Main results

* `TauCeti.Probability.bgwLaw_tiltedLaw_eq_zero`: the BGW law is zero when `Φ(z)` is `0` or `∞`.
* `TauCeti.Probability.bgwLaw_tiltedLaw_singleton`: the BGW tree is `t` with probability `w(t) / z`.
* `TauCeti.Probability.bgwLaw_tiltedLaw_isFinite`: it is finite with probability `Z / z`.
* `TauCeti.Probability.ae_isFinite_bgwLaw_tiltedLaw_totalWeight`: at `z = Z` it is almost surely
  finite.
* `TauCeti.Probability.offspringMean_tiltedLaw_le_one_iff_eq_totalWeight`: the mean is at most one
  exactly at `z = Z`.
* `TauCeti.Probability.offspringMean_tiltedLaw_totalWeight_le_one`: the mean at `Z` is at most one,
  for every weight sequence.
* `TauCeti.Probability.eq_totalWeight_iff_sq_mul_le`: `z = Z` exactly when `z² f'(z) ≤ w_0`.

## References

* S. Janson, S. Ö. Stefánsson, *Scaling limits of random planar maps with a unique large face*, Ann.
  Probab. 43 (2015), 1045–1081, Appendix, (A.5)–(A.13).
* J.-F. Marckert, G. Miermont, *Invariance principles for random bipartite planar maps*, Ann.
  Probab. 35 (2007), 1642–1705, Proposition 1.
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti.PlaneTree
open scoped ENNReal

namespace TauCeti.Probability

variable {w : ℕ → ℝ≥0∞} {z : ℝ≥0∞}

/-- When `∑ w_k z^k` is `0` or `∞`, the tilted law of `w` at `z` is the zero measure, and so is the
law of its BGW tree. -/
theorem bgwLaw_tiltedLaw_eq_zero (h : ∑' k, w k * z ^ k = 0 ∨ ∑' k, w k * z ^ k = ∞) :
    bgwLaw (tiltedLaw w z) = 0 := by
  have h' : ¬IsProbabilityMeasure (tiltedLaw w z) := by
    rwa [isProbabilityMeasure_tiltedLaw_iff, ← not_or, not_not]
  rw [bgwLaw_def, TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
    fun hν ↦ h' (hν []), Measure.map_zero]

/-- Let `z` be a fixed point of `z ↦ ∑ w_k z^k`. The BGW tree whose offspring law is the tilted law
of `w` at `z` is the finite tree `t` with probability `w(t) / z` (Janson–Stefánsson, (A.10)). When
`z` is `0` or `∞`, both sides are zero. -/
theorem bgwLaw_tiltedLaw_singleton (hz : ∑' k, w k * z ^ k = z) (t : PlaneTree Unit) :
    bgwLaw (tiltedLaw w z) {t.toLocallyFinite} = t.weight w / z := by
  by_cases h : z = 0 ∨ z = ∞
  · rw [bgwLaw_tiltedLaw_eq_zero (by rwa [hz]), FunLike.coe_zero, Pi.zero_apply]
    rcases h with rfl | rfl
    · have hZ : totalWeight w = 0 :=
        nonpos_iff_eq_zero.1 (totalWeight_le_of_tsum_mul_pow_le hz.le)
      rw [totalWeight_def, tsum_eq_zero_iff] at hZ
      simp [hZ t]
    · simp
  · obtain ⟨h0, htop⟩ := not_or.1 h
    have := isProbabilityMeasure_tiltedLaw w (hz.trans_ne h0) (hz.trans_ne htop)
    have hmass : (fun k ↦ tiltedLaw w z {k}) = fun k ↦ z⁻¹ * z ^ k * w k := by
      funext k
      rw [tiltedLaw_singleton, hz, ENNReal.div_eq_inv_mul, mul_assoc, mul_comm (w k)]
    -- A tree with `n + 1` vertices has `n` edges, so all but one of the factors `z⁻¹` cancel.
    have hpow : z⁻¹ ^ t.size * z ^ (t.size - 1) = z⁻¹ := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero t.size_pos.ne'
      rw [hn, Nat.succ_sub_one, pow_succ', mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel h0 htop,
        one_pow, mul_one]
    rw [bgwLaw_singleton, ← weight_def, hmass, weight_tilt, hpow, ENNReal.div_eq_inv_mul]

/-- Let `z` be a fixed point of `z ↦ ∑ w_k z^k`. The BGW tree whose offspring law is the tilted law
of `w` at `z` is finite with probability `Z / z`, where `Z` is the total weight of all plane trees.
When `z` is `0` or `∞`, both sides are zero. -/
theorem bgwLaw_tiltedLaw_isFinite (hz : ∑' k, w k * z ^ k = z) :
    bgwLaw (tiltedLaw w z) {T : LocallyFiniteTree | T.IsFinite} = totalWeight w / z := by
  rw [← range_toLocallyFinite, ← Set.iUnion_singleton_eq_range,
    measure_iUnion (fun _ _ h ↦ by simpa using h) fun _ ↦ measurableSet_singleton _]
  simp only [bgwLaw_tiltedLaw_singleton hz, div_eq_mul_inv, ENNReal.tsum_mul_right, totalWeight_def]

/-- Let `w 0 ≠ 0` and let `z` be a finite fixed point of `z ↦ ∑ w_k z^k`. The tilted law of `w` at
`z` has mean at most one exactly when `z` is the total weight of all plane trees, that is, the least
fixed point. -/
theorem offspringMean_tiltedLaw_le_one_iff_eq_totalWeight (h0 : w 0 ≠ 0)
    (hz : ∑' k, w k * z ^ k = z) (hz' : z ≠ ∞) :
    (tiltedLaw w z).offspringMean ≤ 1 ↔ z = totalWeight w := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact h0 (by rwa [ENNReal.tsum_mul_pow_eq_zero_add, zero_mul, add_zero] at hz)
  have := isProbabilityMeasure_tiltedLaw w (hz.trans_ne hz0) (hz.trans_ne hz')
  -- The tilted law charges `0`, so it is not the point mass at `1`.
  have h1 : tiltedLaw w z {1} ≠ 1 := by
    intro h
    have hcompl := (prob_compl_eq_zero_iff (measurableSet_singleton 1)).2 h
    have hmass :=
      measure_mono_null (Set.singleton_subset_iff.2 (by simp : 0 ∈ ({1} : Set ℕ)ᶜ)) hcompl
    simp [hz, h0, hz'] at hmass
  rw [← and_iff_left h1 (a := _ ≤ _), ← ae_isFinite_bgwLaw_iff,
    ae_iff_prob_eq_one (measurableSet_setOfPred.1 LocallyFiniteTree.measurableSet_setOf_isFinite),
    bgwLaw_tiltedLaw_isFinite hz, ENNReal.div_eq_one_iff hz0 hz', eq_comm]

/-- The BGW tree whose offspring law is the tilted law of `w` at the total weight of all plane trees
is almost surely finite. When the total weight is `0` or `∞`, its law is the zero measure and the
statement is empty. -/
theorem ae_isFinite_bgwLaw_tiltedLaw_totalWeight (w : ℕ → ℝ≥0∞) :
    ∀ᵐ T ∂bgwLaw (tiltedLaw w (totalWeight w)), T.IsFinite := by
  have hZ := tsum_mul_totalWeight_pow w
  by_cases h : totalWeight w = 0 ∨ totalWeight w = ∞
  · rw [bgwLaw_tiltedLaw_eq_zero (by rwa [hZ])]
    simp
  · obtain ⟨h0, htop⟩ := not_or.1 h
    have := isProbabilityMeasure_tiltedLaw w (hZ.trans_ne h0) (hZ.trans_ne htop)
    rw [ae_iff_prob_eq_one
      (measurableSet_setOfPred.1 LocallyFiniteTree.measurableSet_setOf_isFinite),
      bgwLaw_tiltedLaw_isFinite hZ, ENNReal.div_self h0 htop]

/-- The tilted law of `w` at the total weight of all plane trees has mean at most one. When the
total weight is `0` or `∞`, this law is the zero measure. -/
theorem offspringMean_tiltedLaw_totalWeight_le_one (w : ℕ → ℝ≥0∞) :
    (tiltedLaw w (totalWeight w)).offspringMean ≤ 1 := by
  by_cases h0 : w 0 = 0
  · simp [totalWeight_eq_zero_iff.2 h0]
  by_cases h : totalWeight w = ∞
  · simp [h]
  · exact (offspringMean_tiltedLaw_le_one_iff_eq_totalWeight h0
      (tsum_mul_totalWeight_pow w) h).2 rfl

/-- **The total weight among the fixed points.** Let `w 0 ≠ 0`. A finite fixed point `z` of
`z ↦ ∑ w_k z^k` is the total weight of all plane trees exactly when `z² f'(z) ≤ w_0`, where
`f'(z) = ∑ (k + 1) w_{k+2} z^k` is the derivative of `f(z) = ∑ w_{k+1} z^k`. -/
theorem eq_totalWeight_iff_sq_mul_le (h0 : w 0 ≠ 0) (hz : ∑' k, w k * z ^ k = z) (hz' : z ≠ ∞) :
    z = totalWeight w ↔ z ^ 2 * ∑' k : ℕ, (k + 1) * w (k + 2) * z ^ k ≤ w 0 := by
  rw [← offspringMean_tiltedLaw_le_one_iff_eq_totalWeight h0 hz hz',
    offspringMean_tiltedLaw_le_one_iff (hz.trans_ne hz')]

end TauCeti.Probability
