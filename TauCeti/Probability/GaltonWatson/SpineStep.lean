/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.MeasureTheory.Measure.Weighted
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Uniform
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# One step of the spine of Kesten's tree

For an offspring law `ν` on `ℕ` with mean `m`, `spineStepLaw ν` is the law of a pair `(k, j)`:
`k` is the number of children of a spine vertex of Kesten's tree (the size-biased
Bienaymé–Galton–Watson tree), and `j ∈ {1, …, k}` is the position of the next spine vertex among
these children. Its mass at `(k, j)` is `ν {k} / m` when `1 ≤ j ≤ k`, and zero otherwise; it is
the zero measure when `m = 0` or `m = ∞`.

The first marginal is the size-biased law `ν.weighted (fun k ↦ k)`, with mass `k ν {k} / m` at
`k`. When `m` is finite and `ν {k} ≠ 0`, the conditional law of `j` given `k` is uniform on
`{1, …, k}`; at `k = 0` both sides are zero.

## Main declarations

* `MeasureTheory.Measure.spineStepLaw`: the joint law of the number of children of a spine vertex
  and the position of the next spine vertex.
* `MeasureTheory.Measure.spineStepLaw_singleton`: its mass at a pair.
* `MeasureTheory.Measure.ae_one_le_snd_and_snd_le_fst_spineStepLaw`: almost surely `1 ≤ j ≤ k`.
* `MeasureTheory.Measure.map_fst_spineStepLaw`: the first marginal is the size-biased law, for
  every measure `ν` on `ℕ` (both sides vanish at zero or infinite mean).
* `MeasureTheory.Measure.isZeroOrProbabilityMeasure_spineStepLaw`: the joint law is always either
  zero or a probability measure.
* `MeasureTheory.Measure.spineStepLaw_singleton_eq_weighted_mul_uniformOfFinset`: the mass at
  `(k, j)` is the size-biased mass at `k` times the uniform mass of `j` on `{1, …, k}`.
* `MeasureTheory.Measure.map_snd_cond_spineStepLaw`: when `m` is finite and `ν {k} ≠ 0`, the
  conditional law of the position given `k` is uniform on `{1, …, k}`; at `k = 0` both sides are
  zero.
* `MeasureTheory.Measure.isProbabilityMeasure_spineStepLaw_iff`: `spineStepLaw ν` is a probability
  measure exactly when `0 < m < ∞`.
* `MeasureTheory.Measure.map_left_right_spineStepLaw_singleton`: a spine vertex has `a` children to
  the left of the spine and `b` to its right with probability `ν {a + b + 1} / m`.
* `MeasureTheory.Measure.map_left_right_spineStepLaw_geometricMeasure`: for geometric offspring,
  the numbers of children to the left and to the right of the spine are independent and geometric.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Bienaymé-Galton-Watson trees and their local
  limits*, arXiv:1506.05571v3, Definition 2.10, p. 11.
* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), §5, construction (T1), p. 13, and Remark 5.7,
  p. 16.
* I. Kortchemski, *random-trees-lean* v1.0.1, module `BGW.Spine.SizeBias`, theorems
  `spineStepLaw_map_fst` and `spineStepLaw_cond_snd`: an earlier formalization of this law as a
  PMF on the valid pairs; the proof of `map_snd_cond_spineStepLaw` follows that of
  `spineStepLaw_cond_snd`.
* R. Lyons, Y. Peres, *Probability on Trees and Networks*, corrected and updated paperback
  edition, version of 19 August 2026, §12.1, p. 415.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- One step of the spine of Kesten's tree: the number `k` of children of a spine vertex and the
position `1 ≤ j ≤ k` of the next spine vertex, with mass `ν {k} / offspringMean ν` at each such
pair. It is the zero measure when the offspring mean is `0` or `∞`. -/
def spineStepLaw (ν : Measure ℕ) : Measure (ℕ × ℕ) :=
  Measure.sum fun p : ℕ × ℕ ↦
    (if 1 ≤ p.2 ∧ p.2 ≤ p.1 then ν {p.1} / offspringMean ν else 0) • Measure.dirac p

/-- The defining sum-of-Dirac-masses formula for `spineStepLaw`. -/
theorem spineStepLaw_def (ν : Measure ℕ) :
    spineStepLaw ν = Measure.sum fun p : ℕ × ℕ ↦
      (if 1 ≤ p.2 ∧ p.2 ≤ p.1 then ν {p.1} / offspringMean ν else 0) • Measure.dirac p :=
  (rfl)

/-- The mass of `spineStepLaw ν` at `(k, j)` is `ν {k} / m` if `1 ≤ j ≤ k`, and zero otherwise. -/
@[simp]
theorem spineStepLaw_singleton (ν : Measure ℕ) (k j : ℕ) :
    spineStepLaw ν {(k, j)} = if 1 ≤ j ∧ j ≤ k then ν {k} / offspringMean ν else 0 := by
  rw [spineStepLaw_def, Measure.sum_smul_dirac_singleton]

/-- Almost surely, the position of the next spine vertex is one of the positions `1, …, k` of the
`k` children. -/
theorem ae_one_le_snd_and_snd_le_fst_spineStepLaw (ν : Measure ℕ) :
    ∀ᵐ p ∂spineStepLaw ν, 1 ≤ p.2 ∧ p.2 ≤ p.1 := by
  refine ae_iff_of_countable.2 fun p hp ↦ ?_
  by_contra h
  exact hp (by rw [spineStepLaw_singleton, ite_eq_right h])

/-- The mass of the first marginal at `k` is `k ν {k} / m`, including the totalized cases. -/
@[simp]
theorem map_fst_spineStepLaw_singleton (ν : Measure ℕ) (k : ℕ) :
    (spineStepLaw ν).map Prod.fst {k} = k * ν {k} / offspringMean ν := by
  classical
  rw [Measure.map_apply measurable_fst (measurableSet_singleton k),
    measure_preimage_fst_singleton_eq_tsum]
  simp only [spineStepLaw_singleton]
  simpa [Set.indicator_apply, Finset.mem_Icc, Nat.card_Icc, nsmul_eq_mul, mul_div_assoc] using
    (sum_eq_tsum_indicator (fun _ : ℕ ↦ ν {k} / offspringMean ν) (Finset.Icc 1 k)).symm

/-- The first marginal of `spineStepLaw ν` is the size-biased law `ν.weighted (fun k ↦ k)`.
No probability or nonzero, finite-mean hypothesis is needed: at mean zero or infinity both sides
are zero. -/
theorem map_fst_spineStepLaw (ν : Measure ℕ) :
    (spineStepLaw ν).map Prod.fst = ν.weighted fun k ↦ (k : ℝ≥0) := by
  apply Measure.ext_of_singleton
  intro k
  rw [map_fst_spineStepLaw_singleton, weighted_apply _ _ (measurableSet_singleton k),
    lintegral_singleton]
  simp only [ENNReal.coe_natCast, ← offspringMean_def, div_eq_mul_inv, mul_comm]

/-- `spineStepLaw ν` is always either the zero measure or a probability measure. -/
instance isZeroOrProbabilityMeasure_spineStepLaw (ν : Measure ℕ) :
    IsZeroOrProbabilityMeasure (spineStepLaw ν) := by
  rw [isZeroOrProbabilityMeasure_iff, ← Measure.fst_univ, Measure.fst, map_fst_spineStepLaw]
  exact IsZeroOrProbabilityMeasure.measure_univ

/-- The joint mass factors as the size-biased mass of `k` times the mass of `j` under the uniform
law on `{1, …, k}`. This identity also holds for zero or infinite mean and when `k = 0`. -/
theorem spineStepLaw_singleton_eq_weighted_mul_uniformOfFinset (ν : Measure ℕ) (k j : ℕ) :
    spineStepLaw ν {(k, j)} =
      (ν.weighted fun k ↦ (k : ℝ≥0)) {k} * Measure.uniformOfFinset (Finset.Icc 1 k) {j} := by
  classical
  rw [spineStepLaw_singleton, ← map_fst_spineStepLaw, map_fst_spineStepLaw_singleton,
    Measure.uniformOfFinset_apply_singleton]
  rcases k with _ | k
  · have hj : ¬(1 ≤ j ∧ j ≤ 0) := by omega
    rw [ite_eq_right hj]
    simp
  by_cases hj : 1 ≤ j ∧ j ≤ k + 1
  · rw [ite_eq_left hj, ite_eq_left (by simpa [Finset.mem_Icc] using hj)]
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    have hk0 : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
    have hktop : ((k + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    simp only [div_eq_mul_inv]
    rw [mul_comm ((k + 1 : ℕ) : ℝ≥0∞) (ν {k + 1}), mul_right_comm,
      ENNReal.mul_inv_cancel_right hk0 hktop]
  · rw [ite_eq_right hj, ite_eq_right (by simpa [Finset.mem_Icc] using hj), mul_zero]

/-- Given that the first coordinate is `k`, the position of the next spine vertex is uniform on
`{1, …, k}`. For `k ≥ 1`, `hm` and `hνk` make the mass of the conditioning event nonzero; at
`k = 0` both sides are the zero measure. Infinite mean is excluded because `spineStepLaw ν` is
then the zero measure. -/
theorem map_snd_cond_spineStepLaw (ν : Measure ℕ) (hm : offspringMean ν ≠ ⊤)
    {k : ℕ} (hνk : ν {k} ≠ 0) :
    ((spineStepLaw ν)[|Prod.fst ⁻¹' {k}]).map Prod.snd =
      Measure.uniformOfFinset (Finset.Icc 1 k) := by
  classical
  have hpre : MeasurableSet (Prod.fst ⁻¹' {k} : Set (ℕ × ℕ)) :=
    (measurableSet_singleton k).preimage measurable_fst
  have hden : spineStepLaw ν (Prod.fst ⁻¹' {k}) = k * ν {k} / offspringMean ν := by
    rw [← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k),
      map_fst_spineStepLaw_singleton]
  rcases k with _ | k
  · rw [cond_eq_zero_of_meas_eq_zero (by simpa using hden),
      Finset.Icc_eq_empty (by omega)]
    refine Measure.ext_of_singleton fun j ↦ ?_
    simp [Measure.uniformOfFinset_apply_singleton]
  have hprod : ((k + 1 : ℕ) : ℝ≥0∞) * ν {k + 1} ≠ 0 :=
    mul_ne_zero (by simp) hνk
  have hden0 : (k + 1 : ℕ) * ν {k + 1} / offspringMean ν ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨hprod, hm⟩
  have hdentop : (k + 1 : ℕ) * ν {k + 1} / offspringMean ν ≠ ⊤ := by
    rw [← hden]
    exact measure_ne_top _ _
  have hweighted : (ν.weighted fun n : ℕ ↦ (n : ℝ≥0)) {k + 1} =
      (k + 1 : ℕ) * ν {k + 1} / offspringMean ν := by
    rw [← map_fst_spineStepLaw, map_fst_spineStepLaw_singleton]
  apply Measure.ext_of_singleton
  intro j
  have hinter : Prod.fst ⁻¹' {k + 1} ∩ Prod.snd ⁻¹' {j} = {(k + 1, j)} := by
    rw [← Set.prod_eq, Set.singleton_prod_singleton]
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton j),
    ProbabilityTheory.cond_apply hpre, hinter, hden,
    spineStepLaw_singleton_eq_weighted_mul_uniformOfFinset, hweighted,
    ENNReal.inv_mul_cancel_left hden0 hdentop]

/-- The total mass is `m / m`, without any assumption on `ν`. -/
@[simp low]
theorem spineStepLaw_univ (ν : Measure ℕ) :
    spineStepLaw ν Set.univ = offspringMean ν / offspringMean ν := by
  rw [← Measure.fst_univ, Measure.fst, map_fst_spineStepLaw,
    weighted_apply _ _ MeasurableSet.univ,
    Measure.restrict_univ]
  simp only [ENNReal.coe_natCast, ← offspringMean_def, div_eq_mul_inv, mul_comm]

/-- `spineStepLaw ν` is zero exactly at zero or infinite offspring mean. -/
theorem spineStepLaw_eq_zero_iff (ν : Measure ℕ) :
    spineStepLaw ν = 0 ↔ offspringMean ν = 0 ∨ offspringMean ν = ⊤ := by
  rw [← Measure.map_eq_zero_iff (μ := spineStepLaw ν) measurable_fst.aemeasurable,
    map_fst_spineStepLaw, weighted_eq_zero_iff]
  simp only [ENNReal.coe_natCast, ← offspringMean_def]

/-- `spineStepLaw ν` is a probability measure exactly when its offspring mean is positive and
finite. No probability-measure assumption on `ν` is needed. -/
theorem isProbabilityMeasure_spineStepLaw_iff (ν : Measure ℕ) :
    IsProbabilityMeasure (spineStepLaw ν) ↔ offspringMean ν ≠ 0 ∧ offspringMean ν ≠ ⊤ := by
  rw [← Measure.isProbabilityMeasure_map_iff (μ := spineStepLaw ν) measurable_fst.aemeasurable,
    map_fst_spineStepLaw, isProbabilityMeasure_weighted_iff]
  simp only [ENNReal.coe_natCast, ← offspringMean_def, pos_iff_ne_zero]

/-! ### Children to the left and to the right of the spine -/

/-- A spine step `(k, j)` leaves `j - 1` children to the left of the spine and `k - j` to its right.
These numbers are `a` and `b` with probability `ν {a + b + 1} / m`. No hypothesis on `ν` or on its
mean `m` is needed: when `m` is `0` or `∞` both sides are zero. -/
theorem map_left_right_spineStepLaw_singleton (ν : Measure ℕ) (a b : ℕ) :
    (spineStepLaw ν).map (fun q ↦ (q.2 - 1, q.1 - q.2)) {(a, b)} =
      ν {a + b + 1} / offspringMean ν := by
  have hpre : (fun q : ℕ × ℕ ↦ (q.2 - 1, q.1 - q.2)) ⁻¹' {(a, b)}
      =ᵐ[spineStepLaw ν] ({(a + b + 1, a + 1)} : Set (ℕ × ℕ)) := by
    filter_upwards [ae_one_le_snd_and_snd_le_fst_spineStepLaw ν] with q hq
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff]
    omega
  rw [map_apply (measurable_of_countable _) (measurableSet_singleton _), measure_congr hpre,
    spineStepLaw_singleton, ite_eq_left (by omega)]

/-- With geometric offspring of parameter `p ∈ (0, 1)`, a spine step `(k, j)` leaves `j - 1`
children to the left of the spine and `k - j` to its right, and these two numbers are independent
and geometric with parameter `p`. For `p = 0` and `p = 1` the offspring law is `δ₀`, and there is
no spine step. -/
theorem map_left_right_spineStepLaw_geometricMeasure {p : unitInterval} (hp0 : p ≠ 0)
    (hp1 : p ≠ 1) :
    (spineStepLaw (geometricMeasure p)).map (fun q ↦ (q.2 - 1, q.1 - q.2)) =
      (geometricMeasure p).prod (geometricMeasure p) := by
  have hpos : 0 < (p : ℝ) := unitInterval.pos_iff_ne_zero.2 hp0
  have hlt : 0 < 1 - (p : ℝ) := sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 hp1)
  have hm : offspringMean (geometricMeasure p) = ENNReal.ofReal ((1 - (p : ℝ)) / p) := by
    rw [offspringMean_def, TauCeti.Probability.lintegral_cast_geometricMeasure]
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  have hright : (geometricMeasure p).prod (geometricMeasure p) {(a, b)} =
      geometricMeasure p {a} * geometricMeasure p {b} := by
    rw [← Set.singleton_prod_singleton, prod_prod]
  rw [map_left_right_spineStepLaw_singleton, hright, hm]
  simp only [geometricMeasure_singleton hp0]
  rw [← ENNReal.ofReal_div_of_pos (div_pos hlt hpos),
    ← ENNReal.ofReal_mul (geometricMeasure_nonneg p a)]
  congr 1
  field_simp
  ring

end MeasureTheory.Measure
