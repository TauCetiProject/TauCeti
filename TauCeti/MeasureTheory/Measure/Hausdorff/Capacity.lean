/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.MeasureTheory.Measure.RieszCapacity
import TauCeti.MeasureTheory.Measure.Hausdorff.Energy
import TauCeti.MeasureTheory.Measure.Hausdorff.Frostman

/-!
# Capacitary dimension

The Hausdorff dimension of a compact subset `K` of a finite-dimensional real normed space is the
critical exponent of Riesz capacity: it is the supremum of the real `s` with
`TauCeti.capacity s K ≠ 0` (`TauCeti.dimH_eq_iSup_capacity`). This turns lower bounds for
dimension into the construction of measures of finite energy, and is how dimension estimates for
projections are proved.

* *Upper bound.* For `s > 0`, a probability measure carried by a set `A` with finite `s`-energy
  forces `μH[s] A = ∞` by the energy criterion `TauCeti.hausdorffMeasure_eq_top_of_energy_ne_top`,
  so `s ≤ dimH A`. This holds for every set in a metric space with its Borel σ-algebra
  (`TauCeti.le_dimH_of_capacity_ne_zero`).
* *Lower bound.* If `t < s < dimH K`, then `μH[s] K = ∞`, Frostman's lemma
  `TauCeti.exists_frostman_measure` gives a finite measure carried by `K` with
  `μ (closedBall x r) ≤ r ^ s`, and the shell estimate
  `TauCeti.lintegral_lintegral_edist_rpow_neg_ne_top` makes its `t`-energy finite. Normalising
  gives a probability measure carried by `K` with finite `t`-energy
  (`TauCeti.capacity_ne_zero_of_lt_dimH`). Exponents `t ≤ 0` are handled by a unit mass.

Compactness enters only through Frostman's lemma.

## Main results

* `TauCeti.capacity_eq_zero_of_hausdorffMeasure_ne_top`: for `s > 0`, a set of finite
  `s`-dimensional Hausdorff measure has zero `s`-capacity.
* `TauCeti.le_dimH_of_capacity_ne_zero`: a set of nonzero `s`-capacity has dimension at least `s`.
* `TauCeti.capacity_ne_zero_of_lt_dimH`: a compact set has nonzero `t`-capacity for every
  `t < dimH K`; so has a σ-compact set (`IsSigmaCompact.capacity_ne_zero_of_lt_dimH`).
* `TauCeti.capacity_ne_zero_of_nonempty_interior`: a set with nonempty interior in a space of
  dimension `n` has nonzero `t`-capacity for every `t < n`. For sets of nonnegative reals this is
  `NNReal.capacity_ne_zero_of_nonempty_interior`, with `n = 1`.
* `TauCeti.capacity_eq_zero_of_finrank_le`: in a nontrivial space of dimension `n`, every set has
  `s`-capacity `0` for every `s ≥ n`.
* `TauCeti.capacity_ne_zero_iff_of_nonempty_interior`: in a nontrivial space of dimension `n`, a
  set with nonempty interior, such as a nondegenerate interval of reals, has nonzero `s`-capacity
  exactly when `s < n`.
* `IsCompact.exists_isProbabilityMeasure_energy_lt_top`: a compact set of positive
  `s`-dimensional Hausdorff measure carries a probability measure of finite `t`-energy for every
  `t < s`.
* `TauCeti.dimH_eq_iSup_capacity`: the dimension of a compact set is the supremum of the
  exponents of nonzero capacity.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Theorem 3.4.2.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- For `s > 0`, a set of finite `s`-dimensional Hausdorff measure in a metric space with its Borel
σ-algebra has zero `s`-capacity. No measurability of `A` is assumed. -/
theorem capacity_eq_zero_of_hausdorffMeasure_ne_top {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : ℝ} {A : Set X} (hs : 0 < s) (hA : μH[s] A ≠ ∞) :
    capacity s A = 0 := by
  refine capacity_eq_zero_iff.2 fun μ _ hμA => of_not_not fun hE => hA ?_
  -- `μ` is a probability measure giving `Aᶜ` measure zero, so it charges `A`
  have hμ : μ A ≠ 0 := by
    rw [measure_of_measure_compl_eq_zero hμA, measure_univ]
    exact one_ne_zero
  exact hausdorffMeasure_eq_top_of_energy_ne_top hμ hs (by rwa [← energy_def])

/-- A set of nonzero `s`-capacity in a metric space with its Borel σ-algebra has Hausdorff
dimension at least `s`. For `s ≤ 0` this is trivial; for `s > 0` it is the energy criterion. No
measurability of `A` is assumed. -/
theorem le_dimH_of_capacity_ne_zero {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {s : ℝ} {A : Set X} (h : capacity s A ≠ 0) : ENNReal.ofReal s ≤ dimH A := by
  rcases le_or_gt s 0 with hs | hs
  · simp [ENNReal.ofReal_of_nonpos hs]
  refine le_dimH_of_hausdorffMeasure_eq_top ?_
  rw [Real.coe_toNNReal _ hs.le]
  exact of_not_not fun hA => h (capacity_eq_zero_of_hausdorffMeasure_ne_top hs hA)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : Set E}

/-- A compact subset `K` of a finite-dimensional real normed space has nonzero `t`-capacity for
every real `t < dimH K`. -/
theorem capacity_ne_zero_of_lt_dimH (hK : IsCompact K) {t : ℝ} (ht : ENNReal.ofReal t < dimH K) :
    capacity t K ≠ 0 := by
  rcases le_or_gt t 0 with ht0 | ht0
  · exact capacity_ne_zero_of_nonpos ht0 <| ne_empty_iff_nonempty.1 fun h => by simp [h] at ht
  -- an exponent `s` with `t < s < dimH K`, for which `μH[s] K = ∞`
  obtain ⟨s, hs0, hts, hsK⟩ := ENNReal.lt_iff_exists_real_btwn.1 ht
  have hts' : t < s := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).1 hts
  have hH : μH[s] K ≠ 0 := by
    have := hausdorffMeasure_of_lt_dimH (d := s.toNNReal) hsK
    rw [Real.coe_toNNReal _ hs0] at this
    simp [this]
  -- a Frostman measure for the exponent `s` has finite `t`-energy
  obtain ⟨μ, hμfin, hμK, -, hball⟩ := exists_frostman_measure hK hs0 hH
  have hE : energy t μ ≠ ∞ := by
    rw [energy_def]
    exact lintegral_lintegral_edist_rpow_neg_ne_top ENNReal.one_ne_top ht0.le hts'
      (Filter.Eventually.of_forall fun x r _ _ => by rw [one_mul]; exact hball x r)
  -- and so has its normalisation to a probability measure carried by `K`
  have : IsProbabilityMeasure μ[|K] := cond_isProbabilityMeasure hμK
  refine capacity_ne_zero_iff.2 ⟨μ[|K], this, ?_, ?_⟩
  · rw [cond_apply hK.measurableSet, inter_compl_self, measure_empty, mul_zero]
  · exact (energy_cond_le μ K t).trans_lt (ENNReal.div_lt_top hE (pow_ne_zero 2 hμK))

/-- A σ-compact subset `A` of a finite-dimensional real normed space, for instance a closed one,
has nonzero `t`-capacity for every real `t < dimH A`: one of its countably many compact pieces has
dimension above `t`. -/
theorem _root_.IsSigmaCompact.capacity_ne_zero_of_lt_dimH {A : Set E} (hA : IsSigmaCompact A)
    {t : ℝ} (ht : ENNReal.ofReal t < dimH A) : capacity t A ≠ 0 := by
  obtain ⟨K, hK, rfl⟩ := hA
  rw [dimH_iUnion, lt_iSup_iff] at ht
  obtain ⟨n, hn⟩ := ht
  exact fun h ↦ TauCeti.capacity_ne_zero_of_lt_dimH (hK n) hn
    (nonpos_iff_eq_zero.1 (h ▸ capacity_mono (subset_iUnion K n)))

/-- A set with nonempty interior in a finite-dimensional real normed space has nonzero `t`-capacity
for every real `t` less than the dimension of the space. -/
theorem capacity_ne_zero_of_nonempty_interior {A : Set E} (hA : (interior A).Nonempty) {t : ℝ}
    (ht : t < Module.finrank ℝ E) : capacity t A ≠ 0 := by
  rcases le_or_gt t 0 with ht0 | ht0
  · exact capacity_ne_zero_of_nonpos ht0 (hA.mono interior_subset)
  obtain ⟨x, hx⟩ := hA
  obtain ⟨K, hK, hxK, hKA⟩ := exists_compact_subset isOpen_interior hx
  have h : capacity t K ≠ 0 := capacity_ne_zero_of_lt_dimH hK (by
    rw [Real.dimH_of_nonempty_interior ⟨x, hxK⟩, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).2 ht)
  exact fun h0 ↦ h (nonpos_iff_eq_zero.1 (h0 ▸ capacity_mono (hKA.trans interior_subset)))

/-- In a nontrivial finite-dimensional real normed space, every set has `s`-capacity `0` once `s`
is at least the dimension of the space, because its compact subsets have finite Hausdorff measure
in that dimension. -/
theorem capacity_eq_zero_of_finrank_le [Nontrivial E] {A : Set E} {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) ≤ s) : capacity s A = 0 := by
  have hn : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 Module.finrank_pos
  refine (capacity_eq_iSup_isCompact s A).trans (ENNReal.iSup_eq_zero.2 fun K =>
    ENNReal.iSup_eq_zero.2 fun _ => ENNReal.iSup_eq_zero.2 fun hK => ?_)
  refine capacity_eq_zero_of_hausdorffMeasure_ne_top (hn.trans_le hs) ?_
  exact ne_top_of_le_ne_top hK.measure_lt_top.ne (Measure.hausdorffMeasure_mono hs _)

/-- A set with nonempty interior in a nontrivial finite-dimensional real normed space has nonzero
`s`-capacity exactly when `s` is less than the dimension of the space: for smaller `s` because of
its interior, for larger `s` by `capacity_eq_zero_of_finrank_le`. -/
theorem capacity_ne_zero_iff_of_nonempty_interior [Nontrivial E] {A : Set E}
    (hA : (interior A).Nonempty) {s : ℝ} : capacity s A ≠ 0 ↔ s < Module.finrank ℝ E :=
  ⟨fun h => lt_of_not_ge fun hs => h (capacity_eq_zero_of_finrank_le hs),
    capacity_ne_zero_of_nonempty_interior hA⟩

/-- A set of nonnegative reals with nonempty interior has nonzero `t`-capacity for every real
`t < 1`. -/
theorem _root_.NNReal.capacity_ne_zero_of_nonempty_interior {A : Set ℝ≥0}
    (hA : (interior A).Nonempty) {t : ℝ} (ht : t < 1) : capacity t A ≠ 0 := by
  rw [← NNReal.isometry_coe.capacity_image NNReal.isClosedEmbedding_coe.measurableEmbedding]
  refine TauCeti.capacity_ne_zero_of_nonempty_interior ?_ (by simpa using ht)
  -- the interior of `A` contains a positive point `x`, near which the inclusion is open
  obtain ⟨x, hxA, hx0⟩ :=
    (dense_compl_singleton (0 : ℝ≥0)).inter_open_nonempty _ isOpen_interior hA
  refine ⟨x, mem_interior_iff_mem_nhds.2 ?_⟩
  have h1 : Real.toNNReal ⁻¹' A ∈ 𝓝 (x : ℝ) :=
    continuous_real_toNNReal.continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.1 hxA)
  filter_upwards [h1, Ioi_mem_nhds (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hx0))] with y hy hy0
  exact ⟨_, hy, Real.coe_toNNReal y hy0.le⟩

/-- For each `t < s`, a compact set of positive `s`-dimensional Hausdorff measure in a
finite-dimensional real normed space carries a Borel probability measure of finite `t`-energy.
The Hausdorff measure of the set may be infinite. -/
theorem _root_.IsCompact.exists_isProbabilityMeasure_energy_lt_top (hK : IsCompact K) {s t : ℝ}
    (hts : t < s) (h : μH[s] K ≠ 0) :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧ μ K = 1 ∧ energy t μ < ∞ := by
  have hcap : capacity t K ≠ 0 := by
    rcases lt_or_ge t 0 with ht | ht
    · exact capacity_ne_zero_of_nonpos ht.le (nonempty_of_measure_ne_zero h)
    · exact capacity_ne_zero_of_lt_dimH hK <|
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).2 hts).trans_le <|
          (ENNReal.ofReal_eq_coe_nnreal (ht.trans hts.le)).trans_le <|
            le_dimH_of_hausdorffMeasure_ne_zero (d := ⟨s, ht.trans hts.le⟩) h
  obtain ⟨μ, hμ, hμK, hE⟩ := capacity_ne_zero_iff.1 hcap
  exact ⟨μ, hμ, (prob_compl_eq_zero_iff hK.measurableSet).1 hμK, hE⟩

/-- **Capacitary dimension.** The Hausdorff dimension of a compact subset `K` of a
finite-dimensional real normed space is the supremum of the real exponents `s` with
`capacity s K ≠ 0`. Exponents `s ≤ 0` contribute `ENNReal.ofReal s = 0`. -/
theorem dimH_eq_iSup_capacity (hK : IsCompact K) :
    dimH K = ⨆ (s : ℝ) (_ : capacity s K ≠ 0), ENNReal.ofReal s := by
  refine le_antisymm (le_of_forall_lt fun c hc => ?_)
    (iSup₂_le fun s hs => le_dimH_of_capacity_ne_zero hs)
  obtain ⟨t, -, hct, htK⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
  exact hct.trans_le (le_iSup₂_of_le t (capacity_ne_zero_of_lt_dimH hK htK) le_rfl)

end TauCeti
