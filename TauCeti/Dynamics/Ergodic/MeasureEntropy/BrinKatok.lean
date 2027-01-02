/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InvariantProbabilities
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.LocalEntropy
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.ShannonMcMillanBreiman
import TauCeti.Dynamics.Ergodic.MeasureEntropy.ShannonMcMillanBreiman.ENNReal
import TauCeti.Dynamics.Ergodic.MeasureEntropy.SmallPartitions
import TauCeti.Dynamics.TopologicalEntropy.DynamicalDistance
import TauCeti.InformationTheory.Hamming.AtomNeighborhood
import TauCeti.MeasureTheory.Measure.SmallPartition
import TauCeti.Probability.Ergodic.PointwiseErgodic
import TauCeti.Topology.MetricSpace.Bounded

/-!
# The Brin–Katok local entropy formula

Let `T` be a measure-preserving map of a compact pseudometric space with a Borel probability `ν`.
The lower and upper local entropies `TauCeti.lowerLocalEntropy ν T` and
`TauCeti.upperLocalEntropy ν T`, the exponential rates of decay of the measures of Bowen balls,
agree almost everywhere, are almost everywhere invariant, and integrate to the Kolmogorov–Sinai
entropy `h_ν(T)`. For ergodic `T` they are almost everywhere equal to `h_ν(T)`. Entropies lie in
`[0, ∞]`. The map need not be continuous: only its measurability is used.

For a finite partition `a` let `g_a = TauCeti.informationRate ν T a` be the limit in the
Shannon–McMillan–Breiman theorem, whose integral is `h_ν(T, a)`. The proof compares the local
entropies with `g_a`, without decomposing `ν` into ergodic components.

* If the atoms of `a` have diameter less than `ε`, the atom of the `n`-step itinerary of `x` lies in
  the Bowen ball `B_n(x, ε)`, so the upper rate at radius `ε` is at most `g_a(x)`
  (`TauCeti.ae_limsup_atomInformation_bowenBall_le_informationRate`).
* If the atoms of `a` have null frontiers, then `g_a ≤ lowerLocalEntropy ν T` almost everywhere
  (`TauCeti.ae_informationRate_le_lowerLocalEntropy`). For small `ε` the orbit of `x` spends a small
  proportion of its time within `ε` of a point with another label, by the pointwise ergodic
  theorem, so the itineraries of the points of `B_n(x, ε)` differ from that of `x` in a small
  proportion of places, and Hamming neighbourhoods of atoms are not much larger than atoms
  (`TauCeti.exists_forall_ae_eventually_measure_hammingDist_le`).

Applied to partitions with null frontiers and diameters tending to `0`, these give the theorem.

## Main results

* `TauCeti.brinKatok`: the theorem for an invariant probability.
* `MeasureTheory.MeasurePreserving.lowerLocalEntropy_ae_eq_upperLocalEntropy`,
  `MeasureTheory.MeasurePreserving.lowerLocalEntropy_comp_ae_eq`,
  `MeasureTheory.MeasurePreserving.upperLocalEntropy_comp_ae_eq`,
  `MeasureTheory.MeasurePreserving.lintegral_lowerLocalEntropy`,
  `MeasureTheory.MeasurePreserving.lintegral_upperLocalEntropy`,
  `Ergodic.ae_lowerLocalEntropy_eq_measureEntropy`,
  `Ergodic.ae_upperLocalEntropy_eq_measureEntropy`: its parts.

## References

* M. Brin and A. Katok, *On local entropy*, Lecture Notes in Math. 1007 (1983), pp. 30–38.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {ν : Measure X}
  [IsProbabilityMeasure ν] {T : X → X}
  [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {a : X → ι}

/-- **Upper bound for local entropy.** If points with the same label are at distance less than
`ε`, the upper rate of decay of the measures of the Bowen balls of radius `ε` is at most the
Shannon–McMillan–Breiman limit of the label, almost everywhere. -/
theorem ae_limsup_atomInformation_bowenBall_le_informationRate (hT : MeasurePreserving T ν ν)
    (ha : Measurable a) {ε : ℝ} (hε : ∀ x y, a x = a y → dist x y < ε) :
    ∀ᵐ x ∂ν, limsup (fun n : ℕ ↦
        atomInformation (ν {y | ∀ k < n, dist (T^[k] x) (T^[k] y) < ε}) / n) atTop ≤
      ENNReal.ofReal (informationRate ν T a x) := by
  filter_upwards [ae_tendsto_atomInformation_div_informationRate hT ha
    (countablePartitionEntropy_ne_top ν a)] with x hx
  rw [← hx.limsup_eq]
  refine limsup_le_limsup (.of_forall fun n ↦
    ENNReal.div_le_div_right (atomInformation_antitone (measure_mono ?_)) _)
  rw [← ball_dynEntourage_eq_setOf_forall_dist_lt]
  exact preimage_iteratedPartitionLabel_subset_ball_dynEntourage T hε n x

omit [MeasurableSpace X] [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The itineraries of `x` and of a point of the Bowen ball `B_n(x, η)` differ in at most as many
places as the orbit of `x` visits the points within `η` of a point with another label. -/
private theorem hammingDist_le_birkhoffSum [DecidableEq ι] {η : ℝ} {n : ℕ} {x y : X}
    (hy : ∀ k < n, dist (T^[k] x) (T^[k] y) < η) :
    (hammingDist (iteratedPartitionLabel T a n x) (iteratedPartitionLabel T a n y) : ℝ) ≤
      birkhoffSum T ((nearLabelBoundary a η).indicator 1) n x := by
  classical
  rw [hammingDist, birkhoffSum, ← Fin.sum_univ_eq_sum_range
    (fun k ↦ (nearLabelBoundary a η).indicator (1 : X → ℝ) (T^[k] x)), Finset.card_filter,
    Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h
  · rw [indicator_of_mem (mem_nearLabelBoundary.2 ⟨T^[i] y, hy i i.isLt, fun h' ↦ h ?_⟩)]
    · simp
    · simpa using h'.symm
  · rw [Nat.cast_zero]
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) _

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- If the atoms of a finite label have null frontiers, then for every `δ > 0` and almost every `x`
there is `η > 0` such that the orbit of `x` spends eventually less than the proportion `δ` of its
time within `η` of a point with another label. -/
private theorem ae_exists_eventually_birkhoffSum_le [OpensMeasurableSpace X]
    (hT : MeasurePreserving T ν ν) (hnull : ∀ i, ν (frontier (a ⁻¹' {i})) = 0) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᵐ x ∂ν, ∃ η > 0, ∀ᶠ n : ℕ in atTop,
      birkhoffSum T ((nearLabelBoundary a η).indicator (1 : X → ℝ)) n x ≤ δ * n := by
  -- Radii `η m` whose boundary neighbourhoods have measure at most `1 / (m + 1)`.
  have hη (m : ℕ) : ∃ η > 0, ν (nearLabelBoundary a η) < ENNReal.ofReal (1 / (m + 1)) :=
    exists_measure_nearLabelBoundary_lt hnull (ENNReal.ofReal_pos.2 Nat.one_div_pos_of_nat)
  choose η hη0 hη using hη
  let f : ℕ → X → ℝ := fun m ↦ (nearLabelBoundary a (η m)).indicator 1
  have hmeas (m : ℕ) : MeasurableSet (nearLabelBoundary a (η m)) :=
    (isOpen_nearLabelBoundary a _).measurableSet
  have hf (m : ℕ) : Integrable (f m) ν :=
    (integrable_indicator_iff (hmeas m)).2 (integrable_const (1 : ℝ)).integrableOn
  let e : ℕ → X → ℝ := fun m ↦ ν[f m | MeasurableSpace.invariants T]
  have he0 (m : ℕ) : 0 ≤ᵐ[ν] e m :=
    condExp_nonneg (.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have heint (m : ℕ) : ∫ x, e m x ∂ν ≤ 1 / (m + 1) := by
    simp only [e]
    rw [integral_condExp (MeasurableSpace.invariants_le T), integral_indicator_one (hmeas m),
      measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal Nat.one_div_pos_of_nat.le (hη m).le
  -- By Markov's inequality the points where every frequency is at least `δ` form a null set.
  have hbad : ν {x | ∀ m, δ ≤ e m x} = 0 := by
    have hle (m : ℕ) : ν.real {x | ∀ m, δ ≤ e m x} ≤ δ⁻¹ * (1 / (m + 1)) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hδ, mul_comm]
      refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (he0 m) integrable_condExp δ).trans
        (heint m))
      gcongr
      · exact measure_ne_top _ _
      · exact fun hx ↦ hx m
    have hlim : Tendsto (fun m : ℕ ↦ δ⁻¹ * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ⁻¹
    exact (measureReal_eq_zero_iff).1 (le_antisymm (ge_of_tendsto' hlim hle) measureReal_nonneg)
  have hgood : ∀ᵐ x ∂ν, ¬ ∀ m, δ ≤ e m x := by
    rw [ae_iff]
    simpa using hbad
  filter_upwards [hgood, ae_all_iff.2 fun m ↦ hT.ae_tendsto_birkhoffAverage_condExp (hf m)]
    with x hx hlim
  obtain ⟨m, hm⟩ := not_forall.1 hx
  refine ⟨η m, hη0 m, ?_⟩
  filter_upwards [(hlim m).eventually_lt_const (not_le.1 hm), eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [birkhoffAverage, smul_eq_mul, inv_mul_lt_iff₀ hn0', mul_comm] at hn
  exact hn.le

/-- **Lower bound for local entropy.** For a measure-preserving map of a pseudometric space with a
probability `ν` and a finite measurable label whose atoms have null frontiers, the
Shannon–McMillan–Breiman limit of the label is at most the lower local entropy, almost
everywhere. Neither compactness nor continuity is needed. -/
theorem ae_informationRate_le_lowerLocalEntropy [OpensMeasurableSpace X]
    (hT : MeasurePreserving T ν ν) (ha : Measurable a)
    (hnull : ∀ i, ν (frontier (a ⁻¹' {i})) = 0) :
    ∀ᵐ x ∂ν, ENNReal.ofReal (informationRate ν T a x) ≤ lowerLocalEntropy ν T x := by
  classical
  have hγ (j : ℕ) : (0 : ℝ) < 1 / (j + 1) := Nat.one_div_pos_of_nat
  choose δ hδ hδν using fun j ↦ exists_forall_ae_eventually_measure_hammingDist_le ι (hγ j)
  filter_upwards [ae_tendsto_neg_log_measureReal_div_informationRate hT ha
      (countablePartitionEntropy_ne_top ν a),
    ae_all_iff.2 fun j ↦ ae_exists_eventually_birkhoffSum_le hT hnull (hδ j),
    ae_all_iff.2 fun j ↦ ae_all_iff.2 fun c : ℚ ↦
      hδν j ν (measurable_iteratedPartitionLabel hT.measurable ha) c] with x hsmb hfreq hham
  -- It is enough to bound the local entropy below by `c - 1 / (j + 1)` for rational `c < g_a(x)`.
  have key (j : ℕ) (c : ℚ) (hc : (c : ℝ) < informationRate ν T a x) :
      ENNReal.ofReal (c - 1 / (j + 1)) ≤ lowerLocalEntropy ν T x := by
    obtain ⟨η, hη0, hη⟩ := hfreq j
    rw [lowerLocalEntropy_def]
    refine le_iSup₂_of_le η hη0 ?_
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hham j c (eventually_measure_le_exp_of_tendsto hsmb hc), hη,
      eventually_gt_atTop 0] with n hn hηn hn0
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hn0.ne'))
      (Or.inl (ENNReal.natCast_ne_top n)), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul' (Nat.cast_nonneg n)]
    exact ofReal_le_atomInformation ((measure_mono fun y hy ↦
      (hammingDist_le_birkhoffSum hy).trans hηn).trans hn)
  have key' (c : ℚ) (hc : (c : ℝ) < informationRate ν T a x) :
      ENNReal.ofReal c ≤ lowerLocalEntropy ν T x := by
    have hlim : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (c - 1 / ((j : ℝ) + 1))) atTop
        (𝓝 (ENNReal.ofReal c)) := by
      simpa using ENNReal.tendsto_ofReal
        ((tendsto_const_nhds (x := (c : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat)
    exact le_of_tendsto' hlim fun j ↦ key j c hc
  refine le_of_forall_lt fun r hr ↦ ?_
  have hrtop : r ≠ ∞ := (hr.trans_le le_top).ne
  obtain ⟨c, hrc, hc⟩ := exists_rat_btwn ((ENNReal.lt_ofReal_iff_toReal_lt hrtop).1 hr)
  exact ((ENNReal.lt_ofReal_iff_toReal_lt hrtop).2 hrc).trans_le (key' c hc)

section Compact

variable [CompactSpace X] [BorelSpace X]

/-- Measurable invariant functions, the Shannon–McMillan–Breiman limits of a sequence of partitions
with null frontiers and shrinking atoms, that lie below the lower local entropy, whose `liminf` is
almost everywhere both local entropies, and whose integrals converge to the entropy. -/
private theorem exists_seq_between (hT : MeasurePreserving T ν ν) :
    ∃ g : ℕ → X → ℝ≥0∞, (∀ k, Measurable (g k)) ∧ (∀ k x, g k (T x) = g k x) ∧
      Tendsto (fun k ↦ ∫⁻ x, g k x ∂ν) atTop (𝓝 (measureEntropy ν T)) ∧
      (∀ᵐ x ∂ν, lowerLocalEntropy ν T x = liminf (fun k ↦ g k x) atTop ∧
        upperLocalEntropy ν T x = liminf (fun k ↦ g k x) atTop) ∧
      (∀ᵐ x ∂ν, ∀ k, g k x ≤ lowerLocalEntropy ν T x) ∧
      (Ergodic T ν → ∀ᵐ x ∂ν, Tendsto (fun k ↦ g k x) atTop (𝓝 (measureEntropy ν T))) := by
  choose N a ha hdiam hnull using fun k : ℕ ↦
    ν.exists_partition_diam_lt_null_frontier (ε := 1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hrate : Tendsto (fun k ↦ partitionEntropyRate ν T (a k)) atTop (𝓝 (measureEntropy ν T)) :=
    hT.tendsto_partitionEntropyRate_of_diam_le ha tendsto_one_div_add_atTop_nhds_zero_nat
      fun k i ↦ (hdiam k i).le
  have hsmall (k : ℕ) (x y : X) (hxy : a k x = a k y) : dist x y < 1 / ((k : ℝ) + 1) :=
    Metric.dist_lt_of_forall_diam_preimage_singleton_lt (hdiam k) hxy
  set g : ℕ → X → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal (informationRate ν T (a k) x)
  have hlow : ∀ᵐ x ∂ν, ∀ k, g k x ≤ lowerLocalEntropy ν T x :=
    ae_all_iff.2 fun k ↦ ae_informationRate_le_lowerLocalEntropy hT (ha k) (hnull k)
  have hup : ∀ᵐ x ∂ν, upperLocalEntropy ν T x ≤ liminf (fun k ↦ g k x) atTop := by
    filter_upwards [ae_all_iff.2 fun k ↦
      ae_limsup_atomInformation_bowenBall_le_informationRate hT (ha k) (hsmall k)] with x hx
    rw [upperLocalEntropy_def]
    refine iSup₂_le fun ε hε ↦ le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε]
      with k hk
    exact (limsup_le_limsup (.of_forall fun n ↦
      atomInformation_bowenBall_div_anti hk.le n)).trans (hx k)
  refine ⟨g, fun k ↦ ?_, fun k x ↦ by simp [g], ?_, ?_, hlow, fun hE ↦ ?_⟩
  · exact (stronglyMeasurable_informationRate.mono
      (MeasurableSpace.invariants_le T)).measurable.ennreal_ofReal
  · refine hrate.congr fun k ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_informationRate informationRate_nonneg,
      integral_informationRate hT (ha k) (countablePartitionEntropy_ne_top ν _),
      ENNReal.ofReal_toReal (partitionEntropyRate_ne_top_of_finite _)]
  · -- The local entropies are squeezed between `liminf g` and the lower bounds `g k`.
    filter_upwards [hup, hlow] with x h₁ h₂
    have hle := lowerLocalEntropy_le_upperLocalEntropy ν T x
    have hge : liminf (fun k ↦ g k x) atTop ≤ lowerLocalEntropy ν T x :=
      liminf_le_of_le (by isBoundedDefault) fun b hb ↦ hb.exists.elim fun k hk ↦ hk.trans (h₂ k)
    exact ⟨le_antisymm (hle.trans h₁) hge, le_antisymm h₁ (hge.trans hle)⟩
  · filter_upwards [ae_all_iff.2 fun k ↦
      informationRate_ae_eq_partitionEntropyRate hE (ha k)
        (countablePartitionEntropy_ne_top ν _)] with x hx
    refine hrate.congr fun k ↦ ?_
    simp only [g]
    rw [hx k, ENNReal.ofReal_toReal (partitionEntropyRate_ne_top_of_finite _)]

end Compact

end TauCeti

namespace MeasureTheory.MeasurePreserving

open TauCeti

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X}

/-- **Brin–Katok, existence of the local entropy.** For a measure-preserving map of a compact
pseudometric space with a Borel probability, the lower and upper local entropies agree almost
everywhere. -/
theorem lowerLocalEntropy_ae_eq_upperLocalEntropy (hT : MeasurePreserving T ν ν) :
    lowerLocalEntropy ν T =ᵐ[ν] upperLocalEntropy ν T := by
  obtain ⟨g, -, -, -, heq, -, -⟩ := exists_seq_between hT
  filter_upwards [heq] with x h
  exact h.1.trans h.2.symm

/-- **Brin–Katok, invariance.** For a measure-preserving map of a compact pseudometric space with a
Borel probability, the lower local entropy is almost everywhere invariant. -/
theorem lowerLocalEntropy_comp_ae_eq (hT : MeasurePreserving T ν ν) :
    lowerLocalEntropy ν T ∘ T =ᵐ[ν] lowerLocalEntropy ν T := by
  obtain ⟨g, -, hinv, -, heq, -, -⟩ := exists_seq_between hT
  filter_upwards [heq, hT.quasiMeasurePreserving.ae heq] with x h₁ h₂
  simp only [Function.comp_apply, h₁.1, h₂.1, hinv]

/-- **Brin–Katok, invariance.** For a measure-preserving map of a compact pseudometric space with a
Borel probability, the upper local entropy is almost everywhere invariant. -/
theorem upperLocalEntropy_comp_ae_eq (hT : MeasurePreserving T ν ν) :
    upperLocalEntropy ν T ∘ T =ᵐ[ν] upperLocalEntropy ν T := by
  obtain ⟨g, -, hinv, -, heq, -, -⟩ := exists_seq_between hT
  filter_upwards [heq, hT.quasiMeasurePreserving.ae heq] with x h₁ h₂
  simp only [Function.comp_apply, h₁.2, h₂.2, hinv]

/-- **Brin–Katok, integral form.** For a measure-preserving map of a compact pseudometric space
with a Borel probability, the integral of the lower local entropy is the Kolmogorov–Sinai entropy.
Both may be infinite. -/
theorem lintegral_lowerLocalEntropy (hT : MeasurePreserving T ν ν) :
    ∫⁻ x, lowerLocalEntropy ν T x ∂ν = measureEntropy ν T := by
  obtain ⟨g, hg, -, hlim, heq, hlow, -⟩ := exists_seq_between hT
  refine le_antisymm ?_ (le_of_tendsto' hlim fun k ↦
    lintegral_mono_ae (hlow.mono fun x hx ↦ hx k))
  calc ∫⁻ x, lowerLocalEntropy ν T x ∂ν
      = ∫⁻ x, liminf (fun k ↦ g k x) atTop ∂ν := lintegral_congr_ae (heq.mono fun _ h ↦ h.1)
    _ ≤ liminf (fun k ↦ ∫⁻ x, g k x ∂ν) atTop := lintegral_liminf_le hg
    _ = measureEntropy ν T := hlim.liminf_eq

/-- **Brin–Katok, integral form.** For a measure-preserving map of a compact pseudometric space
with a Borel probability, the integral of the upper local entropy is the Kolmogorov–Sinai entropy.
Both may be infinite. -/
theorem lintegral_upperLocalEntropy (hT : MeasurePreserving T ν ν) :
    ∫⁻ x, upperLocalEntropy ν T x ∂ν = measureEntropy ν T := by
  rw [← lintegral_congr_ae hT.lowerLocalEntropy_ae_eq_upperLocalEntropy,
    hT.lintegral_lowerLocalEntropy]

end MeasureTheory.MeasurePreserving

namespace Ergodic

open TauCeti

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X}

/-- **Brin–Katok, ergodic form.** For an ergodic map of a compact pseudometric space with a Borel
probability, the lower local entropy is almost everywhere the Kolmogorov–Sinai entropy. -/
theorem ae_lowerLocalEntropy_eq_measureEntropy (hT : Ergodic T ν) :
    ∀ᵐ x ∂ν, lowerLocalEntropy ν T x = measureEntropy ν T := by
  obtain ⟨g, -, -, -, heq, -, hconst⟩ := exists_seq_between hT.toMeasurePreserving
  filter_upwards [heq, hconst hT] with x h₁ h₂
  exact h₁.1.trans h₂.liminf_eq

/-- **Brin–Katok, ergodic form.** For an ergodic map of a compact pseudometric space with a Borel
probability, the upper local entropy is almost everywhere the Kolmogorov–Sinai entropy. -/
theorem ae_upperLocalEntropy_eq_measureEntropy (hT : Ergodic T ν) :
    ∀ᵐ x ∂ν, upperLocalEntropy ν T x = measureEntropy ν T := by
  filter_upwards [hT.toMeasurePreserving.lowerLocalEntropy_ae_eq_upperLocalEntropy,
    hT.ae_lowerLocalEntropy_eq_measureEntropy] with x h₁ h₂
  rw [← h₁, h₂]

end Ergodic

namespace TauCeti

/-- **The Brin–Katok local entropy formula.** For an invariant probability `ν` of a map `T` of a
compact pseudometric space, the lower and upper local entropies agree almost everywhere, and the
lower local entropy is almost everywhere invariant and has integral `h_ν(T)`; if `ν` is ergodic, it
is almost everywhere equal to `h_ν(T)`. -/
theorem brinKatok {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {T : X → X} {ν : ProbabilityMeasure X} (hν : ν ∈ invariantProbabilities T) :
    (∀ᵐ x ∂(ν : Measure X), lowerLocalEntropy ν T x = upperLocalEntropy ν T x) ∧
      (∀ᵐ x ∂(ν : Measure X), lowerLocalEntropy ν T (T x) = lowerLocalEntropy ν T x) ∧
      ∫⁻ x, lowerLocalEntropy ν T x ∂(ν : Measure X) = measureEntropy (ν : Measure X) T ∧
      (Ergodic T (ν : Measure X) →
        ∀ᵐ x ∂(ν : Measure X), lowerLocalEntropy ν T x = measureEntropy (ν : Measure X) T) :=
  have hT := mem_invariantProbabilities.1 hν
  ⟨hT.lowerLocalEntropy_ae_eq_upperLocalEntropy, hT.lowerLocalEntropy_comp_ae_eq,
    hT.lintegral_lowerLocalEntropy, fun hE ↦ hE.ae_lowerLocalEntropy_eq_measureEntropy⟩

end TauCeti
