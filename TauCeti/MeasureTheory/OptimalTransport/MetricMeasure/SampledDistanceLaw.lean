/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Distance
public import TauCeti.Topology.MetricSpace.DistanceMatrix
import TauCeti.MeasureTheory.Constructions.Pi.ApproximateDomination
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.LowerBounds

/-!
# The law of the distances between sampled points

Sample `k` independent points from a probability measure `μ` on a pseudometric space and record
their mutual distances. The law of this random `k × k` matrix,
`MeasureTheory.ProbabilityMeasure.sampledDistanceLaw k μ`, depends on the space only through its
distance and `μ`, so it can be compared between different spaces without embedding them in a common
one.

It is a continuous function of the measured space. For spaces with a countable base whose open sets
are measurable, the law of `k` sampled points changes, in the Lévy–Prokhorov distance, by at most
`k` times the Gromov–Prokhorov distance of the measures. The proof transports the Lévy–Prokhorov
condition from one sampled point to `k` independent ones, one coordinate at a time, and uses that
distances change by at most `2 * r` when both points move by at most `r`. Hence Gromov–Prokhorov
convergence, and in particular Gromov–Hausdorff–Prokhorov convergence, implies weak convergence of
the laws of the sampled distances.

These laws ignore the points outside the support of the measure: an isometry which is not onto
preserves them, so they do not determine the class of a space for the Gromov–Hausdorff–Prokhorov
distance.

## Main definitions

* `MeasureTheory.ProbabilityMeasure.sampledDistanceLaw k μ`: the law of the distance matrix
  `TauCeti.distanceMatrix` of `k` independent points with law `μ`.

## Main results

* `MeasureTheory.ProbabilityMeasure.sampledDistanceLaw_map`: isometries preserve the sampled laws.
* `MeasureTheory.ProbabilityMeasure.levyProkhorovEDist_sampledDistanceLaw_le`: the Lipschitz bound.
* `MeasureTheory.ProbabilityMeasure.tendsto_sampledDistanceLaw_of_tendsto_gromovProkhorovEDist` and
  `MeasureTheory.ProbabilityMeasure.tendsto_sampledDistanceLaw_of_tendsto_ghpEDist`: convergence.

## References

* A. Greven, P. Pfaffelhuber and A. Winter, *Convergence in distribution of random metric measure
  spaces (Λ-coalescent measure trees)*, Probab. Theory Related Fields 145 (2009), 285--322,
  Definition 2.7, for the distance matrix distribution, there for an infinite sample, and Theorem 5,
  (a) ⇒ (b), for its continuity in the Gromov–Prokhorov metric.
* G. Miermont, *Tessellations of random maps of arbitrary genus*, Ann. Sci. Éc. Norm. Supér. 42
  (2009), 725--781, §6.5, Proposition 10, for spaces marked by independent samples and their
  continuity for the Gromov–Hausdorff–Prokhorov distance.
* See also random-trees-lean v1.0.1, `BGW/MetricMeasure/SampledDistanceLaw.lean`, whose sampled law
  is defined in the same way, and `BGW/MetricMeasure/SampledDistanceContinuity.lean`, for its
  continuity on classes of compact spaces. The Lipschitz bound here is proved differently.
-/

public section

noncomputable section

open TauCeti MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace Y]

/-- The law of the matrix of distances between `k` independent points with law `μ`. This is meant
for spaces where the distance matrix is a.e.-measurable, for instance when open sets are measurable
and the topology has a countable base. Otherwise the value is an arbitrary point mass, by the
convention of `MeasureTheory.Measure.map`. -/
def sampledDistanceLaw (k : ℕ) (μ : ProbabilityMeasure X) :
    ProbabilityMeasure (Fin k → Fin k → ℝ) :=
  (ProbabilityMeasure.pi fun _ : Fin k ↦ μ).map distanceMatrix

/-- The sampled distance law is the image of the product measure under the distance matrix. -/
@[simp]
theorem toMeasure_sampledDistanceLaw (k : ℕ) (μ : ProbabilityMeasure X) :
    (μ.sampledDistanceLaw k : Measure (Fin k → Fin k → ℝ)) =
      (Measure.pi fun _ : Fin k ↦ (μ : Measure X)).map distanceMatrix := by
  rw [sampledDistanceLaw, toMeasure_map, toMeasure_pi]

/-- For at most one sampled point, the distance matrix is almost surely zero. -/
theorem toMeasure_sampledDistanceLaw_of_le_one {k : ℕ} (hk : k ≤ 1) (μ : ProbabilityMeasure X) :
    (μ.sampledDistanceLaw k : Measure (Fin k → Fin k → ℝ)) = Measure.dirac 0 := by
  have := Fin.subsingleton_iff_le_one.2 hk
  have : (distanceMatrix : (Fin k → X) → _) = fun _ ↦ 0 :=
    funext distanceMatrix_eq_zero_of_subsingleton
  rw [toMeasure_sampledDistanceLaw, this, Measure.map_const, measure_univ, one_smul]

/-- The image of `μ` under an isometry, onto or not, has the same sampled distance laws as `μ`. -/
theorem sampledDistanceLaw_map [SecondCountableTopology Y] [OpensMeasurableSpace Y]
    (k : ℕ) (μ : ProbabilityMeasure X) {T : X → Y} (hT : Isometry T)
    (hTm : AEMeasurable T (μ : Measure X)) :
    (μ.map T).sampledDistanceLaw k = μ.sampledDistanceLaw k := by
  have hpi : (Measure.pi fun _ : Fin k ↦ (μ : Measure X)).map (fun x i ↦ T (x i)) =
      Measure.pi fun _ : Fin k ↦ (μ : Measure X).map T := Measure.pi_map_pi fun _ ↦ hTm
  have hTk : AEMeasurable (fun (x : Fin k → X) i ↦ T (x i))
      (Measure.pi fun _ ↦ (μ : Measure X)) :=
    .of_eval fun i ↦
      hTm.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  apply toMeasure_injective
  rw [toMeasure_sampledDistanceLaw, toMeasure_sampledDistanceLaw, toMeasure_map, ← hpi,
    AEMeasurable.map_map_of_aemeasurable continuous_distanceMatrix.aemeasurable hTk]
  exact Measure.map_congr (.of_forall fun x ↦ hT.distanceMatrix_comp x)

variable [SecondCountableTopology X] [OpensMeasurableSpace X] [SecondCountableTopology Y]
  [OpensMeasurableSpace Y]

/-- One half of the Lévy–Prokhorov condition between two sampled distance laws, from the same half
of the condition between the measures across a metric coupling. -/
private theorem sampledDistanceLaw_le_thickening_add {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f)
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {δ : ℝ≥0∞}
    (h : ∀ A, MeasurableSet A → (μ : Measure X) A ≤ (ν : Measure Y) {y | ∃ x ∈ A, f x y < δ} + δ)
    {k : ℕ} {ε : ℝ≥0∞} (hε : ε ≠ ∞) (h₂ : 2 * δ < ε) (hk : k * δ ≤ ε)
    (B : Set (Fin k → Fin k → ℝ)) :
    (μ.sampledDistanceLaw k : Measure _) B ≤
      (ν.sampledDistanceLaw k : Measure _) (thickening ε.toReal B) + ε := by
  have hX : Measurable (distanceMatrix : (Fin k → X) → _) := continuous_distanceMatrix.measurable
  have hY : Measurable (distanceMatrix : (Fin k → Y) → _) := continuous_distanceMatrix.measurable
  -- enlarge `B` to an open set, so that the product bound applies
  have hr : ε - 2 * δ ≠ ∞ := ENNReal.sub_ne_top hε
  set U := thickening (ε - 2 * δ).toReal B with hU
  have hBU : B ⊆ U := self_subset_thickening (ENNReal.toReal_pos (tsub_pos_of_lt h₂).ne' hr) B
  have hpi := Measure.pi_le_pi_setOf_exists_add_sum (ι := Fin k) (μ := fun _ ↦ (μ : Measure X))
    (ν := fun _ ↦ (ν : Measure Y)) (R := fun _ x y ↦ f x y < δ) (ε := fun _ ↦ δ)
    (fun _ x ↦ by simpa using hf.isOpen_setOf_exists_lt {x} δ) (fun _ A hA ↦ h A hA.measurableSet)
    (isOpen_thickening.preimage continuous_distanceMatrix : IsOpen (distanceMatrix ⁻¹' U))
  rw [toMeasure_sampledDistanceLaw, toMeasure_sampledDistanceLaw,
    Measure.map_apply hY isOpen_thickening.measurableSet]
  calc _ ≤ (Measure.pi fun _ : Fin k ↦ (μ : Measure X)).map distanceMatrix U :=
        measure_mono hBU
    _ = _ := Measure.map_apply hX isOpen_thickening.measurableSet
    _ ≤ _ := hpi.trans (add_le_add (measure_mono ?_) (by simpa using hk))
  rintro y ⟨x, hx, hxy⟩
  rw [mem_preimage, hU, thickening_toReal_eq_setOf_exists_edist_lt hr] at hx
  rw [mem_preimage, thickening_toReal_eq_setOf_exists_edist_lt hε]
  obtain ⟨M, hM, hxM⟩ := hx
  refine ⟨M, hM, ?_⟩
  calc edist (distanceMatrix y) M
      ≤ edist (distanceMatrix x) (distanceMatrix y) + edist (distanceMatrix x) M :=
        edist_triangle_left _ _ _
    _ < 2 * δ + (ε - 2 * δ) :=
        have h' := hf.edist_distanceMatrix_le fun i ↦ (hxy i).le
        ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top h₂.ne_top h') h' hxM
    _ = ε := add_tsub_cancel_of_le h₂.le

/-- **The law of `k` sampled points is `k`-Lipschitz** from the Gromov–Prokhorov distance to the
Lévy–Prokhorov distance on matrices with the supremum distance. For `k ≤ 1` the left side is zero,
because both laws are the point mass at the zero matrix. -/
theorem levyProkhorovEDist_sampledDistanceLaw_le (k : ℕ) (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) :
    levyProkhorovEDist (μ.sampledDistanceLaw k : Measure (Fin k → Fin k → ℝ))
      (ν.sampledDistanceLaw k) ≤ k * gromovProkhorovEDist (μ : Measure X) (ν : Measure Y) := by
  rcases Nat.lt_or_ge 1 k with hk | hk
  · refine levyProkhorovEDist_le_of_forall_le _ _ _ fun ε B hε hεt _ ↦ ?_
    have hk0 : (k : ℝ≥0∞) ≠ 0 := by positivity
    obtain ⟨δ, hδ, hδε⟩ := exists_between
      ((ENNReal.lt_div_iff_mul_lt (.inl hk0) (.inl (by simp))).2 (by rwa [mul_comm]))
    have hkδ : k * δ < ε := ENNReal.mul_lt_of_lt_div' hδε
    have h₂ : 2 * δ < ε := lt_of_le_of_lt (by gcongr; exact_mod_cast hk) hkδ
    obtain ⟨f, hf, h, -⟩ := exists_isMetricCoupling_of_gromovProkhorovEDist_lt hδ
    exact sampledDistanceLaw_le_thickening_add hf h hεt.ne h₂ hkδ.le B
  · rw [toMeasure_sampledDistanceLaw_of_le_one hk, toMeasure_sampledDistanceLaw_of_le_one hk,
      levyProkhorovEDist_self]
    exact zero_le

/-- Measures at Gromov–Prokhorov distance zero have the same sampled distance laws. -/
theorem sampledDistanceLaw_eq_of_gromovProkhorovEDist_eq_zero (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) (h : gromovProkhorovEDist (μ : Measure X) (ν : Measure Y) = 0)
    (k : ℕ) : μ.sampledDistanceLaw k = ν.sampledDistanceLaw k := by
  have hle := levyProkhorovEDist_sampledDistanceLaw_le k μ ν
  rw [h, mul_zero, nonpos_iff_eq_zero] at hle
  exact toMeasure_injective (eq_of_levyProkhorovEDist_eq_zero hle)

/-- If measured spaces converge for the Gromov–Prokhorov distance, the laws of the distances between
`k` sampled points converge weakly. -/
theorem tendsto_sampledDistanceLaw_of_tendsto_gromovProkhorovEDist {ι : Type*} {l : Filter ι}
    {X : ι → Type*} [∀ n, PseudoMetricSpace (X n)] [∀ n, SecondCountableTopology (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, OpensMeasurableSpace (X n)]
    (μ : ∀ n, ProbabilityMeasure (X n)) (ν : ProbabilityMeasure Y)
    (h : Tendsto (fun n ↦ gromovProkhorovEDist (μ n : Measure (X n)) (ν : Measure Y)) l (𝓝 0))
    (k : ℕ) :
    Tendsto (fun n ↦ (μ n).sampledDistanceLaw k) l (𝓝 (ν.sampledDistanceLaw k)) := by
  rw [LevyProkhorov.probabilityMeasureHomeomorph.isInducing.tendsto_nhds_iff,
    tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
    fun n ↦ (LevyProkhorov.edist_probabilityMeasure_def _ _).trans_le
      (levyProkhorovEDist_sampledDistanceLaw_le k (μ n) ν)
  simpa using ENNReal.Tendsto.const_mul h (.inr (ENNReal.natCast_ne_top k))

/-- If measured spaces converge for the Gromov–Hausdorff–Prokhorov distance, the laws of the
distances between `k` sampled points converge weakly. -/
theorem tendsto_sampledDistanceLaw_of_tendsto_ghpEDist {ι : Type*} {l : Filter ι}
    {X : ι → Type*} [∀ n, PseudoMetricSpace (X n)] [∀ n, SecondCountableTopology (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, OpensMeasurableSpace (X n)]
    (μ : ∀ n, ProbabilityMeasure (X n)) (ν : ProbabilityMeasure Y)
    (h : Tendsto (fun n ↦ ghpEDist (μ n : Measure (X n)) (ν : Measure Y)) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun n ↦ (μ n).sampledDistanceLaw k) l (𝓝 (ν.sampledDistanceLaw k)) :=
  tendsto_sampledDistanceLaw_of_tendsto_gromovProkhorovEDist μ ν
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun _ ↦ gromovProkhorovEDist_le_ghpEDist _ _) k

/-- On a fixed space, the sampled distance law depends continuously on the measure. -/
@[fun_prop]
theorem continuous_sampledDistanceLaw (k : ℕ) :
    Continuous (sampledDistanceLaw k : ProbabilityMeasure X → _) :=
  (continuous_map continuous_distanceMatrix).comp
    (continuous_pi.comp (_root_.continuous_pi fun _ ↦ continuous_id))

end MeasureTheory.ProbabilityMeasure

/-- Measured-isometric spaces have the same sampled distance laws. -/
theorem TauCeti.AreMeasuredIsometric.sampledDistanceLaw_eq {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (h : AreMeasuredIsometric (μ : Measure X) (ν : Measure Y)) (k : ℕ) :
    μ.sampledDistanceLaw k = ν.sampledDistanceLaw k := by
  obtain ⟨e, he⟩ := areMeasuredIsometric_iff.1 h
  have : μ.map e = ν := ProbabilityMeasure.toMeasure_injective he.map_eq
  rw [← this, μ.sampledDistanceLaw_map k e.isometry he.aemeasurable]
