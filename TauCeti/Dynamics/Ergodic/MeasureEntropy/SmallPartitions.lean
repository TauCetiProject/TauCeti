/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.FinitePartition
import TauCeti.InformationTheory.PartitionEntropy.Mismatch
import TauCeti.MeasureTheory.Measure.Regular
import TauCeti.Topology.UniformSpace.Compact
import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Entropy rates of partitions with shrinking atoms

For a measure-preserving map on a compact uniform space, the entropy rates of any sequence
of finite measurable partitions whose atoms become uniformly small converge to the full
measure entropy. The partitions need not refine one another.

## Main result

* `TauCeti.tendsto_partitionEntropyRate_of_small_atoms`: entropy rates of partitions with
  shrinking atoms tend to the Kolmogorov–Sinai entropy.
* `TauCeti.tendsto_partitionEntropyRate_of_diam_le`: the metric-space version with
  diameter bounds converging to zero.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory*, 2023, Proposition 4.5.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology Uniformity

namespace TauCeti

section UniformSpace

variable {X A : Type*} [UniformSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.WeaklyRegular]
  [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- For every measurable finite label and every positive error tolerance, there is an
entourage such that any label with atoms small for that entourage can be relabeled to
agree with the original label outside a set of measure at most the tolerance. -/
theorem exists_mem_uniformity_relabel_measure_ne_le [Nonempty A] {a : X → A}
    (ha : Measurable a) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ U ∈ 𝓤 X, ∀ {B : Type*} (b : X → B), (∀ x y, b x = b y → (x, y) ∈ U) →
      ∃ g : B → A, μ {x | a x ≠ g (b x)} ≤ ε := by
  classical
  let := Fintype.ofFinite A
  obtain ⟨F, hFc, hFa, hμF⟩ := ha.exists_isClosed_measure_compl_iUnion_le (μ := μ) hε
  have hdisj : Pairwise (Disjoint on F) := fun i j hij ↦
    disjoint_left.2 fun _ hx hy ↦ hij ((hFa i hx).symm.trans (hFa j hy))
  obtain ⟨U, hU, hUdisj⟩ :=
    exists_mem_uniformity_disjoint_image (fun i ↦ (hFc i).isCompact) hFc hdisj
  refine ⟨U, hU, fun {B} b hb ↦ ?_⟩
  let G := ⋃ i, F i
  have hf : FactorsThrough (fun x : G ↦ a x) (fun x : G ↦ b x) := by
    intro x y hxy
    obtain ⟨i, hi⟩ := mem_iUnion.1 x.property
    obtain ⟨j, hj⟩ := mem_iUnion.1 y.property
    have hij : i = j := by
      by_contra h
      exact disjoint_left.1 (hUdisj h)
        (SetRel.mem_image.2 ⟨x, hi, hb x y hxy⟩)
        (SetRel.mem_image.2 ⟨y, hj, refl_mem_uniformity hU⟩)
    exact (hFa i hi).trans (hij.trans (hFa j hj).symm)
  refine ⟨Function.extend (fun x : G ↦ b x) (fun x : G ↦ a x)
    (fun _ ↦ Classical.arbitrary A), (measure_mono ?_).trans hμF⟩
  exact fun x hx hxG ↦ hx (hf.extend_apply (fun _ ↦ Classical.arbitrary A) ⟨x, hxG⟩).symm

omit [IsFiniteMeasure μ]

variable [IsProbabilityMeasure μ]

/-- The conditional entropy of a finite label given a sequence of finite labels with
shrinking atoms tends to zero. The finite target alphabets may vary along the sequence. -/
theorem tendsto_conditionalPartitionEntropy_of_small_atoms {a : X → A} (ha : Measurable a)
    {B : ℕ → Type*} [∀ n, Finite (B n)] [∀ n, MeasurableSpace (B n)]
    [∀ n, MeasurableSingletonClass (B n)] {b : ∀ n, X → B n} (hb : ∀ n, Measurable (b n))
    (hsmall : ∀ U ∈ 𝓤 X, ∀ᶠ n in atTop, ∀ x y, b n x = b n y → (x, y) ∈ U) :
    Tendsto (fun n ↦ conditionalPartitionEntropy μ a (b n)) atTop (𝓝 0) := by
  classical
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have : Nonempty A := ⟨a x₀⟩
  -- Choose the best approximation to `a` through each of the finitely many relabelings.
  have hmin (n : ℕ) : ∃ g : B n → A, ∀ k : B n → A,
      μ {x | a x ≠ g (b n x)} ≤ μ {x | a x ≠ k (b n x)} := by
    obtain ⟨g, -, hg⟩ := Set.exists_min_image (univ : Set (B n → A))
      (fun k ↦ μ {x | a x ≠ k (b n x)}) Set.finite_univ univ_nonempty
    exact ⟨g, fun k ↦ hg k (mem_univ _)⟩
  choose g hg using hmin
  have herror : Tendsto (fun n ↦ μ {x | a x ≠ g n (b n x)}) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun _ hc ↦ (not_lt_zero hc).elim, fun c hc ↦ ?_⟩
    obtain ⟨ε, hε, hεc⟩ := exists_between hc
    obtain ⟨U, hU, happrox⟩ := exists_mem_uniformity_relabel_measure_ne_le (μ := μ) ha hε.ne'
    filter_upwards [hsmall U hU] with n hn
    obtain ⟨k, hk⟩ := happrox (b n) hn
    exact ((hg n k).trans hk).trans_lt hεc
  have hreal : Tendsto (fun n ↦ μ.real {x | a x ≠ g n (b n x)}) atTop (𝓝 0) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp herror
  have hgm (n : ℕ) : Measurable (g n ∘ b n) := (measurable_of_countable _).comp (hb n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_countablePartitionEntropy_mismatchLabel ha hgm hreal) (fun _ ↦ zero_le) ?_
  exact fun n ↦ (conditionalPartitionEntropy_le_comp a (hb n) (g n)).trans
    (conditionalPartitionEntropy_le_countablePartitionEntropy_mismatchLabel ha (hgm n))

/-- For a measure-preserving map, the entropy rates of arbitrarily chosen finite measurable
partitions with shrinking atoms converge to the full Kolmogorov–Sinai entropy. In a metric
space the shrinking condition holds when the mesh of the partitions tends to zero. -/
theorem tendsto_partitionEntropyRate_of_small_atoms {T : X → X}
    (hT : MeasurePreserving T μ μ) {B : ℕ → Type*} [∀ n, Finite (B n)]
    [∀ n, MeasurableSpace (B n)] [∀ n, MeasurableSingletonClass (B n)]
    {b : ∀ n, X → B n} (hb : ∀ n, Measurable (b n))
    (hsmall : ∀ U ∈ 𝓤 X, ∀ᶠ n in atTop, ∀ x y, b n x = b n y → (x, y) ∈ U) :
    Tendsto (fun n ↦ partitionEntropyRate μ T (b n)) atTop (𝓝 (measureEntropy μ T)) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ .of_forall fun n ↦
    (partitionEntropyRate_le_measureEntropy_of_finite T (hb n)).trans_lt hc⟩
  rw [measureEntropy_eq_iSup_fin hT] at hc
  simp only [lt_iSup_iff] at hc
  obtain ⟨k, a, ha, hca⟩ := hc
  have hcond := tendsto_conditionalPartitionEntropy_of_small_atoms (μ := μ) ha hb hsmall
  have hlim : Tendsto (fun n ↦ c + conditionalPartitionEntropy μ a (b n)) atTop (𝓝 c) := by
    simpa only [add_zero] using tendsto_const_nhds.add hcond
  filter_upwards [(tendsto_order.1 hlim).2 _ hca] with n hn
  by_contra! hle
  exact hn.not_ge ((partitionEntropyRate_le_add_conditionalPartitionEntropy hT ha (hb n)).trans
    (add_le_add hle le_rfl))

end UniformSpace

/-- If the diameters of all atoms of the `n`th partition are bounded by `δ n` and `δ n → 0`,
the entropy rates converge to the full measure entropy. -/
theorem tendsto_partitionEntropyRate_of_diam_le {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.WeaklyRegular] {T : X → X} (hT : MeasurePreserving T μ μ)
    {B : ℕ → Type*} [∀ n, Finite (B n)] [∀ n, MeasurableSpace (B n)]
    [∀ n, MeasurableSingletonClass (B n)] {b : ∀ n, X → B n} (hb : ∀ n, Measurable (b n))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hdiam : ∀ n i, Metric.diam (b n ⁻¹' {i}) ≤ δ n) :
    Tendsto (fun n ↦ partitionEntropyRate μ T (b n)) atTop (𝓝 (measureEntropy μ T)) := by
  refine tendsto_partitionEntropyRate_of_small_atoms hT hb fun U hU ↦ ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.uniformity_basis_dist.mem_iff.1 hU
  filter_upwards [(tendsto_order.1 hδ).2 ε hε] with n hn x y hxy
  apply hεU
  have hx : x ∈ b n ⁻¹' {b n x} := rfl
  have hy : y ∈ b n ⁻¹' {b n x} := hxy.symm
  have hbounded : Bornology.IsBounded (b n ⁻¹' {b n x}) :=
    isCompact_univ.isBounded.subset (subset_univ _)
  exact ((Metric.dist_le_diam_of_mem hbounded hx hy).trans (hdiam n _)).trans_lt hn

end TauCeti
