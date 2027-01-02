/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.FinitePartition
public import TauCeti.MeasureTheory.Measure.Regular
import TauCeti.InformationTheory.PartitionEntropy.SmallAtoms
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Entropy rates of partitions with shrinking atoms

Let `X` be a compact uniform space whose open sets are measurable, and let `μ` be a weakly regular
probability measure on `X`. For a map preserving `μ`, the entropy rates of any sequence of finite
measurable partitions whose atoms become uniformly small converge to the full measure entropy. The
partitions need not refine one another.

* `MeasureTheory.MeasurePreserving.tendsto_partitionEntropyRate_of_small_atoms`: entropy
  rates for shrinking atoms converge to Kolmogorov–Sinai entropy.
* `MeasureTheory.MeasurePreserving.tendsto_partitionEntropyRate_of_diam_le`: the version for
  pseudometric spaces, with diameter bounds converging to zero.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory*, 2023, Proposition 4.5.
-/

public section

open Filter Set TauCeti
open scoped ENNReal Topology Uniformity

namespace MeasureTheory.MeasurePreserving

section UniformSpace

variable {X : Type*} [UniformSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [μ.WeaklyRegular]

/-- Let `X` be a compact uniform space whose open sets are measurable, and let `T` preserve a weakly
regular probability measure on `X`. The entropy rates of arbitrarily chosen finite measurable
partitions with shrinking atoms converge to the full Kolmogorov–Sinai entropy. In a pseudometric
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
  have hcond := ha.tendsto_conditionalPartitionEntropy_of_small_atoms (μ := μ) hb hsmall
  have hlim : Tendsto (fun n ↦ c + conditionalPartitionEntropy μ a (b n)) atTop (𝓝 c) := by
    simpa only [add_zero] using tendsto_const_nhds.add hcond
  filter_upwards [(tendsto_order.1 hlim).2 _ hca] with n hn
  by_contra! hle
  exact hn.not_ge ((partitionEntropyRate_le_add_conditionalPartitionEntropy hT ha (hb n)).trans
    (add_le_add hle le_rfl))

end UniformSpace

/-- Let `X` be a compact pseudometric space whose open sets are measurable, and let `T` preserve a
weakly regular probability measure on `X`. If the diameters of all atoms of the `n`th finite
measurable partition are bounded by `δ n` and `δ n → 0`, the entropy rates converge to the full
measure entropy. -/
theorem tendsto_partitionEntropyRate_of_diam_le {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.WeaklyRegular] {T : X → X} (hT : MeasurePreserving T μ μ)
    {B : ℕ → Type*} [∀ n, Finite (B n)] [∀ n, MeasurableSpace (B n)]
    [∀ n, MeasurableSingletonClass (B n)] {b : ∀ n, X → B n} (hb : ∀ n, Measurable (b n))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hdiam : ∀ n i, Metric.diam (b n ⁻¹' {i}) ≤ δ n) :
    Tendsto (fun n ↦ partitionEntropyRate μ T (b n)) atTop (𝓝 (measureEntropy μ T)) := by
  refine hT.tendsto_partitionEntropyRate_of_small_atoms hb fun U hU ↦ ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.uniformity_basis_dist.mem_iff.1 hU
  filter_upwards [(tendsto_order.1 hδ).2 ε hε] with n hn x y hxy
  exact hεU (Metric.dist_lt_of_forall_diam_preimage_singleton_lt
    (fun i ↦ (hdiam n i).trans_lt hn) hxy)

end MeasureTheory.MeasurePreserving
