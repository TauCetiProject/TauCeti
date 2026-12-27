/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import TauCeti.Analysis.PositiveDefinite.Kernel.Gaussian
public import TauCeti.Analysis.PositiveDefinite.Kernel.MaximumMeanDiscrepancy

/-!
# Weak convergence and the maximum mean discrepancy

Let `k` be a continuous positive-definite kernel with bounded diagonal on a second-countable space.
Its feature map `Φ` is a bounded continuous function with values in the Kolmogorov space of `k`, so
the mean embedding `μ ↦ ∫ Φ dμ` is continuous for the weak topology on finite measures, and weak
convergence `μᵢ → μ` implies `MMD(μᵢ, μ) → 0`.

Conversely, let `X` be metrizable and let the mean embedding be injective at `μ`: no other
probability measure has the mean embedding of `μ`. Then a tight family with `MMD(μᵢ, μ) → 0`
converges weakly to `μ`. By Prokhorov's theorem the family stays in a compact set, and every cluster
point has the mean embedding of `μ` by the first part. Tightness is automatic on a compact space,
where the MMD of a universal kernel metrizes weak convergence.

The index set carries an arbitrary filter, so the results cover sequences and also limits in a
continuous parameter, such as a time or a step size.

## Main results

* `Matrix.PosSemidef.continuous_kernelMeanEmbedding_finiteMeasure` and
  `Matrix.PosSemidef.continuous_kernelMeanEmbedding`: the mean embedding is continuous for the weak
  topology on finite measures and on probability measures.
* `Matrix.PosSemidef.tendsto_mmd_of_tendsto_finiteMeasure` and
  `Matrix.PosSemidef.tendsto_mmd_of_tendsto`: weak convergence implies convergence in MMD.
* `Matrix.PosSemidef.tendsto_of_tendsto_mmd`: the converse for tight families.
* `Matrix.PosSemidef.tendsto_mmd_iff`: the equivalence for tight families.
* `Matrix.PosSemidef.tendsto_mmd_iff_of_isUniversalKernel`: the equivalence on a compact space.
* `TauCeti.tendsto_mmd_exp_neg_mul_sq_norm_iff`: the equivalence for Gaussian kernels.

## References

* A. Berlinet and C. Thomas-Agnan, *Reproducing Kernel Hilbert Spaces in Probability and
  Statistics*, Kluwer, 2004, Theorem 101, p. 217.
* B. K. Sriperumbudur, *On the optimal estimation of probability measures in weak and strong
  topologies*, Bernoulli 22 (2016), 1839--1893.
-/

public section

open Filter Function MeasureTheory Topology
open scoped InnerProductSpace

namespace Matrix.PosSemidef

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {k : X → X → ℝ} {C : ℝ}

section Continuous

variable [SecondCountableTopology X] [OpensMeasurableSpace X]

/-- **The mean embedding is continuous for the weak topology** on finite measures, if the kernel is
continuous with bounded diagonal. -/
theorem continuous_kernelMeanEmbedding_finiteMeasure (hk : Matrix.PosSemidef k)
    (hkc : Continuous (uncurry k)) (hC : ∀ x, k x x ≤ C) :
    Continuous fun μ : FiniteMeasure X ↦ hk.kernelMeanEmbedding (μ : Measure X) := by
  -- The feature map is a bounded continuous function with values in the Kolmogorov space.
  simp only [kernelMeanEmbedding_def]
  exact FiniteMeasure.continuous_integral (BoundedContinuousFunction.ofNormedAddCommGroup _
    (hk.continuous_kolmogorovFeature hkc) √C
    fun x ↦ (hk.norm_kolmogorovFeature x).trans_le (Real.sqrt_le_sqrt (hC x)))

/-- **The mean embedding is continuous for the weak topology** on probability measures, if the
kernel is continuous with bounded diagonal. -/
theorem continuous_kernelMeanEmbedding (hk : Matrix.PosSemidef k)
    (hkc : Continuous (uncurry k)) (hC : ∀ x, k x x ≤ C) :
    Continuous fun μ : ProbabilityMeasure X ↦ hk.kernelMeanEmbedding (μ : Measure X) :=
  (hk.continuous_kernelMeanEmbedding_finiteMeasure hkc hC).comp
    ProbabilityMeasure.toFiniteMeasure_continuous

variable {ι : Type*} {l : Filter ι}

/-- **Weak convergence of finite measures implies convergence in MMD**, for a continuous kernel
with bounded diagonal. -/
theorem tendsto_mmd_of_tendsto_finiteMeasure {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k)) (hC : ∀ x, k x x ≤ C)
    (h : Tendsto μs l (𝓝 μ)) : Tendsto (fun i ↦ hk.mmd (μs i) μ) l (𝓝 0) := by
  simp only [mmd_def]
  exact tendsto_iff_norm_sub_tendsto_zero.mp
    (((hk.continuous_kernelMeanEmbedding_finiteMeasure hkc hC).tendsto μ).comp h)

/-- **Weak convergence of probability measures implies convergence in MMD**, for a continuous
kernel with bounded diagonal. -/
theorem tendsto_mmd_of_tendsto {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k)) (hC : ∀ x, k x x ≤ C)
    (h : Tendsto μs l (𝓝 μ)) : Tendsto (fun i ↦ hk.mmd (μs i) μ) l (𝓝 0) :=
  hk.tendsto_mmd_of_tendsto_finiteMeasure hkc hC
    ((ProbabilityMeasure.toFiniteMeasure_continuous.tendsto μ).comp h)

end Continuous

section Tight

variable [SecondCountableTopology X] [TopologicalSpace.MetrizableSpace X] [BorelSpace X] {ι : Type*}
  {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}

/-- **A tight family that converges in MMD converges weakly**, if the kernel is continuous with
bounded diagonal and `μ` is the only probability measure with its mean embedding. -/
theorem tendsto_of_tendsto_mmd (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k))
    (hC : ∀ x, k x x ≤ C)
    (hinj : ∀ ν : ProbabilityMeasure X,
      hk.kernelMeanEmbedding (ν : Measure X) = hk.kernelMeanEmbedding (μ : Measure X) → ν = μ)
    (ht : IsTightMeasureSet (Set.range fun i ↦ (μs i : Measure X)))
    (h : Tendsto (fun i ↦ hk.mmd (μs i) μ) l (𝓝 0)) : Tendsto μs l (𝓝 μ) := by
  have hK : IsCompact (closure (Set.range μs)) := by
    refine isCompact_closure_of_isTightMeasureSet (ht.subset ?_)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  refine hK.tendsto_nhds_of_unique_mapClusterPt
    (.of_forall fun i ↦ subset_closure ⟨i, rfl⟩) fun ν _ hν ↦ hinj ν ?_
  -- Along an ultrafilter the family converges weakly to `ν`, hence in MMD to `ν` and to `μ`.
  obtain ⟨U, hU, hνU⟩ := mapClusterPt_iff_ultrafilter.mp hν
  have h₁ := ((hk.continuous_kernelMeanEmbedding hkc hC).tendsto ν).comp hνU
  simp only [mmd_def] at h
  exact tendsto_nhds_unique h₁ (tendsto_iff_norm_sub_tendsto_zero.mpr (h.mono_left hU))

/-- **The MMD metrizes weak convergence on tight families**, if the kernel is continuous with
bounded diagonal and `μ` is the only probability measure with its mean embedding. -/
theorem tendsto_mmd_iff (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k))
    (hC : ∀ x, k x x ≤ C)
    (hinj : ∀ ν : ProbabilityMeasure X,
      hk.kernelMeanEmbedding (ν : Measure X) = hk.kernelMeanEmbedding (μ : Measure X) → ν = μ)
    (ht : IsTightMeasureSet (Set.range fun i ↦ (μs i : Measure X))) :
    Tendsto (fun i ↦ hk.mmd (μs i) μ) l (𝓝 0) ↔ Tendsto μs l (𝓝 μ) :=
  ⟨hk.tendsto_of_tendsto_mmd hkc hC hinj ht, hk.tendsto_mmd_of_tendsto hkc hC⟩

end Tight

/-- **On a compact metrizable space the MMD of a continuous universal kernel metrizes weak
convergence** of probability measures. -/
theorem tendsto_mmd_iff_of_isUniversalKernel [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [BorelSpace X] {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (hk : Matrix.PosSemidef k)
    (hkc : Continuous (uncurry k)) (hku : TauCeti.IsUniversalKernel k) :
    Tendsto (fun i ↦ hk.mmd (μs i) μ) l (𝓝 0) ↔ Tendsto μs l (𝓝 μ) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : SecondCountableTopology X := inferInstance
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hkc.comp (continuous_id.prodMk continuous_id)).continuousOn
  refine hk.tendsto_mmd_iff hkc (C := C) (fun x ↦ (le_abs_self _).trans (hC x (Set.mem_univ x)))
    (fun ν hν ↦ ?_) ?_
  · have h : (ν : Measure X) = (μ : Measure X) := (hk.kernelMeanEmbedding_inj hkc hku).mp hν
    exact Subtype.ext h
  · exact isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε _ ↦
      ⟨Set.univ, isCompact_univ, by simp⟩

end Matrix.PosSemidef

namespace TauCeti

/-- **The MMD of a Gaussian kernel `exp (-c ‖x - y‖²)`, `0 < c`, metrizes weak convergence on tight
families** of Borel probability measures on a separable real inner product space. -/
theorem tendsto_mmd_exp_neg_mul_sq_norm_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {c : ℝ}
    (hc : 0 < c) {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure E}
    {μ : ProbabilityMeasure E} (ht : IsTightMeasureSet (Set.range fun i ↦ (μs i : Measure E))) :
    Tendsto (fun i ↦ (posSemidef_exp_neg_mul_sq_norm (V := E) hc.le).mmd (μs i) μ) l (𝓝 0) ↔
      Tendsto μs l (𝓝 μ) := by
  refine (posSemidef_exp_neg_mul_sq_norm (V := E) hc.le).tendsto_mmd_iff (by fun_prop) (C := 1)
    (by simp) (fun ν hν ↦ ?_) ht
  have h : (ν : Measure E) = (μ : Measure E) :=
    (kernelMeanEmbedding_exp_neg_mul_sq_norm_inj hc).mp hν
  exact Subtype.ext h

end TauCeti
