/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import TauCeti.Analysis.PositiveDefinite.Kernel.Gaussian
public import TauCeti.Analysis.PositiveDefinite.Kernel.MaximumMeanDiscrepancy
import TauCeti.Topology.Compactness.Compact

/-!
# Weak convergence and the maximum mean discrepancy

Let `k` be a continuous positive-definite kernel with bounded diagonal, on a second-countable space
or with a second-countable Kolmogorov space, as for every compact space. Its feature map `Φ` is a
bounded continuous function with values in the Kolmogorov space of `k`, so the mean embedding `μ ↦ ∫
Φ dμ` is continuous for the weak topology on finite measures, and weak convergence `μᵢ → μ` implies
`MMD(μᵢ, μ) → 0`.

Conversely, let `X` be a Hausdorff space and let the mean embedding be injective at `μ`: no other
probability measure has the mean embedding of `μ`. Then a tight family with `MMD(μᵢ, μ) → 0`
converges weakly to `μ`. By Prokhorov's theorem the family stays in a compact set, and every cluster
point has the mean embedding of `μ` by the first part. Tightness is automatic on a compact space,
where the MMD of a characteristic kernel, for instance a universal one, metrizes weak convergence.

The index set carries an arbitrary filter, so the results cover sequences and also limits in a
continuous parameter, such as a time or a step size.

## Main results

* `Matrix.PosSemidef.tendsto_mmd_of_tendsto_finiteMeasure` and
  `Matrix.PosSemidef.tendsto_mmd_of_tendsto`: weak convergence implies convergence in MMD.
* `Matrix.PosSemidef.tendsto_of_tendsto_mmd`: the converse for tight families.
* `Matrix.PosSemidef.tendsto_mmd_iff`: the equivalence for tight families.
* `Matrix.PosSemidef.tendsto_mmd_iff_of_compactSpace`: the equivalence on a compact space, and
  `Matrix.PosSemidef.tendsto_mmd_iff_of_isUniversalKernel` for a universal kernel.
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

variable [OpensMeasurableSpace X] {ι : Type*} {l : Filter ι}

/-- **Weak convergence of finite measures implies convergence in MMD**, for a continuous kernel
with bounded diagonal, if the space or the Kolmogorov space is second-countable. -/
theorem tendsto_mmd_of_tendsto_finiteMeasure {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    (hk : Matrix.PosSemidef k) [SecondCountableTopologyEither X hk.KolmogorovSpace]
    (hkc : Continuous (uncurry k)) (hC : ∀ x, k x x ≤ C)
    (h : Tendsto μs l (𝓝 μ)) : Tendsto (fun i ↦ hk.mmd (μs i) μ) l (𝓝 0) := by
  simp only [mmd_def]
  exact tendsto_iff_norm_sub_tendsto_zero.mp
    (((hk.continuous_kernelMeanEmbedding_finiteMeasure hkc hC).tendsto μ).comp h)

/-- **Weak convergence of probability measures implies convergence in MMD**, for a continuous
kernel with bounded diagonal, if the space or the Kolmogorov space is second-countable. -/
theorem tendsto_mmd_of_tendsto {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hk : Matrix.PosSemidef k) [SecondCountableTopologyEither X hk.KolmogorovSpace]
    (hkc : Continuous (uncurry k)) (hC : ∀ x, k x x ≤ C)
    (h : Tendsto μs l (𝓝 μ)) : Tendsto (fun i ↦ hk.mmd (μs i) μ) l (𝓝 0) :=
  hk.tendsto_mmd_of_tendsto_finiteMeasure hkc hC
    ((ProbabilityMeasure.toFiniteMeasure_continuous.tendsto μ).comp h)

end Continuous

section Tight

variable [T2Space X] [BorelSpace X] {ι : Type*} {l : Filter ι}
  {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}

/-- **A tight family that converges in MMD converges weakly** on a Hausdorff space, if the kernel is
continuous with bounded diagonal, the space or the Kolmogorov space is second-countable and `μ` is
the only probability measure with its mean embedding. -/
theorem tendsto_of_tendsto_mmd (hk : Matrix.PosSemidef k)
    [SecondCountableTopologyEither X hk.KolmogorovSpace] (hkc : Continuous (uncurry k))
    (hC : ∀ x, k x x ≤ C)
    (hinj : ∀ ν : ProbabilityMeasure X,
      hk.kernelMeanEmbedding (ν : Measure X) = hk.kernelMeanEmbedding (μ : Measure X) → ν = μ)
    (ht : IsTightMeasureSet (Set.range fun i ↦ (μs i : Measure X)))
    (h : Tendsto (fun i ↦ hk.mmd (μs i) μ) l (𝓝 0)) : Tendsto μs l (𝓝 μ) := by
  have hK : IsCompact (closure (Set.range μs)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa [Set.range] using ht)
  simp only [mmd_def] at h
  exact hK.tendsto_nhds_of_unique_preimage (hk.continuous_kernelMeanEmbedding hkc hC).continuousOn
    (fun ν _ ↦ hinj ν) (.of_forall fun i ↦ subset_closure ⟨i, rfl⟩)
    (tendsto_iff_norm_sub_tendsto_zero.mpr h)

/-- **For tight families, convergence in MMD to `μ` is weak convergence to `μ`** on a Hausdorff
space, if the kernel is continuous with bounded diagonal, the space or the Kolmogorov space is
second-countable and `μ` is the only probability measure with its mean embedding.
This is a criterion at the one measure `μ`. -/
theorem tendsto_mmd_iff (hk : Matrix.PosSemidef k)
    [SecondCountableTopologyEither X hk.KolmogorovSpace] (hkc : Continuous (uncurry k))
    (hC : ∀ x, k x x ≤ C)
    (hinj : ∀ ν : ProbabilityMeasure X,
      hk.kernelMeanEmbedding (ν : Measure X) = hk.kernelMeanEmbedding (μ : Measure X) → ν = μ)
    (ht : IsTightMeasureSet (Set.range fun i ↦ (μs i : Measure X))) :
    Tendsto (fun i ↦ hk.mmd (μs i) μ) l (𝓝 0) ↔ Tendsto μs l (𝓝 μ) :=
  ⟨hk.tendsto_of_tendsto_mmd hkc hC hinj ht, hk.tendsto_mmd_of_tendsto hkc hC⟩

/-- **On a compact Hausdorff space convergence in MMD to `μ` is weak convergence to `μ`**, if the
kernel is continuous and `μ` is the only probability measure with its mean embedding. If the mean
embedding is injective on probability measures (a characteristic kernel), this holds for every `μ`,
and the MMD metrizes weak convergence. -/
theorem tendsto_mmd_iff_of_compactSpace [CompactSpace X] (hk : Matrix.PosSemidef k)
    (hkc : Continuous (uncurry k))
    (hinj : ∀ ν : ProbabilityMeasure X,
      hk.kernelMeanEmbedding (ν : Measure X) = hk.kernelMeanEmbedding (μ : Measure X) → ν = μ) :
    Tendsto (fun i ↦ hk.mmd (μs i) μ) l (𝓝 0) ↔ Tendsto μs l (𝓝 μ) := by
  have := hk.secondCountableTopology_kolmogorovSpace hkc
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hkc.comp (continuous_id.prodMk continuous_id)).continuousOn
  exact hk.tendsto_mmd_iff hkc (C := C) (fun x ↦ (le_abs_self _).trans (hC x (Set.mem_univ x))) hinj
    .of_compactSpace

end Tight

/-- **On a compact Hausdorff space in which closed sets have outer approximations, for instance a
compact metrizable space, the MMD of a continuous universal kernel metrizes weak convergence** of
probability measures. -/
theorem tendsto_mmd_iff_of_isUniversalKernel [CompactSpace X] [T2Space X]
    [HasOuterApproxClosed X] [BorelSpace X] {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (hk : Matrix.PosSemidef k)
    (hkc : Continuous (uncurry k)) (hku : TauCeti.IsUniversalKernel k) :
    Tendsto (fun i ↦ hk.mmd (μs i) μ) l (𝓝 0) ↔ Tendsto μs l (𝓝 μ) := by
  refine hk.tendsto_mmd_iff_of_compactSpace hkc fun ν hν ↦ ?_
  have h : (ν : Measure X) = (μ : Measure X) := (hk.kernelMeanEmbedding_inj hkc hku).mp hν
  exact Subtype.ext h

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
