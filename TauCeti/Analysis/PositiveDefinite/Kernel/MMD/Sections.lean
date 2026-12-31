/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding

/-!
# Mean embeddings and integrals of kernel sections

Two measures for which the canonical feature map of a real positive-definite kernel `k` is
integrable have the same kernel mean embedding exactly when every section `k x` has the same
integral against both. Neither measure has to be finite, and no topology is needed.

## Main results

* `Matrix.PosSemidef.kernelMeanEmbedding_eq_iff_forall_integral_eq`: equality of the mean
  embeddings in terms of the sections of the kernel.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Matrix.PosSemidef

variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {μ ν : Measure X}

/-- Two measures for which the canonical feature map is integrable have the same kernel mean
embedding exactly when all sections of the kernel have the same integrals. -/
theorem kernelMeanEmbedding_eq_iff_forall_integral_eq (hk : Matrix.PosSemidef k)
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν) :
    hk.kernelMeanEmbedding μ = hk.kernelMeanEmbedding ν ↔
      ∀ x, ∫ y, k x y ∂μ = ∫ y, k x y ∂ν := by
  have hsection (x : X) := hk.inner_kolmogorovFeature_kernelMeanEmbedding_sub hμ hν x
  refine ⟨fun h x ↦ ?_, fun h ↦ sub_eq_zero.1 ?_⟩
  · rw [← sub_eq_zero, ← hsection, h, sub_self, inner_zero_right]
  · -- The difference is orthogonal to every feature vector, hence to itself.
    have horth (x : X) : ⟪hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν,
        hk.kolmogorovFeature x⟫_ℝ = 0 := by
      rw [real_inner_comm, hsection, h, sub_self]
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← hk.integral_inner_sub_integral_inner hμ hν]
    simp only [horth, integral_zero, sub_self]

end Matrix.PosSemidef
