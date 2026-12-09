/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Basic

/-!
# Clifford contractions of bilinear maps

Let `W` be a finite-dimensional real inner product space acting on a real vector space `U` through
a linear map `c : W → End U`, such as the Clifford multiplication of a Clifford module. The Clifford
contraction of a bilinear map `B : W → W → U` in an orthonormal basis `eᵢ` of `W` is
`∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) B(eᵢ, eⱼ)`. Both sums are metric traces
(`LinearMap.BilinMap.metricTrace_eq_sum`), so the contraction does not depend on the orthonormal
basis. No Clifford relation is needed.

## Main results

* `TauCeti.sum_sum_clifford_eq_sum_sum`: the Clifford contraction `∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) B(eᵢ, eⱼ)`
  does not depend on the orthonormal basis `eᵢ`.
-/

public section

namespace TauCeti

variable {W U : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [AddCommMonoid U] [Module ℝ U]

/-- The Clifford contraction `∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) B(eᵢ, eⱼ)` of a bilinear map `B : W → W → U`,
for a linear map `c : W → End U`, does not depend on the orthonormal basis `eᵢ` of `W`. -/
theorem sum_sum_clifford_eq_sum_sum {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (c : W →ₗ[ℝ] Module.End ℝ U) (B : W →ₗ[ℝ] W →ₗ[ℝ] U)
    (b : OrthonormalBasis ι ℝ W) (b' : OrthonormalBasis ι' ℝ W) :
    ∑ i, ∑ j, c (b i) (c (b j) (B (b i) (b j))) =
      ∑ i, ∑ j, c (b' i) (c (b' j) (B (b' i) (b' j))) := by
  -- The inner sum is the metric trace of `(q, q') ↦ c(p) c(q) B(p', q')`.
  have hinner (p p' : W) :
      ∑ j, c p (c (b j) (B p' (b j))) = ∑ j, c p (c (b' j) (B p' (b' j))) := by
    let B₂ : W →ₗ[ℝ] W →ₗ[ℝ] U :=
      LinearMap.mk₂ ℝ (fun q q' ↦ c p (c q (B p' q')))
        (fun q q'' q' ↦ by simp only [map_add, LinearMap.add_apply])
        (fun a q q' ↦ by simp only [map_smul, LinearMap.smul_apply])
        (fun q q' q'' ↦ by simp only [map_add])
        (fun a q q' ↦ by simp only [map_smul])
    simpa [B₂] using (LinearMap.BilinMap.metricTrace_eq_sum B₂ b).symm.trans
      (LinearMap.BilinMap.metricTrace_eq_sum B₂ b')
  simp only [hinner _ _]
  -- The outer sum is the metric trace of `(p, p') ↦ ∑ⱼ c(p) c(e'ⱼ) B(p', e'ⱼ)`.
  let B₂ : W →ₗ[ℝ] W →ₗ[ℝ] U :=
    LinearMap.mk₂ ℝ (fun p p' ↦ ∑ j, c p (c (b' j) (B p' (b' j))))
      (fun p p'' p' ↦ by simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib])
      (fun a p p' ↦ by simp only [map_smul, LinearMap.smul_apply, Finset.smul_sum])
      (fun p p' p'' ↦ by simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib])
      (fun a p p' ↦ by simp only [map_smul, LinearMap.smul_apply, Finset.smul_sum])
  simpa [B₂] using (LinearMap.BilinMap.metricTrace_eq_sum B₂ b).symm.trans
    (LinearMap.BilinMap.metricTrace_eq_sum B₂ b')

end TauCeti
