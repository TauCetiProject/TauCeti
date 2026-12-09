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
`∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) B(eᵢ, eⱼ)`. It is the iterated metric contraction
`c.metricTraceCompl₂ (c.metricTraceCompl₂ ∘ₗ B)` (`LinearMap.metricTraceCompl₂`,
`LinearMap.BilinMap.metricTrace_eq_sum`), so it does not depend on the orthonormal basis. No
Clifford relation is needed.

## Main results

* `TauCeti.sum_sum_clifford_eq_metricTraceCompl₂`: in every orthonormal basis `eᵢ`, the Clifford
  contraction is the iterated metric contraction `c.metricTraceCompl₂ (c.metricTraceCompl₂ ∘ₗ B)`.
* `TauCeti.sum_sum_clifford_eq_sum_sum`: the Clifford contraction `∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) B(eᵢ, eⱼ)`
  does not depend on the orthonormal basis `eᵢ`.
-/

public section

namespace TauCeti

variable {W U : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [AddCommMonoid U] [Module ℝ U]

/-- The Clifford contraction `∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) B(eᵢ, eⱼ)` of a bilinear map `B : W → W → U` in an
orthonormal basis `eᵢ` of `W` is the iterated metric contraction
`c.metricTraceCompl₂ (c.metricTraceCompl₂ ∘ₗ B)`. -/
theorem sum_sum_clifford_eq_metricTraceCompl₂ {ι : Type*} [Fintype ι]
    (c : W →ₗ[ℝ] Module.End ℝ U) (B : W →ₗ[ℝ] W →ₗ[ℝ] U) (b : OrthonormalBasis ι ℝ W) :
    ∑ i, ∑ j, c (b i) (c (b j) (B (b i) (b j))) =
      c.metricTraceCompl₂ (c.metricTraceCompl₂ ∘ₗ B) := by
  simp only [LinearMap.metricTraceCompl₂_apply, LinearMap.BilinMap.metricTrace_eq_sum _ b,
    LinearMap.compl₂_apply, LinearMap.comp_apply, map_sum]

/-- The Clifford contraction `∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) B(eᵢ, eⱼ)` of a bilinear map `B : W → W → U`,
for a linear map `c : W → End U`, does not depend on the orthonormal basis `eᵢ` of `W`. -/
theorem sum_sum_clifford_eq_sum_sum {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (c : W →ₗ[ℝ] Module.End ℝ U) (B : W →ₗ[ℝ] W →ₗ[ℝ] U)
    (b : OrthonormalBasis ι ℝ W) (b' : OrthonormalBasis ι' ℝ W) :
    ∑ i, ∑ j, c (b i) (c (b j) (B (b i) (b j))) =
      ∑ i, ∑ j, c (b' i) (c (b' j) (B (b' i) (b' j))) :=
  (sum_sum_clifford_eq_metricTraceCompl₂ c B b).trans
    (sum_sum_clifford_eq_metricTraceCompl₂ c B b').symm

end TauCeti
