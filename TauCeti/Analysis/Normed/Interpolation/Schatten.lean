/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale

/-!
# The Schatten couple `(S_{p₀}, S_{p₁})`

For Hilbert spaces `E`, `F` and exponents `1 ≤ p₀, p₁ ≤ ∞`, the Schatten classes `S_{p₀}(E, F)`
and `S_{p₁}(E, F)` (`TauCeti.SchattenClass`) are both normed spaces of bounded operators, and
their inclusions into `E →L[𝕜] F` are continuous and injective. They form the compatible couple
`TauCeti.CompatibleCouple.schatten`, whose intersection consists of the pairs of Schatten
operators with the same underlying operator
(`TauCeti.CompatibleCouple.mem_schatten_inter_iff`). When `E` and `F` are finite-dimensional
complex Hilbert spaces, its complex interpolation spaces are the Schatten classes in between; see
`TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Schatten`.

## References

* G. Pisier and Q. Xu, *Non-commutative `Lᵖ`-spaces*, *Handbook of the Geometry of Banach
  Spaces*, Vol. 2, North-Holland, 2003, §2.
-/

public section

noncomputable section

open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable (𝕜 E F : Type*) [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- The Schatten couple `(S_{p₀}(E, F), S_{p₁}(E, F))` for `1 ≤ p₀, p₁ ≤ ∞`, with both classes
included in the bounded operators `E →L[𝕜] F`. -/
def schatten : CompatibleCouple 𝕜 (SchattenClass 𝕜 p₀ E F) (SchattenClass 𝕜 p₁ E F) (E →L[𝕜] F)
    where
  embed₀ := OperatorGauge.Carrier.toContinuousLinearMapL _
  embed₁ := OperatorGauge.Carrier.toContinuousLinearMapL _
  embed₀_injective _ _ h := OperatorGauge.Carrier.toContinuousLinearMap_injective (by simpa using h)
  embed₁_injective _ _ h := OperatorGauge.Carrier.toContinuousLinearMap_injective (by simpa using h)

variable {𝕜 E F p₀ p₁}

@[simp]
theorem schatten_embed₀ (A : SchattenClass 𝕜 p₀ E F) :
    (schatten 𝕜 E F p₀ p₁).embed₀ A = A.toContinuousLinearMap :=
  OperatorGauge.Carrier.toContinuousLinearMapL_apply A

@[simp]
theorem schatten_embed₁ (A : SchattenClass 𝕜 p₁ E F) :
    (schatten 𝕜 E F p₀ p₁).embed₁ A = A.toContinuousLinearMap :=
  OperatorGauge.Carrier.toContinuousLinearMapL_apply A

/-- The intersection of the Schatten couple consists of the pairs of Schatten operators with the
same underlying bounded operator: it is `S_{p₀} ∩ S_{p₁}`. -/
theorem mem_schatten_inter_iff {x : SchattenClass 𝕜 p₀ E F × SchattenClass 𝕜 p₁ E F} :
    x ∈ (schatten 𝕜 E F p₀ p₁).inter ↔ x.1.toContinuousLinearMap = x.2.toContinuousLinearMap := by
  simp

end TauCeti.CompatibleCouple
