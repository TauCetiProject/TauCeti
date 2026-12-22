/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Duality
public import TauCeti.Analysis.Normed.Module.Dual.Quotient

/-!
# UMD bounds on closed quotients

For `1 ≤ p`, every admissible finite Paley–Walsh phase bound on a real or complex
Banach space passes to its quotient by a closed subspace, without increasing the constant.
Consequently the optimal constant of the quotient is no larger than that of the
original space. The statements include both endpoint exponents and infinite optimal
constants, and do not require reflexivity.

The dual of the quotient embeds isometrically into the ambient dual through
`Submodule.quotientDualEquivAnnihilator`. The conjugate-exponent identity
`TauCeti.UMD.cubeBound_dual_iff` transfers the subspace bound back to the quotient.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 292–294.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
  {p : ℝ≥0∞} {C : ℝ≥0}

/-- For `1 ≤ p`, a closed quotient of a real or complex Banach space inherits every admissible
cube bound at exponent `p` with the same constant. This includes `p = 1`
and `p = ∞`; no reflexivity hypothesis is needed. -/
theorem CubeBound.quotient (h : CubeBound 𝕜 E p C) (S : Submodule 𝕜 E)
    [IsClosed (S : Set E)] (hp : 1 ≤ p) : CubeBound 𝕜 (E ⧸ S) p C := by
  let : p.HolderConjugate p.conjExponent := .conjExponent hp
  let T : StrongDual 𝕜 (E ⧸ S) →ₗᵢ[𝕜] StrongDual 𝕜 E :=
    (S.orthogonalBilin (topDualPairing 𝕜 E).flip).subtypeₗᵢ.comp
      S.quotientDualEquivAnnihilator.toLinearIsometry
  have hd : CubeBound 𝕜 (StrongDual 𝕜 E) p.conjExponent C := cubeBound_dual_iff.mpr h
  exact cubeBound_dual_iff.mp (hd.of_linearIsometry T)

end TauCeti.UMD

namespace Submodule

open TauCeti.UMD

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- For `1 ≤ p`, passing to a closed quotient cannot increase the optimal UMD cube constant.
The comparison allows infinite optimal constants and both endpoint exponents. -/
theorem beta_quotient_le (S : Submodule 𝕜 E) [IsClosed (S : Set E)]
    {p : ℝ≥0∞} (hp : 1 ≤ p) : beta 𝕜 (E ⧸ S) p ≤ beta 𝕜 E p :=
  le_beta_iff.mpr fun _ h ↦ (h.quotient S hp).beta_le

end Submodule
