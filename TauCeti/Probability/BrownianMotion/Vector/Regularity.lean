/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Probability.BrownianMotion.Regularity

/-!
# Hölder regularity of Brownian paths in a finite-dimensional inner-product space

For a standard Brownian motion `W` in a finite-dimensional real inner-product space `E`
(`TauCeti.Probability.IsBrownian W P`), almost every path is, simultaneously for every exponent
`γ < 1 / 2` and every horizon `T`, Hölder continuous of exponent `γ` on `Iic T`.

The coordinates of `W` in an orthonormal basis are real Brownian motions, so the scalar result
`ProbabilityTheory.IsBrownianReal.ae_exists_holderOnWith` applies to each of them; as
`W t - W s = ∑ i, ⟪b i, W t - W s⟫ • b i` with `‖b i‖ = 1`, the sum of the coordinate Hölder
constants is a Hölder constant for `W`.

## Main results

* `TauCeti.Probability.IsBrownian.ae_exists_holderOnWith`: almost every path of `W` is
  `γ`-Hölder on every `Iic T`, for every `γ < 1 / 2`.

## References

* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Corollary 1.20.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {W : ℝ≥0 → Ω → E}

/-- **Hölder regularity of Brownian paths in `E`.** Almost every path of a Brownian motion in a
finite-dimensional real inner-product space is simultaneously `γ`-Hölder continuous on `Iic T`
for every `γ : ℝ≥0` with `(γ : ℝ) < 1 / 2` and every horizon `T : ℝ≥0`. -/
theorem IsBrownian.ae_exists_holderOnWith (hW : IsBrownian W P) :
    ∀ᵐ ω ∂P, ∀ (γ : ℝ≥0), (γ : ℝ) < 1 / 2 → ∀ T : ℝ≥0,
      ∃ C : ℝ≥0, HolderOnWith C γ (W · ω) (Iic T) := by
  let b := stdOrthonormalBasis ℝ E
  have hB := hW.isBrownianVector_orthonormalBasis b
  filter_upwards [ae_all_iff.2 fun i ↦ (hB.isBrownianReal i).ae_exists_holderOnWith]
    with ω hω γ hγ T
  choose C hC using fun i ↦ hω i γ hγ T
  refine ⟨∑ i, C i, fun s hs t ht ↦ ?_⟩
  calc edist (W s ω) (W t ω) = ‖∑ i, ⟪b i, W s ω - W t ω⟫ • b i‖ₑ := by
        rw [b.sum_repr', eDist_eq_eNorm_sub]
    _ ≤ ∑ i, ‖⟪b i, W s ω - W t ω⟫ • b i‖ₑ := eNorm_sum_le _ _
    _ = ∑ i, edist ⟪b i, W s ω⟫ ⟪b i, W t ω⟫ := by
        simp [eNorm_smul, inner_sub_right, eDist_eq_eNorm_sub]
    _ ≤ ∑ i, C i * edist s t ^ (γ : ℝ) := Finset.sum_le_sum fun i _ ↦ (hC i).edist_le hs ht
    _ = ↑(∑ i, C i) * edist s t ^ (γ : ℝ) := by push_cast; rw [Finset.sum_mul]

end TauCeti.Probability
