/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct

import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Probability.BrownianMotion.Regularity
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder regularity of Brownian paths in a finite-dimensional inner-product space

For a standard Brownian motion `W` in a finite-dimensional real inner-product space `E`
(`TauCeti.Probability.IsBrownian W P`), almost every path is, simultaneously for every exponent
`γ < 1 / 2` and every horizon `T`, Hölder continuous of exponent `γ` on `Iic T`.

The coordinates of `W` in an orthonormal basis are real Brownian motions, so the scalar result
`ProbabilityTheory.IsBrownianReal.ae_exists_holderOnWith` applies to each of them; as
`W t - W s = ∑ i, ⟪b i, W t - W s⟫ • b i` with `‖b i‖ = 1`, the sum of the coordinate Hölder
constants is a Hölder constant for `W`.

Without any assumption on the paths, the values at a sequence of times converging to `s` converge
almost surely to the value at `s`, because this holds for each coordinate.

## Main results

* `TauCeti.Probability.IsBrownian.ae_exists_holderOnWith`: almost every path of `W` is
  `γ`-Hölder on every `Iic T`, for every `γ < 1 / 2`.
* `TauCeti.Probability.IsPreBrownian.ae_tendsto_eval`: almost sure convergence along a convergent
  sequence of times.

## References

* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Corollary 1.20.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal RealInnerProductSpace Topology

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {W : ℝ≥0 → Ω → E}

/-- Let the times `u n` converge to `s`. Then almost surely the values `W (u n)` of a pre-Brownian
motion converge to `W s`. The paths of `W` need not be continuous. -/
theorem IsPreBrownian.ae_tendsto_eval (hW : IsPreBrownian W P) {u : ℕ → ℝ≥0} {s : ℝ≥0}
    (hu : Tendsto u atTop (𝓝 s)) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ W (u n) ω) atTop (𝓝 (W s ω)) := by
  let b := stdOrthonormalBasis ℝ E
  have h (i) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⟪b i, W (u n) ω⟫) atTop (𝓝 ⟪b i, W s ω⟫) := by
    obtain ⟨C, -, hC, -, hCW⟩ := (hW.isPreBrownianReal_inner_of_norm_eq_one
      (b.norm_eq_one i)).exists_continuous_modification
    filter_upwards [ae_all_iff.2 fun n ↦ hCW (u n), hCW s] with ω hω hs
    simpa only [Function.comp_def, hω, hs] using ((hC ω).tendsto s).comp hu
  filter_upwards [ae_all_iff.2 h] with ω hω
  simpa only [b.tendsto_iff_forall_repr_tendsto, b.repr_apply_apply] using hω

/-- **Hölder regularity of Brownian paths in `E`.** Almost every path of a Brownian motion in a
finite-dimensional real inner-product space is simultaneously `γ`-Hölder continuous on `Iic T`
for every `γ : ℝ≥0` with `(γ : ℝ) < 1 / 2` and every horizon `T : ℝ≥0`. -/
theorem IsBrownian.ae_exists_holderOnWith (hW : IsBrownian W P) :
    ∀ᵐ ω ∂P, ∀ (γ : ℝ≥0), (γ : ℝ) < 1 / 2 → ∀ T : ℝ≥0,
      ∃ C : ℝ≥0, HolderOnWith C γ (W · ω) (Iic T) := by
  let b := stdOrthonormalBasis ℝ E
  filter_upwards [ae_all_iff.2 fun i ↦
    (hW.isBrownianReal_inner_of_norm_eq_one (b.norm_eq_one i)).ae_exists_holderOnWith]
    with ω hω γ hγ T
  choose C hC using fun i ↦ hω i γ hγ T
  exact ⟨_, by simpa [b.sum_repr', b.norm_eq_one] using
    HolderOnWith.sum (s := Finset.univ) fun i _ ↦ (hC i).smul_const (b i)⟩

end TauCeti.Probability
