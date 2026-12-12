/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Group.Basic
public import TauCeti.Analysis.Normed.Lp.L2Norm

/-!
# Return probabilities as `ℓ²` norms

For a random walk on a group `G` whose step law `μ : G → ℝ` is summable and symmetric
(`μ g⁻¹ = μ g`), the return probability at time `2 n` is the squared `ℓ²` norm
`TauCeti.l2Norm` of the `n`-th convolution power: `p_{2n} = ‖μ^{*n}‖₂²`. The `ℓ²` estimates for
convolution by `μ` used with it, `‖μ ⋆ᵣ f‖₂ ≤ (∑' s, |μ s|) ‖f‖₂` and the symmetry of
convolution by a symmetric `μ` for the `ℓ²` pairing, are
`DiscreteConvolution.l2Norm_ringConvolution_le` and
`DiscreteConvolution.tsum_ringConvolution_mul_eq_tsum_mul_ringConvolution`.

## Main results

* `TauCeti.returnProb_two_mul_eq_sq_l2Norm`: for symmetric `μ`, `p_{2n} = ‖μ^{*n}‖₂²`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.2, pp. 183–185.
-/

public section

open DiscreteConvolution

namespace TauCeti

variable {G : Type*} [Group G] {μ : G → ℝ}

/-- For summable symmetric `μ`, the return probability at time `2 n` is the squared
`ℓ²` norm of the `n`-th convolution power: `p_{2n} = ‖μ^{*n}‖₂²`. -/
theorem returnProb_two_mul_eq_sq_l2Norm (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g) (n : ℕ) :
    returnProb μ (2 * n) = l2Norm (convPow μ n) ^ 2 := by
  rw [sq_l2Norm, returnProb_two_mul hμ hs]

end TauCeti
