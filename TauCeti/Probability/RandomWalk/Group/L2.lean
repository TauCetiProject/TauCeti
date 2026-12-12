/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.L2Norm
public import TauCeti.Probability.RandomWalk.Group.Basic
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The `ℓ²` norms of the convolution powers of a step distribution

For a summable symmetric step distribution `μ` on a group, this file relates the `ℓ²` norm
`TauCeti.l2Norm f = √(∑' x, f x ^ 2)` of the convolution powers `μ^{*n}` to the return
probabilities `p_n = μ^{*n}(1)` (`TauCeti.returnProb`).

The pairing of `μ^{*j}` and `μ^{*n}` is the return probability `p_{j+n}`
(`TauCeti.tsum_convPow_mul_convPow`), so `‖μ^{*n}‖₂ = √p_{2n}` (`TauCeti.l2Norm_convPow`), and the
Cauchy–Schwarz inequality gives `p_{j+n}² ≤ p_{2j} p_{2n}` (`TauCeti.sq_returnProb_add_le`). With
`j = n` and `n + 2` in place of `j` and `n`, this says that the ratios `p_{2n+2} / p_{2n}` increase:
it is the log-convexity from which the convergence of `p_{2n}^(1/(2n))` to the spectral radius
follows.

The walk operator `f ↦ μ ⋆ᵣ f` itself, its `ℓ²` bound and its symmetry, are treated for any
summable `μ` in `TauCeti.Analysis.Normed.Lp.DiscreteConvolution.L2Norm`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.1 and the proof of Proposition 6.6.
-/

public section

open DiscreteConvolution
open scoped DiscreteConvolution

namespace TauCeti

variable {G : Type*} [Group G] {μ : G → ℝ}

/-- For summable symmetric `μ`, the pairing of the convolution powers `μ^{*j}` and `μ^{*n}` is the
return probability `p_{j+n}`. -/
theorem tsum_convPow_mul_convPow (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g) (j n : ℕ) :
    ∑' g, convPow μ j g * convPow μ n g = returnProb μ (j + n) := by
  rw [returnProb_def, convPow_add hμ, ringConvolution_eq_tsum_inv_mul]
  simp [convPow_apply_inv hμ hs]

/-- For summable symmetric `μ`, `‖μ^{*n}‖₂ = √p_{2n}`. -/
theorem l2Norm_convPow (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g) (n : ℕ) :
    l2Norm (convPow μ n) = √(returnProb μ (2 * n)) := by
  rw [l2Norm_def, returnProb_two_mul hμ hs]

/-- For summable symmetric `μ`, the return probabilities satisfy `p_{j+n}² ≤ p_{2j} p_{2n}`, by
the Cauchy–Schwarz inequality for `μ^{*j}` and `μ^{*n}`. -/
theorem sq_returnProb_add_le (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g) (j n : ℕ) :
    returnProb μ (j + n) ^ 2 ≤ returnProb μ (2 * j) * returnProb μ (2 * n) := by
  rw [← tsum_convPow_mul_convPow hμ hs, returnProb_two_mul hμ hs, returnProb_two_mul hμ hs]
  exact sq_tsum_mul_le (hμ.convPow j).sq (hμ.convPow n).sq

end TauCeti
