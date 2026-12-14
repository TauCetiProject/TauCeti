/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Group.Basic
import TauCeti.Analysis.Normed.Lp.L2Norm
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The `ℓ²` pairing of the convolution powers of a step distribution

For a summable symmetric step distribution `μ` on a group, the `ℓ²` pairing of the convolution
powers `μ^{*j}` and `μ^{*n}` is the return probability `p_{j+n} = μ^{*(j+n)}(1)`
(`TauCeti.tsum_convPow_mul_convPow`). The Cauchy–Schwarz inequality
`TauCeti.abs_tsum_mul_le_l2Norm_mul_l2Norm` then gives `p_{j+n}² ≤ p_{2j} p_{2n}`
(`TauCeti.sq_returnProb_add_le`). With `n` and `n + 2` in place of `j` and `n`, this says that the
ratios `p_{2n+2} / p_{2n}` increase: it is the log-convexity of the even return probabilities
used to identify the spectral radius with the norm of convolution by `μ` on `ℓ²`.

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

/-- For summable symmetric `μ`, the return probabilities satisfy `p_{j+n}² ≤ p_{2j} p_{2n}`, by
the Cauchy–Schwarz inequality for `μ^{*j}` and `μ^{*n}`. -/
theorem sq_returnProb_add_le (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g) (j n : ℕ) :
    returnProb μ (j + n) ^ 2 ≤ returnProb μ (2 * j) * returnProb μ (2 * n) := by
  have h := abs_tsum_mul_le_l2Norm_mul_l2Norm (hμ.convPow j).sq (hμ.convPow n).sq
  rw [tsum_convPow_mul_convPow hμ hs] at h
  rw [returnProb_two_mul hμ hs, returnProb_two_mul hμ hs, ← sq_l2Norm, ← sq_l2Norm, ← mul_pow,
    ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

end TauCeti
