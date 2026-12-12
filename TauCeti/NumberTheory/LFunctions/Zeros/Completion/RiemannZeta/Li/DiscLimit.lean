/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Li.Coefficients

/-!
# Li coefficients as limits of sums over discs

Li's original definition of his coefficients is the sum `∑_ρ (1 - (1 - 1 / ρ) ^ n)` over the
nontrivial zeros of the Riemann zeta function. This sum does not converge absolutely, because
`∑_ρ 1 / ‖ρ‖` diverges, so it is not a `tsum`, and `liCoeff` is defined through a symmetric,
absolutely convergent form instead. Here Li's sum is recovered as the limit of its finite partial
sums over the discs `‖ρ‖ ≤ T`.

Each disc is invariant under complex conjugation, which preserves the zero multiset and conjugates
each summand, so the partial sums are real. Their real parts form an absolutely summable family
whose sum is `liCoeff n`, and the partial sums over the exhausting discs converge to it
(`TauCeti.LFunctions.tendsto_finsum_norm_le_zetaZeroMult_mul`).

## Main results

* `TauCeti.LFunctions.tendsto_liCoeff`: the sums of `zetaZeroMult ρ * (1 - (1 - 1 / ρ) ^ n)`
  over the zeros with `‖ρ‖ ≤ T` tend to `liCoeff n` as `T → ∞`; by
  `TauCeti.LFunctions.tendsto_liCoeff_div_sub_one`, so do the sums with exponent `-n`.

## References

* J. C. Lagarias, *Li coefficients for automorphic L-functions*, arXiv:math/0404394v4, (1.1),
  p. 1.
* X.-J. Li, *The positivity of a sequence of numbers and the Riemann hypothesis*, J. Number
  Theory 65 (1997).
-/

public section

open Complex Filter Set Topology
open scoped ComplexConjugate

namespace TauCeti.LFunctions

/-- **Li's coefficients as limits over discs.** The finite sums of
`zetaZeroMult ρ * (1 - (1 - 1 / ρ) ^ n)` over the zeros with `‖ρ‖ ≤ T` tend to `liCoeff n` as
`T → ∞`. -/
theorem tendsto_liCoeff (n : ℕ) :
    Tendsto (fun T : ℝ ↦ ∑ᶠ ρ ∈ {z : ℂ | ‖z‖ ≤ T}, (zetaZeroMult ρ : ℂ) * (1 - (1 - 1 / ρ) ^ n))
      atTop (𝓝 (liCoeff n : ℂ)) := by
  rw [liCoeff_eq_tsum_re_one_sub_one_sub_one_div_pow]
  exact tendsto_finsum_norm_le_zetaZeroMult_mul (fun z ↦ by simp)
    (summable_zetaZeroMult_mul_re_one_sub_one_sub_one_div_pow n)

/-- The finite sums of `zetaZeroMult ρ * (1 - (ρ / (ρ - 1)) ^ n)` over the zeros with `‖ρ‖ ≤ T`
tend to `liCoeff n` as `T → ∞`. These are Li's sums with the exponent `-n`, since
`ρ / (ρ - 1) = (1 - 1 / ρ)⁻¹` at every zero. -/
theorem tendsto_liCoeff_div_sub_one (n : ℕ) :
    Tendsto (fun T : ℝ ↦ ∑ᶠ ρ ∈ {z : ℂ | ‖z‖ ≤ T}, (zetaZeroMult ρ : ℂ) * (1 - (ρ / (ρ - 1)) ^ n))
      atTop (𝓝 (liCoeff n : ℂ)) := by
  rw [liCoeff_eq_tsum]
  exact tendsto_finsum_norm_le_zetaZeroMult_mul (fun z ↦ by simp)
    (summable_zetaZeroMult_mul_re_one_sub_div_sub_one_pow n)

end TauCeti.LFunctions
