/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.GaussianCutoff.Basic

/-!
# The two outer ranges of a Gaussian cutoff

For a logarithmic window `[U, U + X²]` with `X² ≤ U`, bound the Gaussian-weighted initial
Dirichlet polynomial on the left arc of the scaled unit circle and the far tail on the right
arc by their absolute sums at `1 + 1/U`. The reference sum converges automatically for the
polynomial; for the tail, absolute convergence at `1 + 1/U` is a hypothesis. The window proof
assigns both endpoints to the middle range, though the bounds also allow equality at the cutoffs.

The normalization and the choice of reference point are those of `New.norm_sub_mul_sum_term_le`
in `grh/src/Lib/Analytic/Primes.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/Primes.lean
-/

public section

open Complex

namespace TauCeti.LSeries

/-- On the arc `Re z ≤ 1 / U` of the scaled unit circle, with `X² ≤ U`, a Gaussian-weighted
Dirichlet polynomial with log indices at most `U` is bounded by its finite absolute sum at
`1 + 1 / U`. -/
theorem norm_gaussian_mul_sum_term_le_of_log_le (a : ℕ → ℂ) (S : Finset ℕ)
    {X U : ℝ} {z : ℂ} (hz : ‖(X : ℂ) * z‖ = 1) (hU : X ^ 2 ≤ U) (hre : z.re ≤ U⁻¹)
    (hS : ∀ n ∈ S, Real.log n ≤ U) :
    ‖Complex.exp ((U : ℂ) * z + (X : ℂ) / 4 * (1 + X * z) ^ 2 - 2) *
        ∑ n ∈ S, _root_.LSeries.term a (1 + z) n‖ ≤
      ∑ n ∈ S, ‖_root_.LSeries.term a (1 + (U⁻¹ : ℝ)) n‖ := by
  rw [← Finset.tsum_subtype' S, ← Finset.tsum_subtype' S]
  refine norm_gaussian_mul_tsum_term_le a (↑S : Set ℕ) hz hU (fun n hn ↦ ?_)
    Summable.of_finite.hasSum
  exact mul_nonpos_of_nonpos_of_nonneg
    (by linarith [hS n (Finset.mem_coe.mp hn), (gaussianShift_mem_Icc hz.le).1])
    (sub_nonneg.mpr hre)

/-- On the arc `1 / U ≤ Re z` of the scaled unit circle, with `X² ≤ U`, a Gaussian-weighted
tail with log indices at least `U + X²` is bounded by its absolutely convergent reference
sum `B` at `1 + 1 / U`. -/
theorem norm_gaussian_mul_tsum_term_le_of_le_log (a : ℕ → ℂ) (S : Set ℕ)
    {X U B : ℝ} {z : ℂ} (hz : ‖(X : ℂ) * z‖ = 1) (hU : X ^ 2 ≤ U) (hre : U⁻¹ ≤ z.re)
    (hS : ∀ n ∈ S, U + X ^ 2 ≤ Real.log n)
    (hB : HasSum (fun n : S ↦ ‖_root_.LSeries.term a (1 + (U⁻¹ : ℝ)) n‖) B) :
    ‖Complex.exp ((U : ℂ) * z + (X : ℂ) / 4 * (1 + X * z) ^ 2 - 2) *
        ∑' n : S, _root_.LSeries.term a (1 + z) n‖ ≤ B := by
  refine norm_gaussian_mul_tsum_term_le a S hz hU (fun n hn ↦ ?_) hB
  exact mul_nonpos_of_nonneg_of_nonpos
    (by linarith [hS n hn, (gaussianShift_mem_Icc hz.le).2]) (sub_nonpos.mpr hre)

end TauCeti.LSeries
