/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.NumberTheory.LSeries.Quadratic.ThetaTail.Basic
import TauCeti.NumberTheory.LSeries.Quadratic.JacobiMeanSquare
import TauCeti.NumberTheory.LSeries.Quadratic.ThetaTail.MeanSquare

/-!
# First moment of Jacobi-twisted theta tails

The sum of the joint theta tails over Jacobi numerators up to `T²` grows as `O(T^(2+δ))`
for every positive `δ`, uniformly over bounded coefficient sequences. In particular, only a
power-saving fraction of the numerators can have tails exceeding `T^(2δ)`.

The estimate is the mean-tail bound `New.sum_thetaTailIntegral_le` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/Analytic/QuadraticTwist.lean).
-/

public section

open MeasureTheory Real Set
open scoped Nat

namespace TauCeti

/-- Sum the joint theta tails of Jacobi twists by all numerators `-v` with `1 ≤ v ≤ T²`.
The constant depends only on the parity `j` of the theta series and the exponent `δ`, not on
the coefficient sequence `c` or the scale `T`. -/
theorem exists_sum_quadraticTwistGaussianThetaTailIntegral_jacobiSym_le
    (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ 0, ∀ (c : ℕ → ℂ), (∀ n : ℕ+, ‖c n‖ ≤ 1) → ∀ T ≥ 0,
      (∑ v ∈ Finset.Icc 1 ⌊T ^ 2⌋₊, quadraticTwistGaussianThetaTailIntegral j
        (fun n ↦ c n * (jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℂ)) T) ≤ C * T ^ (2 + δ) := by
  obtain ⟨D, _, hD⟩ := exists_sum_norm_gaussianThetaSeries_jacobiSym_sq_le_cutoff j hδ
  refine ⟨2 * √D / δ, by positivity, fun c hc T hT ↦ ?_⟩
  rcases hT.eq_or_lt with rfl | hT
  · simp [Real.zero_rpow (by positivity : (2 + δ : ℝ) ≠ 0)]
  refine sum_quadraticTwistGaussianThetaTailIntegral_jacobiSym_le hT hδ hc (fun b hb ↦ ?_)
  exact (ae_restrict_mem measurableSet_Ioi).mono fun _ hu ↦ hD b hb hT.le (mem_Ioi.mp hu).le

end TauCeti
