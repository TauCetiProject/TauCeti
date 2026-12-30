/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
import TauCeti.Analysis.Normed.Module.RademacherSum.Hypercontractive
import TauCeti.Probability.Distributions.Rademacher.Moment
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Moments.ExpSquare

/-!
# Exponential square moments of Rademacher sums

For a finite family in a real seminormed space, write `v` for the expected squared norm of
its random sign sum. If `δ ≥ 0` and `2 * exp 1 * δ * v < 1`, the expectation of the
exponential of `δ` times that squared norm is at most `(1 - 2 * exp 1 * δ * v)⁻¹`.
The bound is independent of the number of summands and of the target space.

This estimate controls exponential square moments of tails of convergent sign series. It is the
general exponential square bound
`MeasureTheory.MemLp.integral_exp_mul_norm_sq_le_of_eLpNorm_le_sqrt_mul` on the
uniform sign cube, whose hypercontractive moment hypothesis is
`TauCeti.rademacherMoment_le_sqrt_mul`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.2.7, p. 24.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Exponential square moment bound for Rademacher sums.** For `δ ≥ 0` and
`2 * exp 1 * δ * R₂(x)^2 < 1`, the expected exponential square is bounded by the
corresponding geometric sum. This holds in incomplete real seminormed spaces as well. -/
theorem expect_exp_mul_norm_sum_units_smul_sq_le (x : ι → E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : 2 * exp 1 * δ * rademacherSecondMoment x ^ 2 < 1) :
    (𝔼 ε : ι → ℤˣ, exp (δ * ‖∑ i, ε i • x i‖ ^ 2)) ≤
      (1 - 2 * exp 1 * δ * rademacherSecondMoment x ^ 2)⁻¹ := by
  let _ : MeasurableSpace (ι → ℤˣ) := ⊤
  have : DiscreteMeasurableSpace (ι → ℤˣ) := ⟨fun _ ↦ trivial⟩
  have h2 := eLpNorm_sum_units_smul_two_eq_ofReal_rademacherSecondMoment x
  have hv : (eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) 2 (uniformOn Set.univ)).toReal =
      rademacherSecondMoment x := by
    rw [h2, ENNReal.toReal_ofReal (rademacherSecondMoment_nonneg x)]
  have hmom (k : ℕ) (hk : 1 ≤ k) :
      eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) (2 * k) (uniformOn Set.univ) ≤
        (1 : NNReal) * ENNReal.ofReal √(2 * k - 1) *
          eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) 2 (uniformOn Set.univ) := by
    rw [ENNReal.coe_one, one_mul]
    have hk' : (2 : ℝ) ≤ 2 * k := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hexp : ENNReal.ofReal (2 * k) = 2 * k := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    rw [← hexp, eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment (by linarith), h2,
      ← ENNReal.ofReal_mul (sqrt_nonneg _), ← rademacherMoment_two]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using rademacherMoment_le_sqrt_mul one_lt_two hk' x
  have hmem : MemLp (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) 2 (uniformOn Set.univ) :=
    (memLp_iff_eLpNorm_of_pos two_pos).2 (by simp [h2])
  have h := hmem.integral_exp_mul_norm_sq_le_of_eLpNorm_le_sqrt_mul prob_le_one 1 hmom hδ
    (by rw [NNReal.coe_one, one_pow, mul_one]; exact hv ▸ hsmall)
  rwa [NNReal.coe_one, one_pow, mul_one, hv, Probability.integral_uniformOn_univ_eq_expect] at h

end TauCeti
