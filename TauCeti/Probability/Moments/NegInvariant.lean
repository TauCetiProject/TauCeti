/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Basic
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Moments of even measures

If a measurable involution `x ↦ -x` preserves `μ`, every odd moment of a real observable
that is odd almost everywhere vanishes (`ProbabilityTheory.moment_eq_zero_of_odd`).
On the real line, `ProbabilityTheory.moment_id_eq_zero_of_odd` simplifies
`ProbabilityTheory.moment id n μ` to zero given `Odd n` and `μ.IsNegInvariant`, and every moment of
such a measure is nonnegative (`ProbabilityTheory.moment_id_nonneg`).
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- If negation is a measurable involution preserving `μ` and `X` is odd almost everywhere,
then every odd raw moment of `X` vanishes. No integrability assumption is needed. -/
theorem moment_eq_zero_of_odd {G : Type*} [MeasurableSpace G] [InvolutiveNeg G] [MeasurableNeg G]
    (μ : Measure G) [μ.IsNegInvariant] {X : G → ℝ} {n : ℕ}
    (hX : ∀ᵐ x ∂μ, X (-x) = -X x) (hn : Odd n) : moment X n μ = 0 := by
  rw [moment_def]
  refine integral_eq_zero_of_odd (hX.mono fun x hx ↦ ?_)
  simp only [Pi.pow_apply, hx, hn.neg_pow]

/-- Every odd raw moment of a negation-invariant measure on the real line vanishes.
For a probability measure with finite absolute moment of order `n`, the power `x ↦ x ^ n`
is integrable and has expectation zero. For nonintegrable powers, the Bochner integral
is zero by convention. -/
@[simp]
theorem moment_id_eq_zero_of_odd (μ : Measure ℝ) [μ.IsNegInvariant] {n : ℕ} (hn : Odd n) :
    moment id n μ = 0 :=
  moment_eq_zero_of_odd μ (X := id) (.of_forall fun _ ↦ rfl) hn

/-- Every raw moment of a negation-invariant measure on the real line is nonnegative: the even ones
are integrals of nonnegative functions and the odd ones vanish. -/
theorem moment_id_nonneg (μ : Measure ℝ) [μ.IsNegInvariant] (n : ℕ) : 0 ≤ moment id n μ := by
  rcases n.even_or_odd with hn | hn
  · rw [moment_def]
    exact integral_nonneg fun x ↦ by simpa using hn.pow_nonneg x
  · exact (moment_id_eq_zero_of_odd μ hn).ge

end ProbabilityTheory
