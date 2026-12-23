/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Basic
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Odd moments of even measures

If a measurable involution `x ↦ -x` preserves `μ`, every odd moment of a real observable
that is odd almost everywhere vanishes (`MeasureTheory.Measure.moment_eq_zero_of_odd`).
On the real line, `MeasureTheory.Measure.moment_id_eq_zero_of_odd` simplifies
`ProbabilityTheory.moment id n μ` to zero given `Odd n` and `μ.IsNegInvariant`.
-/

public section

open ProbabilityTheory

namespace MeasureTheory.Measure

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
  μ.moment_eq_zero_of_odd (X := id) (.of_forall fun _ ↦ rfl) hn

end MeasureTheory.Measure
