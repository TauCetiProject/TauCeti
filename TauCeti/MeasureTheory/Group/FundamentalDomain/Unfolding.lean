/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Unfolding an integral over a fundamental domain

Let a countable group `G` act measurably on `α`, preserving a measure `μ`, and let `s` be a
fundamental domain for this action. For an integrable function `f` on `α`, the integral of `f` is
the integral over `s` of its orbit sum:

`∫ x, f x ∂μ = ∫ x in s, ∑' g, f (g • x) ∂μ`.

Read from right to left, this is the *unfolding trick*: the integral over the quotient `G \ α`,
computed on the fundamental domain `s`, of a periodized function `∑' g, f (g • x)` is the integral
of `f` over the whole space. Mathlib's `MeasureTheory.IsFundamentalDomain.integral_eq_tsum''`
writes the left side as the sum of the integrals of the translates over `s`; the orbit sum is
moved inside the integral using absolute summability, which is the integrability of `f`.

## Main results

* `MeasureTheory.IsFundamentalDomain.integral_eq_setIntegral_tsum`: the integral of an integrable
  function is the integral over a fundamental domain of its orbit sum.

## References

* The argument is that of Mathlib's `QuotientGroup.integral_eq_integral_automorphize`, for the
  quotient of a group by a subgroup, stated here for a fundamental domain of any measurable
  action.
-/

public section

namespace MeasureTheory.IsFundamentalDomain

variable {G α E : Type*} [Group G] [MulAction G α] [MeasurableSpace α] [Countable G]
  [MeasurableConstSMul G α] [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set α} {μ : Measure α}
  [SMulInvariantMeasure G α μ]

/-- **Unfolding.** For a fundamental domain `s` of a countable group `G` and an integrable
function `f`, the integral of `f` is the integral over `s` of the orbit sum
`x ↦ ∑' g, f (g • x)`. -/
@[to_additive /-- **Unfolding.** For a fundamental domain `s` of a countable additive group `G`
and an integrable function `f`, the integral of `f` is the integral over `s` of the orbit sum
`x ↦ ∑' g, f (g +ᵥ x)`. -/]
theorem integral_eq_setIntegral_tsum (hs : IsFundamentalDomain G s μ) {f : α → E}
    (hf : Integrable f μ) : ∫ x, f x ∂μ = ∫ x in s, ∑' g : G, f (g • x) ∂μ := by
  rw [hs.integral_eq_tsum'' f hf, integral_tsum (f := fun g x ↦ f (g • x)) fun g ↦
    (hf.1.comp_quasiMeasurePreserving (measurePreserving_smul g μ).quasiMeasurePreserving).restrict]
  rw [← hs.lintegral_eq_tsum'' fun x ↦ ‖f x‖ₑ]
  exact hf.2.ne

end MeasureTheory.IsFundamentalDomain
