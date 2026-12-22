/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.UpperSets
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Sequential construction in the usual stochastic order

**Sequential construction.** Let `α` have a closed preorder and measurable open sets, let
`μ₁ ≤st ν₁` with `μ₁` inner regular and `ν₁` s-finite, and let `κ`, `η` be kernels from `α`
into a preordered measurable space `β`, with `η` s-finite, whose conditional measures satisfy
`κ x ≤st η y` whenever `x ≤ y`. Then the composition-product measures are ordered:
`μ₁ ⊗ₘ κ ≤st ν₁ ⊗ₘ η` for the product order on `α × β`. For Markov kernels into `ℝ`,
the hypothesis on the conditional laws is the reversed comparison `cdf (η y) ≤ cdf (κ x)`
of their cdfs (`TauCeti.stochasticLE_iff_cdf_le`).

If `μ₁` or `κ` is not s-finite, `μ₁ ⊗ₘ κ = 0` by Mathlib's definition, and the comparison is
trivial. Otherwise, for a measurable upper set `s`, its mass under `μ₁ ⊗ₘ κ` is the integral
of the section masses `κ x {b | (x, b) ∈ s}` (`MeasureTheory.Measure.compProd_apply`).
On ordered pairs `x ≤ y`, the section at `x` is an upper set contained in the section at `y`,
so its mass under `κ x` is at most the latter section's mass under `η y`.
`TauCeti.StochasticLE.map_of_forall_le` compares the pushforwards of `μ₁` and `ν₁` by these two
measurable section-mass functions. The layer-cake comparison `TauCeti.StochasticLE.lintegral_le`
then orders their integrals, giving the comparison of composition-product measures.

Products of ordered laws are compared by `TauCeti.StochasticLE.prod` and
`TauCeti.StochasticLE.pi`. Consequently, for two finite families of real random variables,
each independent within itself, coordinatewise stochastic comparison of their marginal laws
implies stochastic comparison of the output laws under the same measurable coordinatewise
nondecreasing function (`TauCeti.StochasticLE.map`; Shaked–Shanthikumar, Theorem 1.A.3(b), p. 6).

## Main results

* `TauCeti.StochasticLE.compProd`: the sequential construction.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007,
  Theorem 1.A.3(b), p. 6, and Theorem 6.B.3, p. 268.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

/-- **Sequential construction of ordered composition-product measures.** Let `α` have a closed
preorder and measurable open sets, and let `μ₁ ≤st ν₁` with `μ₁` inner regular and `ν₁` s-finite.
Let `κ`, `η` be kernels from `α` into a preordered measurable space `β`, with `η` s-finite,
such that `κ x ≤st η y` whenever `x ≤ y`. Then `μ₁ ⊗ₘ κ ≤st ν₁ ⊗ₘ η` for the product order
on `α × β`. If `μ₁` or `κ` is not s-finite, the left composition-product is zero and the
comparison is trivial. -/
theorem StochasticLE.compProd {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [Preorder α] [OrderClosedTopology α]
    [MeasurableSpace β] [Preorder β] {μ₁ ν₁ : Measure α} [μ₁.InnerRegular] [SFinite ν₁]
    (κ η : Kernel α β) [IsSFiniteKernel η] (h₁ : StochasticLE μ₁ ν₁)
    (h : ∀ x y : α, x ≤ y → StochasticLE (κ x) (η y)) :
    StochasticLE (μ₁ ⊗ₘ κ) (ν₁ ⊗ₘ η) := by
  by_cases hμ : SFinite μ₁
  swap
  · rw [Measure.compProd_of_not_sfinite _ _ hμ]
    exact (stochasticLE_def _ _).2 fun s _ _ ↦ by simp
  by_cases hκ : IsSFiniteKernel κ
  swap
  · rw [Measure.compProd_of_not_isSFiniteKernel _ _ hκ]
    exact (stochasticLE_def _ _).2 fun s _ _ ↦ by simp
  refine (stochasticLE_def _ _).2 fun s hs hu ↦ ?_
  have hκm := Kernel.measurable_kernel_prodMk_left (κ := κ) hs
  have hηm := Kernel.measurable_kernel_prodMk_left (κ := η) hs
  have hmaps := h₁.map_of_forall_le hκm hηm fun x y hxy ↦
    ((h x y hxy).measure_le (measurable_prodMk_left hs)
      (hu.preimage (monotone_const.prodMk monotone_id))).trans
      (measure_mono fun _ hb ↦ hu (Prod.mk_le_mk_iff_left.mpr hxy) hb)
  simpa only [lintegral_map (measurable_id' : Measurable fun x : ENNReal ↦ x) hκm,
    lintegral_map (measurable_id' : Measurable fun x : ENNReal ↦ x) hηm,
    Measure.compProd_apply hs] using
    hmaps.lintegral_le (f := fun x ↦ x) measurable_id monotone_id

end TauCeti
