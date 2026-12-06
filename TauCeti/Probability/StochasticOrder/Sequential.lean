/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.Coupling
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Sequential construction in the usual stochastic order

**Sequential construction.** Let `α` be a Polish space with its Borel σ-algebra and a closed
preorder, let `μ₁ ≤st ν₁` be probability measures on `α`, and let `κ`, `η` be kernels from `α`
into a preordered measurable space `β`, with `η` s-finite, whose conditional laws satisfy
`κ x ≤st η y` whenever `x ≤ y`. Then the joint laws are ordered: `μ₁ ⊗ₘ κ ≤st ν₁ ⊗ₘ η` for the
product order on `α × β`. For Markov kernels into `ℝ`, the hypothesis on the conditional laws
is the reversed comparison `cdf (η y) ≤ cdf (κ x)` of their cdfs
(`TauCeti.stochasticLE_iff_cdf_le`).

The proof takes an almost surely ordered coupling `π` of `μ₁` and `ν₁`, given by the
ordered-coupling theorem `TauCeti.stochasticLE_iff_exists_isCoupling`. For a measurable upper
set `s`, the mass `(μ₁ ⊗ₘ κ) s` is the integral of the section masses `κ x {b | (x, b) ∈ s}`
(`MeasureTheory.Measure.compProd_apply`), which is also the integral of `κ p.1` of the section
at `p.1` against `π`. On ordered pairs `p.1 ≤ p.2`, the section at `p.1` is an upper set
contained in the section at `p.2`, so `κ p.1` of the first is at most `η p.2` of the second.
Integrating against `π` gives `(ν₁ ⊗ₘ η) s`.

Products of ordered laws, and hence nondecreasing measurable functions of independent ordered
random variables (with `TauCeti.StochasticLE.map`), are `TauCeti.StochasticLE.prod` and
`TauCeti.StochasticLE.pi`.

## Main results

* `TauCeti.StochasticLE.compProd`: the sequential construction.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorem 6.B.3, p. 268.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

/-- **Sequential construction of ordered joint laws.** Let `α` be a Polish space with its Borel
σ-algebra and a closed preorder, and let `μ₁ ≤st ν₁` be probability measures on `α`. Let
`κ`, `η` be kernels from `α` into a preordered measurable space `β`, with `η` s-finite, such
that `κ x ≤st η y` whenever `x ≤ y`. Then `μ₁ ⊗ₘ κ ≤st ν₁ ⊗ₘ η` for the product order on
`α × β`. -/
theorem StochasticLE.compProd {α β : Type*} [TopologicalSpace α] [PolishSpace α]
    [MeasurableSpace α] [BorelSpace α] [Preorder α] [OrderClosedTopology α] [MeasurableSpace β]
    [Preorder β] {μ₁ ν₁ : Measure α} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    (κ η : Kernel α β) [IsSFiniteKernel η] (h₁ : StochasticLE μ₁ ν₁)
    (h : ∀ x y : α, x ≤ y → StochasticLE (κ x) (η y)) :
    StochasticLE (μ₁ ⊗ₘ κ) (ν₁ ⊗ₘ η) := by
  by_cases hκ : IsSFiniteKernel κ
  swap
  · -- Without s-finiteness of `κ`, the joint law `μ₁ ⊗ₘ κ` is defined to be `0`.
    rw [Measure.compProd_of_not_isSFiniteKernel _ _ hκ]
    exact (stochasticLE_def _ _).2 fun s _ _ ↦ by simp
  obtain ⟨π, hπ, hle⟩ := (stochasticLE_iff_exists_isCoupling μ₁ ν₁).1 h₁
  refine (stochasticLE_def _ _).2 fun s hs hu ↦ ?_
  calc (μ₁ ⊗ₘ κ) s = ∫⁻ x, κ x (Prod.mk x ⁻¹' s) ∂μ₁ := Measure.compProd_apply hs
    _ = ∫⁻ p, κ p.1 (Prod.mk p.1 ⁻¹' s) ∂π :=
      (hπ.measurePreserving_fst.lintegral_comp (Kernel.measurable_kernel_prodMk_left hs)).symm
    _ ≤ ∫⁻ p, η p.2 (Prod.mk p.2 ⁻¹' s) ∂π := lintegral_mono_ae <| hle.mono fun p hp ↦
      ((h _ _ hp).measure_le (measurable_prodMk_left hs)
        (hu.preimage fun _ _ hb ↦ Prod.mk_le_mk.2 ⟨le_rfl, hb⟩)).trans
        (measure_mono fun _ hb ↦ hu (Prod.mk_le_mk.2 ⟨hp, le_rfl⟩) hb)
    _ = ∫⁻ y, η y (Prod.mk y ⁻¹' s) ∂ν₁ :=
      hπ.measurePreserving_snd.lintegral_comp (Kernel.measurable_kernel_prodMk_left hs)
    _ = (ν₁ ⊗ₘ η) s := (Measure.compProd_apply hs).symm

end TauCeti
