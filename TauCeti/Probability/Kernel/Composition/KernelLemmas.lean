/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.KernelLemmas
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Second marginals and independent factors of composition-products of kernels

For a kernel `κ : Kernel α β` and an s-finite kernel `η : Kernel (α × β) γ`, the second marginal
of the composition-product `κ ⊗ₖ η` is the composition of `η` with `Kernel.id ×ₖ κ`: integrating
`η (a, b)` against `κ a` and forgetting `b` is the same as integrating `η` against the measure
`(Kernel.id ×ₖ κ) a` on pairs `(a, b)`. When `κ` is not s-finite both sides are `0`. For probability
kernels: drawing `b` from `κ a`, then `c` from `η (a, b)`, and keeping `c`. Mathlib's
`ProbabilityTheory.Kernel.snd_compProd_prodMkLeft` is the special case where `η` ignores `a`.
When `η` ignores `b` instead and `κ` is a Markov kernel, the second marginal is `η` itself: the
draw from `κ` is integrated out.

When `η` ignores `b`, the composition-product `κ ⊗ₖ prodMkRight β η` is the product kernel
`κ ×ₖ η`: given `a`, the draws from `κ a` and `η a` are independent, so they can be made in either
order. This is how conditional independence enters the time reversal of a Markov chain in
`TauCeti.Probability.MarkovChain.ChainPath`.

## Main statements

* `ProbabilityTheory.Kernel.snd_compProd_eq_comp_id_prod` —
  `(κ ⊗ₖ η).snd = η ∘ₖ (Kernel.id ×ₖ κ)`.
* `ProbabilityTheory.Kernel.snd_compProd_prodMkRight` — `(κ ⊗ₖ prodMkRight β η).snd = η` for a
  Markov kernel `κ`.
* `ProbabilityTheory.Kernel.compProd_prodMkRight_eq_prod` — `κ ⊗ₖ prodMkRight β η = κ ×ₖ η`: a
  second draw that ignores the first is an independent draw.
* `MeasureTheory.Measure.map_compProd_prodMkRight_comm` — two draws from kernels that both read
  only the base point can be made in either order.
-/

public section

open MeasureTheory

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

namespace ProbabilityTheory.Kernel

/-- The second marginal of a composition-product `κ ⊗ₖ η` with `η` s-finite is
`η ∘ₖ (Kernel.id ×ₖ κ)`. When `κ` is not s-finite, both sides vanish. -/
@[simp low]
theorem snd_compProd_eq_comp_id_prod (κ : Kernel α β) (η : Kernel (α × β) γ)
    [IsSFiniteKernel η] : (κ ⊗ₖ η).snd = η ∘ₖ (Kernel.id ×ₖ κ) := by
  by_cases hκ : IsSFiniteKernel κ; swap
  · simp [compProd_of_not_isSFiniteKernel_left _ _ hκ, prod_of_not_isSFiniteKernel_right _ hκ]
  ext1 a
  -- Mathlib's `Measure.comp_compProd_comm` at the Dirac measure at `a`.
  have h := Measure.comp_compProd_comm (μ := Measure.dirac a) (κ := κ) (η := η)
  rw [Measure.compProd_eq_comp_prod, Measure.comp_assoc] at h
  simp only [Measure.dirac_bind (Kernel.measurable _)] at h
  rw [h, snd_apply, Measure.snd]

/-- If `η` does not depend on the output of the Markov kernel `κ`, then the second marginal of
`κ ⊗ₖ prodMkRight β η` is `η`. -/
@[simp]
theorem snd_compProd_prodMkRight (κ : Kernel α β) [IsMarkovKernel κ] (η : Kernel α γ)
    [IsSFiniteKernel η] : (κ ⊗ₖ prodMkRight β η).snd = η := by
  ext a s hs
  rw [snd_apply' _ _ hs, compProd_apply (measurable_snd hs)]
  simp [← Set.preimage_comp]

/-- If `η` does not depend on the output of `κ`, then the composition-product
`κ ⊗ₖ prodMkRight β η` is the product kernel `κ ×ₖ η`. -/
theorem compProd_prodMkRight_eq_prod (κ : Kernel α β) [IsSFiniteKernel κ] (η : Kernel α γ)
    [IsSFiniteKernel η] : κ ⊗ₖ prodMkRight β η = κ ×ₖ η := by
  ext a s hs
  rw [compProd_apply hs, prod_apply' _ _ _ hs]
  simp only [prodMkRight_apply]

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

open ProbabilityTheory

/-- **Exchanging two conditionally independent draws.** Draw `a` from `μ`, then `b` from `κ a` and
`c` from `η a`, each kernel reading only `a`. The joint law does not depend on the order of the two
draws: recording `((a, c), b)` after drawing `b` first is the same as drawing `c` first. -/
theorem map_compProd_prodMkRight_comm (μ : Measure α) [SFinite μ] (κ : Kernel α β)
    [IsSFiniteKernel κ] (η : Kernel α γ) [IsSFiniteKernel η] :
    ((μ ⊗ₘ κ) ⊗ₘ Kernel.prodMkRight β η).map (fun p ↦ ((p.1.1, p.2), p.1.2)) =
      (μ ⊗ₘ η) ⊗ₘ Kernel.prodMkRight γ κ := by
  rw [← compProd_assoc, ← compProd_assoc, Kernel.compProd_prodMkRight_eq_prod,
    Kernel.compProd_prodMkRight_eq_prod, ← Kernel.map_prod_swap η κ,
    compProd_map measurable_swap, map_map (by fun_prop) (by fun_prop),
    map_map (by fun_prop) (by fun_prop)]
  -- Both sides now push `μ ⊗ₘ (η ×ₖ κ)` forward along the same rearrangement of the triple.
  rfl

end MeasureTheory.Measure
