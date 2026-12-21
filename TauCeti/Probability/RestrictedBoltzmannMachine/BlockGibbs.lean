/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.RestrictedBoltzmannMachine.Laws

import TauCeti.Probability.Kernel.Invariance

/-!
# Restricted Boltzmann machines: block Gibbs sampling

Block Gibbs sampling for a restricted Boltzmann machine resamples a whole layer at once from its
conditional law given the other layer. On pairs of configurations this gives two kernels: the
hidden update keeps the visible configuration `v` and draws a new hidden configuration from
`hiddenKernel θ v`, and the visible update keeps `h` and draws a new visible configuration from
`visibleKernel θ h`. Both satisfy detailed balance for the joint law: by the disintegration
`p(v, h) = p(v) p(h | v)`, the flux `p(v, h) p(h' | v)` from `(v, h)` to `(v, h')` is
`p(v) p(h | v) p(h' | v)`, which is symmetric in `h` and `h'`, and pairs with different visible
configurations exchange no mass. Hence both updates, and the alternating update that applies the
hidden update first, leave the joint law invariant.

One round of alternating block Gibbs sampling, read on the visible layer alone, is the visible
chain `visibleKernel θ ∘ₖ hiddenKernel θ`, with `Q(v, v') = ∑ h, p(h | v) p(v' | h)`. It satisfies
detailed balance for the visible law, since `p(v) Q(v, v') = ∑ h, p(h) p(v | h) p(v' | h)` is
symmetric in `v` and `v'`, and all its transition probabilities are positive.

## Main definitions

* `TauCeti.RestrictedBoltzmannMachine.hiddenUpdate`,
  `TauCeti.RestrictedBoltzmannMachine.visibleUpdate`: the two block updates, as Markov kernels on
  pairs of configurations.
* `TauCeti.RestrictedBoltzmannMachine.visibleChain`: the visible chain of alternating block Gibbs
  sampling.

## Main results

* `TauCeti.RestrictedBoltzmannMachine.isReversible_hiddenUpdate`,
  `TauCeti.RestrictedBoltzmannMachine.isReversible_visibleUpdate`: the block updates are
  reversible for the joint law.
* `TauCeti.RestrictedBoltzmannMachine.invariant_visibleUpdate_comp_hiddenUpdate`: the
  alternating update leaves the joint law invariant.
* `TauCeti.RestrictedBoltzmannMachine.not_isReversible_visibleUpdate_comp_hiddenUpdate`: the
  alternating update is not reversible for the joint law as soon as some weight is nonzero.
* `TauCeti.RestrictedBoltzmannMachine.isReversible_visibleUpdate_comp_hiddenUpdate_iff`: it is
  reversible exactly when all weights vanish.
* `visibleUpdate_comp_hiddenUpdate_eq_const_of_forall_weight_eq_zero`, in the namespace
  `TauCeti.RestrictedBoltzmannMachine`: with all weights zero it draws every new pair from the
  joint law.
* `TauCeti.RestrictedBoltzmannMachine.fst_visibleUpdate_comp_hiddenUpdate`: read on the visible
  layer, the alternating update is the visible chain.
* `TauCeti.RestrictedBoltzmannMachine.isReversible_visibleChain`: the visible chain is reversible
  for the visible law.
* `TauCeti.RestrictedBoltzmannMachine.visibleChain_singleton_pos`: every transition probability
  of the visible chain is positive.
* `TauCeti.RestrictedBoltzmannMachine.visibleChain_eq_const_of_forall_weight_eq_zero`: with all
  weights zero the visible chain draws every new visible configuration from the visible law.

## References

* A. Fischer and C. Igel, *Training restricted Boltzmann machines: an introduction*, Pattern
  Recognition **47** (2014), 25–39, §4, the paragraph after eq. (19), where block Gibbs sampling
  is described.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.RestrictedBoltzmannMachine

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The two block updates -/

/-- The block update of the hidden layer: from the pair `(v, h)`, keep `v` and draw a new hidden
configuration from `hiddenKernel θ v`. -/
def hiddenUpdate (θ : Params ι κ) :
    Kernel ((ι → Bool) × (κ → Bool)) ((ι → Bool) × (κ → Bool)) :=
  Kernel.deterministic Prod.fst measurable_fst ×ₖ Kernel.prodMkRight (κ → Bool) (hiddenKernel θ)

/-- The block update of the visible layer: from the pair `(v, h)`, keep `h` and draw a new
visible configuration from `visibleKernel θ h`. -/
def visibleUpdate (θ : Params ι κ) :
    Kernel ((ι → Bool) × (κ → Bool)) ((ι → Bool) × (κ → Bool)) :=
  Kernel.prodMkLeft (ι → Bool) (visibleKernel θ) ×ₖ Kernel.deterministic Prod.snd measurable_snd

theorem hiddenUpdate_def (θ : Params ι κ) :
    hiddenUpdate θ =
      Kernel.deterministic Prod.fst measurable_fst ×ₖ
        Kernel.prodMkRight (κ → Bool) (hiddenKernel θ) :=
  (rfl)

theorem visibleUpdate_def (θ : Params ι κ) :
    visibleUpdate θ =
      Kernel.prodMkLeft (ι → Bool) (visibleKernel θ) ×ₖ
        Kernel.deterministic Prod.snd measurable_snd :=
  (rfl)

instance (θ : Params ι κ) : IsMarkovKernel (hiddenUpdate θ) := by
  rw [hiddenUpdate_def]
  infer_instance

instance (θ : Params ι κ) : IsMarkovKernel (visibleUpdate θ) := by
  rw [visibleUpdate_def]
  infer_instance

/-- From `(v, h)`, the hidden update has law `δ_v ⊗ hiddenKernel θ v`. -/
theorem hiddenUpdate_apply (θ : Params ι κ) (p : (ι → Bool) × (κ → Bool)) :
    hiddenUpdate θ p = (Measure.dirac p.1).prod (hiddenKernel θ p.1) := by
  rw [hiddenUpdate_def, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.prodMkRight_apply]

/-- From `(v, h)`, the visible update has law `visibleKernel θ h ⊗ δ_h`. -/
theorem visibleUpdate_apply (θ : Params ι κ) (p : (ι → Bool) × (κ → Bool)) :
    visibleUpdate θ p = (visibleKernel θ p.2).prod (Measure.dirac p.2) := by
  rw [visibleUpdate_def, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.prodMkLeft_apply]

/-- The hidden update moves `(v, h)` to `(v', h')` with probability `p(h' | v)` if `v' = v`, and
`0` otherwise. -/
theorem hiddenUpdate_singleton (θ : Params ι κ) (v v' : ι → Bool) (h h' : κ → Bool) :
    hiddenUpdate θ (v, h) {(v', h')} = if v' = v then hiddenKernel θ v {h'} else 0 := by
  rw [hiddenUpdate_apply, ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.dirac_apply' _ (measurableSet_singleton v')]
  by_cases hv : v' = v <;> simp [hv]

/-- The visible update moves `(v, h)` to `(v', h')` with probability `p(v' | h)` if `h' = h`, and
`0` otherwise. -/
theorem visibleUpdate_singleton (θ : Params ι κ) (v v' : ι → Bool) (h h' : κ → Bool) :
    visibleUpdate θ (v, h) {(v', h')} = if h' = h then visibleKernel θ h {v'} else 0 := by
  rw [visibleUpdate_apply, ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.dirac_apply' _ (measurableSet_singleton h')]
  by_cases hh : h' = h <;> simp [hh]

/-- **The hidden block update is reversible for the joint law**: the flux
`p(v, h) p(h' | v) = p(v) p(h | v) p(h' | v)` is symmetric in `h` and `h'`, and pairs with
different visible configurations exchange no mass. -/
theorem isReversible_hiddenUpdate (θ : Params ι κ) :
    (hiddenUpdate θ).IsReversible (jointLaw θ) := by
  refine Kernel.isReversible_iff_singleton.2 fun ⟨v, h⟩ ⟨v', h'⟩ ↦ ?_
  rw [hiddenUpdate_singleton, hiddenUpdate_singleton]
  by_cases hv : v' = v
  · subst hv
    simp only [↓reduceIte, jointLaw_singleton_eq_mul_hiddenKernel]
    ring
  · simp [hv, Ne.symm hv]

/-- **The visible block update is reversible for the joint law**: the flux
`p(v, h) p(v' | h) = p(h) p(v | h) p(v' | h)` is symmetric in `v` and `v'`, and pairs with
different hidden configurations exchange no mass. -/
theorem isReversible_visibleUpdate (θ : Params ι κ) :
    (visibleUpdate θ).IsReversible (jointLaw θ) := by
  refine Kernel.isReversible_iff_singleton.2 fun ⟨v, h⟩ ⟨v', h'⟩ ↦ ?_
  rw [visibleUpdate_singleton, visibleUpdate_singleton]
  by_cases hh : h' = h
  · subst hh
    simp only [↓reduceIte, jointLaw_singleton_eq_mul_visibleKernel]
    ring
  · simp [hh, Ne.symm hh]

/-- The alternating block update, which resamples the hidden layer and then the visible layer,
leaves the joint law invariant. -/
theorem invariant_visibleUpdate_comp_hiddenUpdate (θ : Params ι κ) :
    (visibleUpdate θ ∘ₖ hiddenUpdate θ).Invariant (jointLaw θ) :=
  (isReversible_visibleUpdate θ).invariant.comp (isReversible_hiddenUpdate θ).invariant

/-- A kernel run after the hidden update from `(v, h)` averages its value at `(v, h')` over `h'`
drawn from `hiddenKernel θ v`. -/
theorem comp_hiddenUpdate_apply {γ : Type*} [MeasurableSpace γ]
    (η : Kernel ((ι → Bool) × (κ → Bool)) γ) (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool)
    {s : Set γ} (hs : MeasurableSet s) :
    (η ∘ₖ hiddenUpdate θ) (v, h) s = ∫⁻ h', η (v, h') s ∂hiddenKernel θ v := by
  rw [Kernel.comp_apply' _ _ _ hs, hiddenUpdate_apply, Measure.dirac_prod,
    lintegral_map (Kernel.measurable_coe _ hs) measurable_prodMk_left]

/-- The alternating update moves `(v, h)` to `(v', h')` with probability `p(h' | v) p(v' | h')`:
it first draws `h'` given `v`, then `v'` given `h'`. -/
theorem visibleUpdate_comp_hiddenUpdate_singleton (θ : Params ι κ) (v v' : ι → Bool)
    (h h' : κ → Bool) :
    (visibleUpdate θ ∘ₖ hiddenUpdate θ) (v, h) {(v', h')} =
      hiddenKernel θ v {h'} * visibleKernel θ h' {v'} := by
  classical
  rw [comp_hiddenUpdate_apply _ _ _ _ (measurableSet_singleton _), lintegral_fintype]
  simp [visibleUpdate_singleton, mul_comm]

/-- **The alternating update is not reversible as soon as some weight is nonzero.** Detailed
balance between `(v, h₀)` and `(v, h₁)`, where `h₀` is the all-off hidden configuration and `h₁`
switches on unit `i` alone, would force `p(v | h₁) = p(v | h₀)` for every `v`, so that the visible
fields `visibleField θ h₁ j = b j + W i j` and `visibleField θ h₀ j = b j` agree. -/
theorem not_isReversible_visibleUpdate_comp_hiddenUpdate {θ : Params ι κ} {i : κ} {j : ι}
    (hW : θ (Sum.inl (i, j)) ≠ 0) :
    ¬(visibleUpdate θ ∘ₖ hiddenUpdate θ).IsReversible (jointLaw θ) := by
  classical
  intro hrev
  let h₀ : κ → Bool := fun _ ↦ false
  let h₁ : κ → Bool := Function.update h₀ i true
  -- Detailed balance between `(v, h₀)` and `(v, h₁)` cancels down to `p(v | h₁) = p(v | h₀)`.
  have hv (v : ι → Bool) : visibleKernel θ h₁ {v} = visibleKernel θ h₀ {v} := by
    have hflux := Kernel.isReversible_iff_singleton.1 hrev (v, h₀) (v, h₁)
    rw [visibleUpdate_comp_hiddenUpdate_singleton, visibleUpdate_comp_hiddenUpdate_singleton,
      jointLaw_singleton_eq_mul_hiddenKernel, jointLaw_singleton_eq_mul_hiddenKernel] at hflux
    set a := visibleLaw θ {v} * hiddenKernel θ v {h₀} * hiddenKernel θ v {h₁}
    have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero (visibleLaw_singleton_pos θ v).ne'
      (hiddenKernel_singleton_pos θ v h₀).ne') (hiddenKernel_singleton_pos θ v h₁).ne'
    have ha' : a ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _)
      (measure_ne_top _ _)) (measure_ne_top _ _)
    refine (ENNReal.mul_right_inj ha ha').1 ?_
    calc a * visibleKernel θ h₁ {v}
        = visibleLaw θ {v} * hiddenKernel θ v {h₀} *
            (hiddenKernel θ v {h₁} * visibleKernel θ h₁ {v}) := by ring
      _ = visibleLaw θ {v} * hiddenKernel θ v {h₁} *
            (hiddenKernel θ v {h₀} * visibleKernel θ h₀ {v}) := hflux
      _ = a * visibleKernel θ h₀ {v} := by ring
  -- Hence the probabilities that visible unit `j` is on agree, and so do the visible fields.
  have hσ : Real.sigmoid (visibleField θ h₁ j) = Real.sigmoid (visibleField θ h₀ j) := by
    rw [← visibleKernel_real_setOf_eq_true, ← visibleKernel_real_setOf_eq_true,
      Measure.ext_of_singleton hv]
  -- But switching on hidden unit `i` adds `W i j` to the field of visible unit `j`.
  have hfield : visibleField θ h₁ j = visibleField θ h₀ j + θ (Sum.inl (i, j)) :=
    visibleField_update_true θ rfl j
  exact hW (add_eq_left.1 (hfield.symm.trans (Real.sigmoid_strictMono.injective hσ)))

/-! ### The visible chain -/

/-- The visible chain of alternating block Gibbs sampling: from the visible configuration `v`,
draw a hidden configuration from `hiddenKernel θ v`, then a new visible configuration from
`visibleKernel θ` at it. Its transition probabilities are
`Q(v, v') = ∑ h, p(h | v) p(v' | h)` (`TauCeti.RestrictedBoltzmannMachine.visibleChain_singleton`).
-/
def visibleChain (θ : Params ι κ) : Kernel (ι → Bool) (ι → Bool) :=
  visibleKernel θ ∘ₖ hiddenKernel θ

theorem visibleChain_def (θ : Params ι κ) : visibleChain θ = visibleKernel θ ∘ₖ hiddenKernel θ :=
  (rfl)

instance (θ : Params ι κ) : IsMarkovKernel (visibleChain θ) := by
  rw [visibleChain_def]
  infer_instance

/-- The transition probabilities of the visible chain: `Q(v, v') = ∑ h, p(h | v) p(v' | h)`. -/
theorem visibleChain_singleton [DecidableEq κ] (θ : Params ι κ) (v v' : ι → Bool) :
    visibleChain θ v {v'} = ∑ h, hiddenKernel θ v {h} * visibleKernel θ h {v'} := by
  rw [visibleChain_def, Kernel.comp_apply' _ _ _ (measurableSet_singleton v'), lintegral_fintype]
  simp_rw [mul_comm]

/-- One round of alternating block Gibbs sampling, read on the visible layer, is the visible
chain: from `(v, h)`, the visible configuration after the alternating update has law
`visibleChain θ v`. -/
theorem fst_visibleUpdate_comp_hiddenUpdate (θ : Params ι κ) :
    (visibleUpdate θ ∘ₖ hiddenUpdate θ).fst = Kernel.prodMkRight (κ → Bool) (visibleChain θ) := by
  -- Read on the visible layer, the visible update from `(v, h')` draws from `visibleKernel θ h'`.
  have hfst : (visibleUpdate θ).fst = Kernel.prodMkLeft (ι → Bool) (visibleKernel θ) := by
    rw [visibleUpdate_def, Kernel.fst_prod]
  -- Both sides average `visibleKernel θ h' s` over `h'` drawn from `hiddenKernel θ v`.
  ext ⟨v, h⟩ s hs
  rw [Kernel.fst_comp, comp_hiddenUpdate_apply _ _ _ _ hs, hfst, Kernel.prodMkRight_apply,
    visibleChain_def, Kernel.comp_apply' _ _ _ hs]
  simp only [Kernel.prodMkLeft_apply]

/-- Every transition probability of the visible chain is positive. -/
theorem visibleChain_singleton_pos (θ : Params ι κ) (v v' : ι → Bool) :
    0 < visibleChain θ v {v'} := by
  classical
  rw [visibleChain_singleton]
  exact (ENNReal.mul_pos (hiddenKernel_singleton_pos θ v fun _ ↦ false).ne'
    (visibleKernel_singleton_pos θ _ v').ne').trans_le
    (Finset.single_le_sum (f := fun h ↦ hiddenKernel θ v {h} * visibleKernel θ h {v'})
      (fun _ _ ↦ zero_le) (Finset.mem_univ _))

/-- **The visible chain is reversible for the visible law**: the flux
`p(v) Q(v, v') = ∑ h, p(h) p(v | h) p(v' | h)` is symmetric in `v` and `v'`. -/
theorem isReversible_visibleChain (θ : Params ι κ) :
    (visibleChain θ).IsReversible (visibleLaw θ) := by
  classical
  have hflux (v v' : ι → Bool) : visibleLaw θ {v} * visibleChain θ v {v'} =
      ∑ h, hiddenLaw θ {h} * visibleKernel θ h {v} * visibleKernel θ h {v'} := by
    rw [visibleChain_singleton, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← mul_assoc, ← jointLaw_singleton_eq_mul_hiddenKernel,
      jointLaw_singleton_eq_mul_visibleKernel]
  refine Kernel.isReversible_iff_singleton.2 fun v v' ↦ ?_
  rw [hflux, hflux]
  exact Finset.sum_congr rfl fun h _ ↦ by ring

/-! ### Zero weights -/

/-- With all weights zero the alternating update forgets its starting point: from every pair of
configurations it draws a new pair from the joint law. -/
theorem visibleUpdate_comp_hiddenUpdate_eq_const_of_forall_weight_eq_zero {θ : Params ι κ}
    (hθ : ∀ i j, θ (Sum.inl (i, j)) = 0) :
    visibleUpdate θ ∘ₖ hiddenUpdate θ = Kernel.const _ (jointLaw θ) := by
  ext1 ⟨v, h⟩
  refine Measure.ext_of_singleton fun ⟨v', h'⟩ ↦ ?_
  rw [visibleUpdate_comp_hiddenUpdate_singleton, Kernel.const_apply,
    jointLaw_singleton_eq_mul_visibleKernel, hiddenKernel_eq_const_of_forall_weight_eq_zero hθ,
    visibleKernel_eq_const_of_forall_weight_eq_zero hθ, Kernel.const_apply, Kernel.const_apply]

/-- **The alternating update is reversible exactly when all weights vanish**: it satisfies
detailed balance for the joint law if and only if every weight is zero. -/
theorem isReversible_visibleUpdate_comp_hiddenUpdate_iff {θ : Params ι κ} :
    (visibleUpdate θ ∘ₖ hiddenUpdate θ).IsReversible (jointLaw θ) ↔
      ∀ i j, θ (Sum.inl (i, j)) = 0 := by
  -- A nonzero weight rules out reversibility by
  -- `not_isReversible_visibleUpdate_comp_hiddenUpdate`; with all weights zero the update draws
  -- every new pair from the joint law, whatever the current pair, and such a kernel is reversible.
  refine ⟨fun hrev i j ↦ by_contra fun hW ↦
    not_isReversible_visibleUpdate_comp_hiddenUpdate hW hrev, fun hθ ↦ ?_⟩
  refine Kernel.isReversible_iff_singleton.2 fun s t ↦ ?_
  rw [visibleUpdate_comp_hiddenUpdate_eq_const_of_forall_weight_eq_zero hθ, Kernel.const_apply,
    Kernel.const_apply, mul_comm]

/-- With all weights zero the visible chain forgets its starting point: from every visible
configuration it draws a new one from the visible law. -/
theorem visibleChain_eq_const_of_forall_weight_eq_zero {θ : Params ι κ}
    (hθ : ∀ i j, θ (Sum.inl (i, j)) = 0) :
    visibleChain θ = Kernel.const _ (visibleLaw θ) := by
  rw [visibleChain_def, visibleKernel_eq_const_of_forall_weight_eq_zero hθ, Kernel.const_comp']

end TauCeti.RestrictedBoltzmannMachine
