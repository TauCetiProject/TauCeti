/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.ComponentKernel
import TauCeti.Probability.Kernel.ConditionalExpectation

/-!
# Uniqueness via ergodic decomposition

* `TauCeti.ae_of_ae_actionComponentKernel` transfers a property from component laws
  to the original law. The parameter is measurable for the invariant σ-algebra.
* `TauCeti.eq_of_ae_ergodicSMul_actionComponentKernel` identifies a probability
  from uniqueness for its ergodic components. In the equidistribution argument,
  the property records membership in an orbit and a bound on orbit dimension.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ ν : Measure X}

/-- If a property holds in almost every component for almost every point, it holds
almost everywhere for the original measure. The parameter must be measurable
for the invariant σ-algebra. -/
theorem ae_of_ae_actionComponentKernel [IsFiniteMeasure μ] {M : Type*} [SMul M X]
    {Y : Type*} [MeasurableSpace Y] [MeasurableEq Y] {f : X → Y} {p : X → Y → Prop}
    (hf : Measurable[aeSMulInvariants M μ] f) (hp : MeasurableSet {x | p x (f x)})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂actionComponentKernel M μ x, p y (f x)) :
    ∀ᵐ x ∂μ, p x (f x) := by
  have hm := aeSMulInvariants_le (M := M) (μ := μ)
  have hs : MeasurableSet {x | ¬p x (f x)} := hp.compl
  rw [ae_iff, measure_eq_lintegral_actionComponentKernel (M := M) hs]
  refine (lintegral_congr_ae (g := fun _ ↦ 0) ?_).trans (by simp)
  filter_upwards [h, TauCeti.Probability.ae_ae_eq_condExpKernel_of_measurable (μ := μ) hm hf]
    with x hx he
  exact ae_iff.mp ((hx.and he).mono fun y hy ↦ (show p y (f y) by rw [hy.2]; exact hy.1))

/-- Suppose almost every component of a probability is ergodic. If a property holds
almost everywhere and determines each ergodic probability, it determines the original
probability. -/
theorem eq_of_ae_ergodicSMul_actionComponentKernel (G : Type*) [Monoid G]
    [MulAction G X] [IsProbabilityMeasure ν]
    (he : ∀ᵐ x ∂ν, ErgodicSMul G X (actionComponentKernel G ν x))
    {P : X → Prop} (h : ∀ᵐ x ∂ν, P x) (hu : ∀ η : Measure X, IsProbabilityMeasure η →
      ErgodicSMul G X η → (∀ᵐ x ∂η, P x) → η = μ) :
    ν = μ := by
  have heq : ∀ᵐ x ∂ν, actionComponentKernel G ν x = μ := by
    filter_upwards [Probability.ae_ae_condExpKernel (aeSMulInvariants_le (M := G)) h, he]
      with x hx her
    exact hu _ inferInstance her hx
  ext s hs
  rw [measure_eq_lintegral_actionComponentKernel (M := G) hs]
  apply (lintegral_congr_ae (g := fun _ ↦ μ s) ?_).trans (by simp)
  exact heq.mono fun x hx ↦ congrArg (· s) hx

end TauCeti
