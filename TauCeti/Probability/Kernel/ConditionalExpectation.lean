/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Condexp

/-!
# Almost-everywhere properties of conditional expectation kernels

An ambient almost-sure property holds under almost every conditional law.
A measurable observable of the conditioning σ-algebra is almost surely
constant under the conditional law, with its value at the conditioning point.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X]
  [StandardBorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A conditional kernel is almost surely concentrated on a single value of each
measurable observable of the conditioning σ-algebra. -/
theorem ae_ae_eq_condExpKernel_of_measurable {Y : Type*} [MeasurableSpace Y]
    [MeasurableEq Y] {f : X → Y} (hm : m ≤ mX) (hf : Measurable[m] f) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂condExpKernel μ m x, f y = f x := by
  apply ae_of_ae_trim hm
  refine Measure.ae_ae_of_ae_compProd (p := fun z : X × X ↦ f z.2 = f z.1) ?_
  rw [compProd_trim_condExpKernel hm]
  have h₁ : @Measurable (X × X) Y (m.prod mX) _ (f ∘ Prod.fst) := hf.comp measurable_fst
  have h₂ : @Measurable (X × X) Y (m.prod mX) _ (f ∘ Prod.snd) :=
    (hf.mono hm le_rfl).comp measurable_snd
  let : MeasurableSpace (X × X) := m.prod mX
  exact (ae_map_iff ((measurable_id'' hm).prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun h₂ h₁)).2 (Eventually.of_forall fun _ ↦ rfl)

/-- Every ambient almost-sure property also holds almost surely for almost every
conditional measure. -/
theorem ae_ae_condExpKernel {p : X → Prop} (hm : m ≤ mX) (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂condExpKernel μ m x, p y := by
  apply ae_of_ae_trim hm
  apply Measure.ae_ae_of_ae_comp (κ := condExpKernel μ m)
  rw [condExpKernel_comp_trim hm]
  exact hp

end TauCeti.Probability
