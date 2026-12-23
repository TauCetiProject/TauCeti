/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Tensor
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Integrals of external products of Fock vectors

For a finite type `T` of factors and continuous integrable maps `F τ : α τ → 𝓕(ε)` into the Fock
space, the external product `p ↦ ⊗_τ F τ (p τ)` (`TauCeti.Fock.piTensor`) is integrable for the
product measure on `∏_τ α τ`, and its integral is the external product of the integrals of the
`F τ`. This is Fubini's theorem for external products: at every point the value of an external
product is the product of the values of its factors.

## Main results

* `TauCeti.Fock.integrable_piTensor`: external products of integrable families are integrable.
* `TauCeti.Fock.integral_piTensor`: `∫ ⊗_τ F τ (p τ) dp = ⊗_τ ∫ F τ`.

## Attribution

Adapted from the proof of `New.integral_piTensor_eq_integratedRep` in `src/Lib/Weil/Lift.lean` of
the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
factors are `k_w(g) π_w(g) v_w` for unitary representations `π_w`; here they are any continuous
integrable maps on any product of second countable spaces.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {T : Type*} [Fintype T]
  [DecidableEq T] {α : T → Type*} [∀ τ, TopologicalSpace (α τ)]
  [∀ τ, SecondCountableTopology (α τ)] [∀ τ, MeasurableSpace (α τ)] [∀ τ, BorelSpace (α τ)]
  {μ : ∀ τ, Measure (α τ)} [∀ τ, SigmaFinite (μ τ)] {F : ∀ τ, α τ → FockSpace ε}

/-- **External products of integrable families are integrable**: if each `F τ` is continuous and
integrable, then `p ↦ ⊗_τ F τ (p τ)` is integrable for the product measure. -/
theorem integrable_piTensor (hc : ∀ τ, Continuous (F τ)) (hF : ∀ τ, Integrable (F τ) (μ τ)) :
    Integrable (fun p : ∀ τ, α τ ↦ piTensor ε T fun τ ↦ F τ (p τ)) (Measure.pi μ) := by
  refine (Integrable.fintype_prod_dep fun τ ↦ (hF τ).norm).mono' ?_ (.of_forall fun p ↦ ?_)
  · exact ((piTensor ε T).cont.comp
      (continuous_pi fun τ ↦ (hc τ).comp (continuous_apply τ))).aestronglyMeasurable
  · rw [norm_piTensor]

/-- **The integral of an external product is the external product of the integrals**: for
continuous integrable families `F τ`, `∫ ⊗_τ F τ (p τ) dp = ⊗_τ ∫ F τ` for the product measure. -/
theorem integral_piTensor (hc : ∀ τ, Continuous (F τ)) (hF : ∀ τ, Integrable (F τ) (μ τ)) :
    ∫ p, piTensor ε T (fun τ ↦ F τ (p τ)) ∂Measure.pi μ = piTensor ε T fun τ ↦ ∫ g, F τ g ∂μ τ := by
  refine ReproducingModel.ext fun x ↦ ?_
  have h := (ReproducingModel.evalCLM x).integral_comp_comm (integrable_piTensor hc hF)
  simp only [ReproducingModel.evalCLM_apply, piTensor_apply] at h
  rw [← h, piTensor_apply, integral_fintype_prod_eq_prod (fun τ g ↦ F τ g fun i ↦ x (τ, i))]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  have hτ := (ReproducingModel.evalCLM fun i ↦ x (τ, i)).integral_comp_comm (hF τ)
  simpa only [ReproducingModel.evalCLM_apply] using hτ

end TauCeti.Fock
