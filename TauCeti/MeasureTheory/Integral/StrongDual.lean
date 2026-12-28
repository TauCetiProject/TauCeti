/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Extend
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weak integrals for the real and the complex dual

Let `X` be a topological vector space over `𝕜 = ℝ` or `ℂ` and `f : α → X` a function on a measure
space. A vector `x ∈ X` is a *weak integral* of `f` when `ℓ x = ∫ a, ℓ (f a) ∂μ` for every
continuous linear functional `ℓ`, where the evaluations `a ↦ ℓ (f a)` are integrable. The
functionals can be taken `𝕜`-linear or only `ℝ`-linear, and both choices give the same notion.

## Main results

* `TauCeti.integrable_strongDual_real_apply`, `TauCeti.strongDual_real_apply_eq_integral`: a weak
  integral for the `𝕜`-dual is one for the real dual, since a real functional is the real part of a
  `𝕜`-linear one.
* `TauCeti.integrable_strongDual_apply_of_real`,
  `TauCeti.strongDual_apply_eq_integral_of_real`: a weak integral for the real dual is one for the
  `𝕜`-dual, since the real and imaginary parts of a `𝕜`-linear functional are real functionals.
-/

public section

open MeasureTheory RCLike

namespace TauCeti

variable {𝕜 α X : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} [AddCommGroup X] [Module 𝕜 X]
  [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [TopologicalSpace X] {μ : Measure α} {f : α → X} {x : X}

section ContinuousConstSMul

variable [ContinuousConstSMul 𝕜 X]

/-- If every scalar evaluation of `f` by a `𝕜`-linear functional is integrable, so is every
evaluation by an `ℝ`-linear functional: the latter is the real part of a `𝕜`-linear one. -/
theorem integrable_strongDual_real_apply
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ) (ℓ : StrongDual ℝ X) :
    Integrable (fun a ↦ ℓ (f a)) μ := by
  simpa using (hf (StrongDual.extendRCLike (𝕜 := 𝕜) ℓ)).re

/-- A weak integral of `f` for the `𝕜`-dual is also a weak integral for the real dual. -/
theorem strongDual_real_apply_eq_integral
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ)
    (hx : ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ a, ℓ (f a) ∂μ) (ℓ : StrongDual ℝ X) :
    ℓ x = ∫ a, ℓ (f a) ∂μ := by
  have h := congrArg re (hx (StrongDual.extendRCLike (𝕜 := 𝕜) ℓ))
  rw [← integral_re (hf _)] at h
  simpa using h

end ContinuousConstSMul

/-- If every scalar evaluation of `f` by an `ℝ`-linear functional is integrable, so is every
evaluation by a `𝕜`-linear functional: its real and imaginary parts are `ℝ`-linear. -/
theorem integrable_strongDual_apply_of_real
    (hf : ∀ ℓ : StrongDual ℝ X, Integrable (fun a ↦ ℓ (f a)) μ) (ℓ : StrongDual 𝕜 X) :
    Integrable (fun a ↦ ℓ (f a)) μ :=
  Integrable.re_im_iff.1 ⟨hf (reCLM.comp (ℓ.restrictScalars ℝ)),
    hf (imCLM.comp (ℓ.restrictScalars ℝ))⟩

/-- A weak integral of `f` for the real dual is also a weak integral for the `𝕜`-dual. -/
theorem strongDual_apply_eq_integral_of_real
    (hf : ∀ ℓ : StrongDual ℝ X, Integrable (fun a ↦ ℓ (f a)) μ)
    (hx : ∀ ℓ : StrongDual ℝ X, ℓ x = ∫ a, ℓ (f a) ∂μ) (ℓ : StrongDual 𝕜 X) :
    ℓ x = ∫ a, ℓ (f a) ∂μ := by
  have hi := integrable_strongDual_apply_of_real hf ℓ
  refine RCLike.ext ?_ ?_
  · rw [← integral_re hi]
    exact hx (reCLM.comp (ℓ.restrictScalars ℝ))
  · rw [← integral_im hi]
    exact hx (imCLM.comp (ℓ.restrictScalars ℝ))

end TauCeti
