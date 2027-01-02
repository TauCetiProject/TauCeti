/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Strict monotonicity of the Bochner integral

If `f ≤ g` almost everywhere, and `f < g` on a set that is not null, then `∫ f < ∫ g` for integrable
real functions `f` and `g`. This is the counterpart for the Bochner integral of Mathlib's
`MeasureTheory.lintegral_strict_mono_of_ae_le_of_frequently_ae_lt`.
-/

public section

open Filter

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}

/-- **Strict monotonicity of the integral.** Let `f` and `g` be integrable. If `f ≤ g` almost
everywhere, and `f < g` holds on a set that is not null, then the integral of `f` is less than that
of `g`. -/
theorem integral_strict_mono_of_ae_le_of_frequently_ae_lt (hf : Integrable f μ)
    (hg : Integrable g μ) (hle : f ≤ᵐ[μ] g) (hlt : ∃ᵐ x ∂μ, f x < g x) :
    ∫ x, f x ∂μ < ∫ x, g x ∂μ :=
  (integral_mono_ae hf hg hle).lt_of_ne fun h ↦
    hlt (((integral_eq_iff_of_ae_le hf hg hle).1 h).mono fun _ hx ↦ hx.not_lt)

/-- If `f` and `g` are integrable and `f < g` almost everywhere for a nonzero measure, then the
integral of `f` is less than that of `g`. -/
theorem integral_strict_mono_ae [NeZero μ] (hf : Integrable f μ) (hg : Integrable g μ)
    (hlt : ∀ᵐ x ∂μ, f x < g x) : ∫ x, f x ∂μ < ∫ x, g x ∂μ :=
  integral_strict_mono_of_ae_le_of_frequently_ae_lt hf hg (hlt.mono fun _ ↦ le_of_lt) hlt.frequently

end MeasureTheory
