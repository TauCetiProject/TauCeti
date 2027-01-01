/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Bounds for integrals under domination

If `u` and `v` are almost everywhere strongly measurable and `‖u - v‖ ≤ g` almost everywhere with
`g` integrable, then `‖∫ u - ∫ v‖ ≤ ∫ g`. Only the difference is dominated: `u` and `v` need not be
integrable.

If a function of two variables is bounded, for the first variable in a set `S` of finite measure, by
an integrable function of the second variable, then its integral over `S` is an integrable function
of the second variable as soon as it is almost everywhere strongly measurable.

## Main results

* `MeasureTheory.AEStronglyMeasurable.norm_integral_sub_integral_le_of_norm_sub_le`: the bound
  above.
* `MeasureTheory.integrable_setIntegral_of_forall_norm_le`: integrability of a dominated parametric
  integral over a set of finite measure.
* `MeasureTheory.norm_sub_integral_le_integral_of_ae_le`: a bound on the norm of the
  difference from a constant integrates to a bound on the difference of the integral.
* `MeasureTheory.integrable_of_abs_le_linear`: domination by an affine function of an
  integrable function implies integrability.
* `MeasureTheory.integrable_of_ae_abs_sub_le_add`: an integrable weight bounding absolute
  differences from a fixed point gives integrability on a finite measure space.
* `MeasureTheory.abs_integral_sub_integral_le_add_of_forall_abs_sub_le`: bounds on the
  difference from a constant for two probability measures bound the difference of integrals.
-/

public section

namespace MeasureTheory

/-- If the difference of two almost everywhere strongly measurable functions is dominated almost
everywhere by an integrable function `g`, then their integrals differ by at most `∫ g`. The two
functions need not be integrable: they are either both integrable or both not, and in the latter
case both integrals are `0` by convention. -/
theorem AEStronglyMeasurable.norm_integral_sub_integral_le_of_norm_sub_le {α E : Type*}
    [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : α → E}
    {g : α → ℝ} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, ‖u x - v x‖ ≤ g x) :
    ‖∫ x, u x ∂μ - ∫ x, v x ∂μ‖ ≤ ∫ x, g x ∂μ := by
  have hg0 : 0 ≤ᵐ[μ] g := h.mono fun x hx ↦ (norm_nonneg _).trans hx
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hg0), ofReal_norm,
    ofReal_integral_eq_lintegral_ofReal hg hg0]
  refine (TauCeti.MeasureTheory.enorm_integral_sub_integral_le_lintegral_enorm_sub hu hv).trans
    (lintegral_mono_ae (h.mono fun x hx ↦ ?_))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hx

/-- Let `H s ω` depend on a parameter `ω`, and be bounded for `s` in a set `S` of finite measure by
an integrable function of `ω`. Then the integral of `H` over `S` is an integrable function of `ω`,
provided it is almost everywhere strongly measurable. -/
theorem integrable_setIntegral_of_forall_norm_le {ι Ω E : Type*} [MeasurableSpace ι]
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {μ : Measure ι}
    {H : ι → Ω → E} {S : Set ι} (hS : μ S ≠ ⊤) {D : Ω → ℝ} (hD : Integrable D P)
    (hHD : ∀ᵐ ω ∂P, ∀ s ∈ S, ‖H s ω‖ ≤ D ω)
    (hm : AEStronglyMeasurable (fun ω ↦ ∫ s in S, H s ω ∂μ) P) :
    Integrable (fun ω ↦ ∫ s in S, H s ω ∂μ) P :=
  (hD.mul_const (μ.real S)).mono' hm
    (hHD.mono fun _ h ↦ norm_setIntegral_le_of_norm_le_const hS.lt_top h)

end MeasureTheory

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

public section

namespace MeasureTheory

variable {E : Type*} [MeasurableSpace E]

/-- If `μ` is a probability measure and `‖a - g‖ ≤ w` almost everywhere, where `g` and
`w` are integrable, then `‖a - ∫ g ∂μ‖ ≤ ∫ w ∂μ`. -/
theorem norm_sub_integral_le_integral_of_ae_le {μ : Measure E} [IsProbabilityMeasure μ]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : E → F} {w : E → ℝ} {a : F} (hg : Integrable g μ) (hw : Integrable w μ)
    (hgw : ∀ᵐ y ∂μ, ‖a - g y‖ ≤ w y) : ‖a - ∫ y, g y ∂μ‖ ≤ ∫ y, w y ∂μ := by
  calc ‖a - ∫ y, g y ∂μ‖ = ‖∫ y, (a - g y) ∂μ‖ := by
        rw [integral_sub (integrable_const a) hg]
        simp
    _ ≤ ∫ y, w y ∂μ := norm_integral_le_of_norm_le hw hgw

/-- On a finite measure space, an almost everywhere bound by an affine function of an
integrable function implies integrability. -/
theorem integrable_of_abs_le_linear {μ : Measure E} [IsFiniteMeasure μ] {V f : E → ℝ}
    (hVi : Integrable V μ) (hf : AEStronglyMeasurable f μ) {a b : ℝ}
    (hle : ∀ᵐ y ∂μ, |f y| ≤ a + b * V y) : Integrable f μ :=
  ((integrable_const a).add (hVi.const_mul b)).mono' hf (by simpa [Real.norm_eq_abs] using hle)

/-- On a finite measure space, if an integrable weight bounds the absolute difference from
the value of `φ` at a fixed point almost everywhere, then `φ` is integrable. -/
theorem integrable_of_ae_abs_sub_le_add {μ : Measure E} [IsFiniteMeasure μ] {φ w : E → ℝ}
    (hφ : AEStronglyMeasurable φ μ) (hw : Integrable w μ) (x₀ : E)
    (hlip : ∀ᵐ y ∂μ, |φ y - φ x₀| ≤ w y + w x₀) : Integrable φ μ := by
  refine integrable_of_abs_le_linear hw hφ (a := |φ x₀| + w x₀) (b := 1) ?_
  filter_upwards [hlip] with y hy
  have h : |φ y| ≤ |φ y - φ x₀| + |φ x₀| := by
    simpa using abs_add_le (φ y - φ x₀) (φ x₀)
  linarith

/-- Let `μ` and `τ` be probability measures. If `|φ - a| ≤ w` almost everywhere for both
measures and `φ` and `w` are integrable for both, then
`|∫ φ ∂μ - ∫ φ ∂τ| ≤ ∫ w ∂μ + ∫ w ∂τ`. -/
theorem abs_integral_sub_integral_le_add_of_forall_abs_sub_le {μ τ : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure τ] {φ w : E → ℝ} {a : ℝ}
    (hφμ : Integrable φ μ) (hφτ : Integrable φ τ) (hwμ : Integrable w μ)
    (hwτ : Integrable w τ) (haμ : ∀ᵐ z ∂μ, |φ z - a| ≤ w z)
    (haτ : ∀ᵐ z ∂τ, |φ z - a| ≤ w z) :
    |∫ z, φ z ∂μ - ∫ z, φ z ∂τ| ≤ ∫ z, w z ∂μ + ∫ z, w z ∂τ := by
  have h₁ := norm_sub_integral_le_integral_of_ae_le hφμ hwμ (a := a)
    (by simpa only [Real.norm_eq_abs, abs_sub_comm a] using haμ)
  have h₂ := norm_sub_integral_le_integral_of_ae_le hφτ hwτ (a := a)
    (by simpa only [Real.norm_eq_abs, abs_sub_comm a] using haτ)
  rw [Real.norm_eq_abs, abs_sub_comm a] at h₁
  rw [Real.norm_eq_abs] at h₂
  linarith [abs_sub_le (∫ z, φ z ∂μ) a (∫ z, φ z ∂τ)]

end MeasureTheory

end

end
