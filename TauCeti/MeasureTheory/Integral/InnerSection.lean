/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.VectorBundle.CompactlySupportedSection

/-!
# Integrals of fibre inner products of sections

For a family of real inner product spaces `E x` over a measure space `B` and sections
`η X : ∀ x, E x`, this file bounds the integral of the fibre inner product `x ↦ ⟪η x, X x⟫`.
Against a section `η` of norm one almost everywhere, the inner product with a section `X` of norm
at most one is at most one in absolute value almost everywhere (`TauCeti.ae_abs_inner_le_one`).
When `X` is moreover supported in a set `W`, the integral is an integral over `W`
(`TauCeti.setIntegral_inner_eq_integral_of_tsupport_norm_subset`) and is bounded by the measure of
`W` (`TauCeti.eNorm_integral_inner_le_measure`).
-/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {B : Type*} [MeasurableSpace B] {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {μ : Measure B} {η X : ∀ x, E x}

/-- Against a section of norm one almost everywhere, the fibre inner product with a section of
norm at most one is at most one in absolute value almost everywhere. -/
theorem ae_abs_inner_le_one (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1) (hX : ∀ x, ‖X x‖ ≤ 1) :
    ∀ᵐ x ∂μ, |⟪η x, X x⟫| ≤ 1 :=
  hη.mono fun x hx ↦ (abs_real_inner_le_norm _ _).trans (by rw [hx, one_mul]; exact hX x)

variable [TopologicalSpace B]

/-- The integral of the fibre inner product with a section supported in `S` is the integral over
`S`. -/
theorem setIntegral_inner_eq_integral_of_tsupport_norm_subset {S : Set B}
    (hX : tsupport (fun x ↦ ‖X x‖) ⊆ S) :
    ∫ x in S, ⟪η x, X x⟫ ∂μ = ∫ x, ⟪η x, X x⟫ ∂μ :=
  setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ fun x hx ↦ by
    rw [eq_zero_of_notMem_tsupport_norm fun h ↦ hx (hX h), inner_zero_right])

/-- Against a section of norm one almost everywhere, the integral of the fibre inner product with a
section of norm at most one supported in `W` is at most the measure of `W`. -/
theorem eNorm_integral_inner_le_measure (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1) (hX : ∀ x, ‖X x‖ ≤ 1)
    {W : Set B} (hXW : tsupport (fun x ↦ ‖X x‖) ⊆ W) :
    ‖∫ x, ⟪η x, X x⟫ ∂μ‖ₑ ≤ μ W := by
  rw [← setIntegral_inner_eq_integral_of_tsupport_norm_subset hXW, ← setLIntegral_one]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_of_ae (ae_abs_inner_le_one hη hX)] with x hx
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one]

end TauCeti
