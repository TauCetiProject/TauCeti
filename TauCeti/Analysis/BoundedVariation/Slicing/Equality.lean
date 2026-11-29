/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Slicing.Excess
import TauCeti.Analysis.BoundedVariation.Slicing.Measurability

/-!
# Equality in the joint slicing inequality forces interval sections

Let `s` be a finite-volume Lebesgue-measurable set and `e` a unit direction. Write
`L y = volume.real {t | y + t • e ∈ s}` for the real-valued section lengths over the orthogonal
hyperplane `(ℝ ∙ e)ᗮ`, and `D = {y | 0 < volume {t | y + t • e ∈ s}}` for the positive-section
set. By `TauCeti.iSup_two_mul_setLIntegral_add_ofReal_integral_le_perimeter`, the `ℝ≥0∞`-supremum
over transverse test vector fields `φ ∈ 𝓓(⊤, (ℝ ∙ e)ᗮ)` with `‖φ‖ ≤ 1` of

`2 * (∫⁻ y in D, ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) + ENNReal.ofReal (∫ y, divergenceCLM φ y * L y)`

is at most `P(s)`.

By the Pythagorean noninterval excess bound
`MeasureTheory.NullMeasurableSet.iSup_sq_add_four_mul_volume_sq_le_perimeter_sq` in
`TauCeti.Analysis.BoundedVariation.Slicing.Excess`, whenever `P(s)` is finite and equals (or is
at most) this supremum, cancelling `P(s)²` forces the full noninterval-section set to have measure
zero, so almost every line section of `s` agrees almost everywhere with an interval
(`TauCeti.ae_lineSection_ordConnected_of_perimeter_le_iSup`).

In the rigidity argument for the isoperimetric inequality this is applied to a set with the
same perimeter as its Steiner symmetral, whose perimeter equals the supremum above.

## References

* F. Cagnetti, M. Colombo, G. De Philippis, F. Maggi, *Rigidity of equality cases in Steiner's
  perimeter inequality*, Anal. PDE **7** (2014), §1.2 and Theorem A, for the interval-section
  condition in the equality case of Steiner's inequality.
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Chapter 14, for the
  slicing bound in Steiner's inequality.
-/

public section

open MeasureTheory Set TestFunction Filter
open scoped ENNReal Distributions Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Equality in the joint slicing inequality forces interval sections.** Let `s` be a
null-measurable set of finite volume and finite perimeter and `e` a unit vector. If `P(s)` is at
most the `ℝ≥0∞`-supremum over test vector fields `φ` on `(ℝ ∙ e)ᗮ` with `‖φ‖ ≤ 1` of
`2 * (∫⁻ y in D, ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) + ENNReal.ofReal (∫ y, divergenceCLM φ y * L y)`,
where `L` gives the section lengths of `s` along `e` and `D = {L > 0}`, then almost every line
section `{t | y + t • e ∈ s}` agrees almost everywhere with an interval. By
`TauCeti.iSup_two_mul_setLIntegral_add_ofReal_integral_le_perimeter` the hypothesis is equivalent
to equality. -/
theorem ae_lineSection_ordConnected_of_perimeter_le_iSup {s : Set E}
    (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞) (hP : perimeter volume ⊤ s ≠ ∞)
    (e : E) (he : ‖e‖ = 1)
    (h : perimeter volume ⊤ s ≤ ⨆ (φ : 𝓓(⊤, (ℝ ∙ e)ᗮ)) (_ : ∀ y, ‖φ y‖ ≤ 1),
      2 * (∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}},
        ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) +
      ENNReal.ofReal (∫ y : (ℝ ∙ e)ᗮ, divergenceCLM φ y *
        volume.real {t : ℝ | (y : E) + t • e ∈ s})) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume,
      ∃ I : Set ℝ, I.OrdConnected ∧ {t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I := by
  set A := {y : (ℝ ∙ e)ᗮ | ∀ I : Set ℝ, I.OrdConnected →
    ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I}
  have hle : perimeter volume ⊤ s ^ 2 + 4 * volume A ^ 2 ≤ perimeter volume ⊤ s ^ 2 + 0 := by
    simpa only [add_zero] using
      (add_le_add (pow_le_pow_left' h 2) le_rfl).trans
        (hs.iSup_sq_add_four_mul_volume_sq_le_perimeter_sq hfin e he (.of_forall fun _ ↦ id))
  have h4 : 4 * volume A ^ 2 ≤ 0 :=
    (WithTop.add_le_add_iff_left (ENNReal.pow_ne_top hP)).1 hle
  have hA0 : volume A = 0 := by simpa using h4
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA0] with y hy
  simpa [A] using hy

end TauCeti
