/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Completion
import TauCeti.MeasureTheory.Integral.Lebesgue.Completion
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Independence.Integration

/-!
# Independence of null-measurable variables and expectations

If `X` and `Y` are independent, the expectation of a nonnegative measurable function `F (X, Y)` of
the pair is the iterated expectation in which `X` and `Y` are sampled separately,

`∫⁻ ω, F (X ω, Y ω) ∂P = ∫⁻ ω, ∫⁻ ω', F (X ω, Y ω') ∂P ∂P`.

For almost everywhere measurable variables this is
`ProbabilityTheory.IndepFun.lintegral_comp_prodMk_eq_lintegral_lintegral`, which integrates against
the laws `P.map X` and `P.map Y`. Here the variables are only null-measurable. This covers the path
`ω ↦ (Z t ω)ₜ` of a process over an uncountable index set with each `Z t` almost everywhere
measurable: the path is null-measurable (`MeasureTheory.nullMeasurable_pi_iff`), but it need not be
almost everywhere equal to a measurable map. In that case `P ≠ 0` and `P.map` of the path is, by
convention, an arbitrary Dirac mass that carries no information about the path. The two sides above
do not mention the laws.

Independence of null-measurable variables is also equivalent to the factorization
`∫⁻ ω, G (X ω) * G' (Y ω) ∂P = (∫⁻ ω, G (X ω) ∂P) * ∫⁻ ω, G' (Y ω) ∂P` for all measurable
`G, G' ≥ 0`.

## Main statements

* `ProbabilityTheory.IndepFun.lintegral_comp_prodMk_eq_lintegral_lintegral_of_nullMeasurable`: the
  displayed identity.
* `ProbabilityTheory.indepFun_iff_lintegral_mul_eq_of_nullMeasurable`: independence as the
  factorization of lower integrals.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  {P : Measure Ω} {X : Ω → α} {Y : Ω → β}

/-- The expectation of a nonnegative measurable function of two independent null-measurable random
variables is an iterated expectation. -/
theorem IndepFun.lintegral_comp_prodMk_eq_lintegral_lintegral_of_nullMeasurable [IsFiniteMeasure P]
    (h : X ⟂ᵢ[P] Y) (hX : NullMeasurable X P) (hY : NullMeasurable Y P) {F : α × β → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, F (X ω, Y ω) ∂P = ∫⁻ ω, ∫⁻ ω', F (X ω, Y ω') ∂P ∂P := by
  -- `X'` and `Y'` are `X` and `Y` read on the type synonym `NullMeasurableSpace Ω P` of `Ω`, so
  -- they generate the same σ-algebras. There both are measurable, and they are still independent.
  let X' : NullMeasurableSpace Ω P → α := X
  let Y' : NullMeasurableSpace Ω P → β := Y
  have hX' : Measurable X' := hX.measurable'
  have hY' : Measurable Y' := hY.measurable'
  have h' : X' ⟂ᵢ[P.completion] Y' :=
    (IndepFun_iff_Indep _ _ _).2 (indep_completion_iff.2 ((IndepFun_iff_Indep _ _ _).1 h))
  calc ∫⁻ ω, F (X ω, Y ω) ∂P = ∫⁻ ω, F (X' ω, Y' ω) ∂P.completion :=
        (lintegral_completion P _).symm
    _ = ∫⁻ x, ∫⁻ y, F (x, y) ∂P.completion.map Y' ∂P.completion.map X' :=
        h'.lintegral_comp_prodMk_eq_lintegral_lintegral hX'.aemeasurable hY'.aemeasurable hF
    _ = ∫⁻ ω, ∫⁻ y, F (X ω, y) ∂P.completion.map Y' ∂P :=
        (lintegral_map hF.lintegral_prod_right' hX').trans (lintegral_completion P _)
    _ = ∫⁻ ω, ∫⁻ ω', F (X ω, Y ω') ∂P ∂P := lintegral_congr fun ω ↦
        (lintegral_map (hF.comp measurable_prodMk_left) hY').trans (lintegral_completion P _)

/-- Two null-measurable random variables are independent if and only if the lower integral of every
product of nonnegative measurable functions of them factorizes. -/
theorem indepFun_iff_lintegral_mul_eq_of_nullMeasurable (hX : NullMeasurable X P)
    (hY : NullMeasurable Y P) :
    X ⟂ᵢ[P] Y ↔ ∀ (G : α → ℝ≥0∞) (G' : β → ℝ≥0∞), Measurable G → Measurable G' →
      ∫⁻ ω, G (X ω) * G' (Y ω) ∂P = (∫⁻ ω, G (X ω) ∂P) * ∫⁻ ω, G' (Y ω) ∂P := by
  refine ⟨fun h G G' hG hG' ↦ lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (hG.comp_nullMeasurable hX).aemeasurable (hG'.comp_nullMeasurable hY).aemeasurable
    (h.comp hG hG'), fun h ↦ indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t hs ht ↦ ?_⟩
  -- Apply the factorization to the indicators of `s` and `t`.
  have key := h (s.indicator 1) (t.indicator 1) (measurable_one.indicator hs)
    (measurable_one.indicator ht)
  have hmul (ω : Ω) : s.indicator (1 : α → ℝ≥0∞) (X ω) * t.indicator (1 : β → ℝ≥0∞) (Y ω) =
      (X ⁻¹' s ∩ Y ⁻¹' t).indicator 1 ω := by
    simp only [Set.inter_indicator_one, Pi.mul_apply, ← Set.indicator_comp_right, Pi.one_comp]
  simp only [hmul] at key
  simp only [← Set.indicator_comp_right, Pi.one_comp] at key
  rwa [lintegral_indicator_one₀ ((hX hs).inter (hY ht)), lintegral_indicator_one₀ (hX hs),
    lintegral_indicator_one₀ (hY ht)] at key

end ProbabilityTheory
