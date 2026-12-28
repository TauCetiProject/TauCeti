/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Completion
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Independence.Integration

/-!
# Expectations of functions of independent null-measurable variables

If `X` and `Y` are independent, the expectation of a nonnegative measurable function `F (X, Y)` of
the pair is the iterated expectation in which `X` and `Y` are sampled separately,

`∫⁻ ω, F (X ω, Y ω) ∂P = ∫⁻ ω, ∫⁻ ω', F (X ω, Y ω') ∂P ∂P`.

For almost everywhere measurable variables this is
`ProbabilityTheory.IndepFun.lintegral_comp_prodMk_eq_lintegral_lintegral`, which integrates against
the laws `P.map X` and `P.map Y`. Here the variables are only null-measurable. This covers the path
`ω ↦ (Z t ω)ₜ` of a process over an uncountable index set with each `Z t` almost everywhere
measurable: the path is null-measurable, but it need not be almost everywhere equal to a measurable
map, and `Measure.map` is then the zero measure. The two sides above do not mention the laws.

## Main statements

* `ProbabilityTheory.IndepFun.lintegral_comp_prodMk_of_nullMeasurable`: the displayed identity.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  {P : Measure Ω} {X : Ω → α} {Y : Ω → β}

/-- The expectation of a nonnegative measurable function of two independent null-measurable random
variables is an iterated expectation. -/
theorem IndepFun.lintegral_comp_prodMk_of_nullMeasurable [IsFiniteMeasure P] (h : X ⟂ᵢ[P] Y)
    (hX : NullMeasurable X P) (hY : NullMeasurable Y P) {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (X ω, Y ω) ∂P = ∫⁻ ω, ∫⁻ ω', F (X ω, Y ω') ∂P ∂P := by
  -- On the completed space both variables are measurable, and they are still independent.
  have : IsFiniteMeasure P.completion := ⟨measure_lt_top P Set.univ⟩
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

end ProbabilityTheory
