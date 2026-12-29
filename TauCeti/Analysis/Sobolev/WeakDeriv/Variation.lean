/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Convolution.Variation

/-!
# Pointwise variation and weak derivatives on the line

`TauCeti.HasWeakLineDerivOn.lintegral_enorm_le_eVariationOn` bounds the integral of the
norm of a weak derivative by testing against translates of shrinking normalized bumps.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `L¹` norm of the weak derivative of `H` on the line is at most the pointwise variation
of `H` along any set of full measure. -/
theorem HasWeakLineDerivOn.lintegral_enorm_le_eVariationOn {H w : ℝ → E} {S : Set ℝ}
    (h : HasWeakLineDerivOn volume ⊤ H w 1) (hS : ∀ᵐ x, x ∈ S) :
    ∫⁻ x, ‖w x‖ₑ ≤ eVariationOn H S := by
  have := h.completeSpace
  have hw : LocallyIntegrable w :=
    locallyIntegrableOn_univ.1 (by simpa using h.locallyIntegrableOn_deriv)
  suffices ∫⁻ x, ‖-w x‖ₑ ≤ eVariationOn H S by simpa only [eNorm_neg] using this
  refine lintegral_enorm_le_eVariationOn_of_mollifier_tests
    (φ := ContDiffBump.shrinking two_pos) (K := 2)
    (ContDiffBump.tendsto_rOut_shrinking two_pos)
    (.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn two_pos n).le)
    hw.neg ?_ hS
  intro n q
  let ρ := ContDiffBump.shrinking (c := (0 : ℝ)) two_pos n
  have heq := (hasWeakLineDerivOn_iff h.locallyIntegrableOn h.locallyIntegrableOn_deriv).mp h
    (fun y ↦ ρ.normed volume (q - y)) (ρ.contDiff_normed_sub volume q)
    (ρ.hasCompactSupport_normed_sub volume q) (subset_univ _)
  simpa only [Pi.neg_apply, smul_neg, integral_neg, lineDeriv_one] using heq.symm

end TauCeti
