/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Characteristic functions of negation-invariant measures

The characteristic function of the reflected measure `μ.neg`, the image of `μ` under `x ↦ -x`,
is the complex conjugate of the characteristic function of `μ`
(`MeasureTheory.charFun_neg_measure`). Since a finite measure on a complete second-countable real
inner product space is determined by its characteristic function, such a measure is invariant
under negation exactly when its characteristic function is real-valued
(`MeasureTheory.isNegInvariant_iff_forall_charFun_im_eq_zero`).
-/

public section

open ComplexConjugate

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E}

/-- The characteristic function of the reflected measure `μ.neg` is the complex conjugate of the
characteristic function of `μ`. -/
@[simp]
theorem charFun_neg_measure (t : E) : charFun μ.neg t = conj (charFun μ t) := by
  rw [Measure.neg, ← charFun_neg, charFun_apply, charFun_apply,
    integral_map (by fun_prop) (by fun_prop)]
  simp [inner_neg_left, inner_neg_right]

/-- A finite measure on a complete second-countable real inner product space is invariant under
negation if and only if its characteristic function is real-valued. -/
theorem isNegInvariant_iff_forall_charFun_im_eq_zero [SecondCountableTopology E] [CompleteSpace E]
    [IsFiniteMeasure μ] : μ.IsNegInvariant ↔ ∀ t, (charFun μ t).im = 0 := by
  have : IsFiniteMeasure μ.neg := by rw [Measure.neg]; infer_instance
  simp_rw [← Complex.conj_eq_iff_im, ← charFun_neg_measure]
  refine ⟨fun h t ↦ by rw [h.neg_eq_self], fun h ↦ ⟨Measure.ext_of_charFun (funext h)⟩⟩

end MeasureTheory
