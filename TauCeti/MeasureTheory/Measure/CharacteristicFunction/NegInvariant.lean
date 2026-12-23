/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Characteristic functions of negation-invariant measures

The characteristic function of the reflected measure `μ.neg`, the image of `μ` under `x ↦ -x`,
is the complex conjugate of the characteristic function of `μ`
(`MeasureTheory.charFun_neg_measure`). Since a finite measure on a complete second-countable real
inner product space is determined by its characteristic function, such a measure is invariant
under negation exactly when its characteristic function is real-valued
(`MeasureTheory.isNegInvariant_iff_forall_charFun_im_eq_zero`).

On the real line, `charFun μ (-t) = conj (charFun μ t)` makes the real part of a characteristic
function even, so its integral is twice the real part of the integral over `t > 0`
(`MeasureTheory.integral_re_charFun_eq_two_mul_re_setIntegral_Ioi`).
-/

public section

open ComplexConjugate

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E}

/-- The characteristic function of the reflected measure `μ.neg` is the complex conjugate of the
characteristic function of `μ`. -/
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

namespace MeasureTheory

/-- The real part of the characteristic function of a measure on `ℝ` is even, so if the
characteristic function is integrable on `t > 0`, the integral of its real part over `ℝ` is twice
the real part of its integral over `t > 0`. -/
theorem integral_re_charFun_eq_two_mul_re_setIntegral_Ioi {μ : Measure ℝ}
    (hμ : IntegrableOn (charFun μ) (Set.Ioi 0)) :
    ∫ t, (charFun μ t).re = 2 * (∫ t in Set.Ioi (0 : ℝ), charFun μ t).re := by
  have heven : ∀ t, (charFun μ t).re = (charFun μ |t|).re := by
    intro t
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, charFun_neg, Complex.conj_re]
  rw [integral_congr_ae (ae_of_all _ heven), integral_comp_abs (f := fun u ↦ (charFun μ u).re)]
  exact congrArg (2 * ·) (integral_re hμ)

end MeasureTheory
