/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Basic.Real.Sign

/-!
# Measurability, essential boundedness and odd extensions of the real sign function

The real sign function is measurable, so it can be composed with measurable real-valued
parameters even at their zeros. With complex values it is essentially bounded
(`TauCeti.memLp_top_ofReal_sign`).

The odd extension `x ↦ sign x • f |x|` of a function `f` is odd (`TauCeti.odd_sign_smul_comp_abs`),
and it is integrable on the real line when `f` is integrable on `(0, ∞)`
(`MeasureTheory.IntegrableOn.integrable_sign_smul_comp_abs`).

`MeasureTheory.IntegrableOn.integrable_sign_smul_comp_abs` is adapted from B. Braams, `lean-SFIT`
(<https://github.com/bjbraams/lean-SFIT>), file `SFIT/Fourier/Basic/CosineSine.lean`.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The real sign function is measurable. -/
@[fun_prop]
theorem measurable_real_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite (by measurability) measurable_const
    (Measurable.ite (by measurability) measurable_const measurable_const)

/-- The odd extension `x ↦ sign x • f |x|` of a function `f` on the real line is odd. -/
theorem odd_sign_smul_comp_abs {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℝ → E) :
    Function.Odd fun x : ℝ ↦ Real.sign x • f |x| := fun x ↦ by
  simp only [Real.sign_neg, abs_neg, neg_smul]

open Complex
open scoped ENNReal

/-- The sign function, with complex values, is essentially bounded for every measure on `ℝ`. -/
theorem memLp_top_ofReal_sign (μ : Measure ℝ) :
    MemLp (fun x : ℝ ↦ (Real.sign x : ℂ)) ∞ μ :=
  memLp_top_of_bound (measurable_ofReal.comp measurable_real_sign).aestronglyMeasurable 1
    (.of_forall fun x ↦ by simpa using Real.abs_sign_le_one x)

end TauCeti

/-- The odd extension `x ↦ sign x • f |x|` of a function that is integrable on the positive
half-line is integrable on the whole real line, for any reflection-invariant measure. The value
at `0` is `0`, so an atom at the origin does no harm. -/
theorem MeasureTheory.IntegrableOn.integrable_sign_smul_comp_abs {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} [μ.IsNegInvariant] {f : ℝ → E}
    (hf : IntegrableOn f (Ioi 0) μ) : Integrable (fun x : ℝ ↦ Real.sign x • f |x|) μ := by
  have hi : Integrable ((Ioi 0).indicator f) μ := hf.integrable_indicator measurableSet_Ioi
  refine (hi.sub hi.comp_neg).congr (.of_forall fun x ↦ ?_)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, hx.not_gt, Real.sign_of_neg hx, abs_of_neg hx]
  · simp
  · simp [hx, hx.not_gt, Real.sign_of_pos hx, abs_of_pos hx]
