/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Hölder functions and integrals

A common Hölder bound for an interval-integrable family passes to its integral, multiplied
by the length of the interval. In particular, averaging over the unit interval preserves
the Hölder constant. This is used for the entries of segment-averaged inverse matrices.

The argument is adapted from the
[KLS formalization](https://github.com/human-ai-mathematics/kls-lean/tree/e60bc39b18ef691263c66e2dba8d64726f18060d/formalization/FunctionalInequalities/Analysis/Matrix).

A function on the line that is Hölder of positive order on a ball around `x` has its odd
difference quotient `(f(x - t) - f(x + t)) / t` integrable near `0`
(`HolderOnWith.integrableOn_Ioo_inv_smul_sub`), since it is `O(t ^ (r - 1))` there.
This estimate is adapted from B. Braams, `lean-SFIT`
(<https://github.com/bjbraams/lean-SFIT>, commit `33d8c89`), file `SFIT/Hilbert/Pointwise.lean`.
-/

public section

open Set MeasureTheory Metric
open scoped NNReal

namespace TauCeti

/-- Integrating a uniformly Hölder family over an interval multiplies its Hölder constant
by the interval length. -/
theorem holderWith_intervalIntegral {X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (q : ℝ → X → Y) (C r : ℝ≥0) {a b : ℝ}
    (hq : ∀ x, IntervalIntegrable (fun t => q t x) volume a b)
    (hh : ∀ t ∈ uIoc a b, HolderWith C r (q t)) :
    HolderWith (‖b - a‖₊ * C) r (fun x => ∫ t in a..b, q t x) := by
  refine holderOnWith_univ.1 (HolderOnWith.of_dist_le ?_)
  intro x _ y _
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hq x) (hq y)]
  have hbound : ∀ t ∈ uIoc a b, ‖q t x - q t y‖ ≤ (C : ℝ) * dist x y ^ (r : ℝ) :=
    fun t ht => by simpa only [dist_eq_norm] using (hh t ht).dist_le x y
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  refine h.trans_eq ?_
  simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
  ring

end TauCeti

/-- Near `0`, the odd difference of a function that is Hölder continuous of positive order on a
ball around `x`, divided by `t`, is dominated by an integrable power of `t`. -/
theorem HolderOnWith.integrableOn_Ioo_inv_smul_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {x δ : ℝ} {C r : ℝ≥0}
    (hH : HolderOnWith C r f (ball x δ)) (hr : 0 < r) :
    IntegrableOn (fun t ↦ t⁻¹ • (f (x - t) - f (x + t))) (Ioo 0 δ) := by
  rcases le_or_gt δ 0 with hδ | hδ
  · simp [Ioo_eq_empty_of_le hδ]
  have hmem : ∀ t ∈ Ioo 0 δ, x - t ∈ ball x δ ∧ x + t ∈ ball x δ := fun t ht ↦ by
    simp only [mem_ball, Real.dist_eq, sub_sub_cancel_left, add_sub_cancel_left, abs_neg,
      abs_of_pos ht.1]
    exact ⟨ht.2, ht.2⟩
  have hcont : ContinuousOn (fun t ↦ t⁻¹ • (f (x - t) - f (x + t))) (Ioo 0 δ) := by
    refine (continuousOn_inv₀.mono fun t (ht : t ∈ Ioo 0 δ) ↦ ht.1.ne').smul
      ((?_ : ContinuousOn _ _).sub ?_)
    · exact (hH.continuousOn hr).comp (by fun_prop) fun t ht ↦ (hmem t ht).1
    · exact (hH.continuousOn hr).comp (by fun_prop) fun t ht ↦ (hmem t ht).2
  have hpow : IntegrableOn (fun t : ℝ ↦ ((C : ℝ) * 2 ^ (r : ℝ)) * t ^ ((r : ℝ) - 1))
      (Ioo 0 δ) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ).2 (by linarith [NNReal.coe_pos.2 hr])
      ).const_mul _
  refine hpow.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun t ht ↦ ?_))
  exact hH.norm_inv_smul_sub_le ht
