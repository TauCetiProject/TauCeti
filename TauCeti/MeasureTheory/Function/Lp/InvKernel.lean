/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The kernel `1 / t` against `Lᵖ` functions away from the origin

A function `f` in `Lᵖ` on the real line, `1 ≤ p < ∞`, divided by the variable, is integrable on
`{t | ε < |t|}` for every `ε > 0` (`MeasureTheory.MemLp.integrableOn_inv_smul`). For `p = 1` the
factor `t⁻¹` is bounded there by `ε⁻¹`. For `p > 1` Young's inequality bounds `|t|⁻¹ ‖f t‖` by
`|t| ^ (-q) / q + ‖f t‖ ^ p / p`, with `q` the conjugate exponent, and `|t| ^ (-q)` is integrable
on `{t | ε < |t|}` because `q > 1`. This is the absolute convergence of the truncated Hilbert
transform of an `Lᵖ` function.

## Main results

* `MeasureTheory.MemLp.integrableOn_inv_smul`: integrability of `t⁻¹ • f t` on `{t | ε < |t|}`.

## Provenance

The estimate follows `DLMFMathlib/Analysis/Integral/HilbertKernel.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory

open Set Pointwise in
/-- A function `f` in `Lᵖ` on the real line, `1 ≤ p < ∞`, divided by the variable, is integrable on
`{t | ε < |t|}` for every `ε > 0`. -/
theorem MemLp.integrableOn_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {p : ℝ≥0∞} {ε : ℝ} (hf : MemLp f p) (hp : 1 ≤ p) (hp' : p ≠ ∞) (hε : 0 < ε) :
    IntegrableOn (fun t ↦ t⁻¹ • f t) {t : ℝ | ε < |t|} := by
  have hS := Real.measurableSet_lt_abs ε
  have hmeas : AEStronglyMeasurable (fun t ↦ t⁻¹ • f t) (volume.restrict {t : ℝ | ε < |t|}) :=
    (measurable_inv.aestronglyMeasurable.smul hf.aestronglyMeasurable).restrict
  rcases hp.eq_or_lt with rfl | hp1
  · -- For `p = 1` the kernel is bounded by `ε⁻¹`.
    refine ((memLp_one_iff_integrable.1 hf).norm.const_mul ε⁻¹).integrableOn.mono' hmeas ?_
    refine ae_restrict_of_forall_mem hS fun t ht ↦ ?_
    rw [norm_smul, norm_inv, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (le_of_lt ht)) (norm_nonneg _)
  · -- For `p > 1` use Young's inequality with the conjugate exponent `q`.
    have hpR : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp1
    have hpq := Real.HolderConjugate.conjExponent hpR
    set q := Real.conjExponent p.toReal
    have hIoi : IntegrableOn (fun t : ℝ ↦ |t| ^ (-q)) (Ioi ε) :=
      (integrableOn_Ioi_rpow_of_lt (neg_lt_neg hpq.symm.lt) hε).congr_fun
        (fun t ht ↦ by rw [abs_of_pos (hε.trans ht)]) measurableSet_Ioi
    have hker : IntegrableOn (fun t : ℝ ↦ |t| ^ (-q)) {t : ℝ | ε < |t|} := by
      have hunion : {t : ℝ | ε < |t|} = Ioi ε ∪ -Ioi ε := by
        ext t
        simp only [mem_ofPred_eq, lt_abs, mem_union, mem_Ioi, Set.mem_neg]
      rw [hunion]
      exact hIoi.union (by simpa only [abs_neg] using hIoi.comp_neg)
    have hpow := (hf.integrable_norm_rpow (zero_lt_one.trans hp1).ne' hp').integrableOn
      (s := {t : ℝ | ε < |t|})
    refine ((hker.div_const q).add (hpow.div_const p.toReal)).mono' hmeas ?_
    refine ae_restrict_of_forall_mem hS fun t _ ↦ ?_
    have h := Real.young_inequality_of_nonneg (inv_nonneg.2 (abs_nonneg t)) (norm_nonneg (f t))
      hpq.symm
    rw [norm_smul, norm_inv, Real.norm_eq_abs]
    refine h.trans_eq ?_
    simp only [Pi.add_apply, Real.inv_rpow (abs_nonneg t), Real.rpow_neg (abs_nonneg t)]

end MeasureTheory
