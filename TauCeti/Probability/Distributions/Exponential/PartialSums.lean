/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Order.Fin.Tuple
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.TransitionDensity

/-!
# Joint density of successive sums of independent exponential variables

For a sequence with constant initial value and independent exponential spacings of common
rate, the joint density depends only on the last coordinate inside the ordered simplex.
This specializes `ProbabilityTheory.iIndepFun.hasLaw_succ_withDensity_of_sub` to the
exponential law. Using a density supported on the open half-line excludes all ties.
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

private theorem prod_exponentialPDF_sub {n : ℕ} (r : ℝ) (x : Fin (n + 1) → ℝ) :
    (∏ i : Fin n, (Ioi (0 : ℝ)).indicator (exponentialPDF r) (x i.succ - x i.castSucc)) =
      {z : Fin (n + 1) → ℝ | StrictMono z}.indicator
        (fun z ↦ ENNReal.ofReal r ^ n *
          ENNReal.ofReal (exp (-(r * (z (Fin.last n) - z 0))))) x := by
  by_cases hx : StrictMono x
  · rw [indicator_of_mem (mem_ofPred_eq.mpr hx)]
    have he (i : Fin n) : 0 < x i.succ - x i.castSucc :=
      sub_pos.mpr (Fin.strictMono_iff_lt_succ.mp hx i)
    simp only [indicator_of_mem (mem_Ioi.mpr (he _)), exponentialPDF_of_nonneg (he _).le,
      ENNReal.ofReal_mul' (exp_pos _).le, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (exp_pos _).le), ← Real.exp_sum,
      Finset.sum_neg_distrib, ← Finset.mul_sum, Fin.sum_univ_succ_sub_castSucc]
  · rw [indicator_of_notMem hx]
    obtain ⟨i, hi⟩ := not_forall.mp (mt Fin.strictMono_iff_lt_succ.mpr hx)
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (indicator_of_notMem (mt sub_pos.mp hi) _)

/-- A sequence starting at `a` with independent rate-`r` exponential increments has joint
density `r^(n+1) exp(-r (yₙ - a))` on `a < y₀ < ⋯ < yₙ` and zero elsewhere. -/
theorem hasLaw_succ_withDensity_of_sub_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {V : Fin (n + 2) → Ω → ℝ} {a r : ℝ}
    (hind : iIndepFun (fun i : Fin (n + 1) ↦ fun ω ↦ V i.succ ω - V i.castSucc ω) P)
    (hinc : ∀ i : Fin (n + 1), HasLaw (fun ω ↦ V i.succ ω - V i.castSucc ω) (expMeasure r) P)
    (hzero : V 0 =ᵐ[P] fun _ ↦ a) :
    HasLaw (fun ω ↦ fun i : Fin (n + 1) ↦ V i.succ ω)
      (volume.withDensity ({y : Fin (n + 1) → ℝ | (∀ i, a < y i) ∧ StrictMono y}.indicator
        fun y ↦ ENNReal.ofReal r ^ (n + 1) *
          ENNReal.ofReal (exp (-(r * (y (Fin.last n) - a)))))) P := by
  rw [expMeasure_eq_withDensity_restrict_Ioi, ← withDensity_indicator measurableSet_Ioi] at hinc
  have hm : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  have hlaw := hind.hasLaw_succ_withDensity_of_sub hinc
    (fun _ ↦ hm.indicator measurableSet_Ioi) hzero
  convert hlaw using 2
  funext y
  symm
  simpa only [Fin.cons_succ, Fin.cons_zero, ← Fin.succ_last, indicator, mem_ofPred_eq,
    Fin.strictMono_cons] using prod_exponentialPDF_sub r (Fin.cons a y)

end ProbabilityTheory.iIndepFun
