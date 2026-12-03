/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Unitary
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Projection
import TauCeti.MeasureTheory.Function.L2Space.InfiniteDimensional

/-!
# The identity of `L²([0, 1])` is not Hilbert–Schmidt

A Check of SchattenClassesAndSchurMultipliers §2.1: `L²([0, 1])` (Lebesgue measure restricted to
`[0, 1]`) is infinite dimensional, by the disjoint intervals `(1/(n + 2), 1/(n + 1)]`
(`TauCeti.Examples.not_finiteDimensional_Lp_two_unitInterval`), so its identity has infinite
Schatten `2`-gauge (`TauCeti.Examples.schattenGauge_two_id_unitInterval`) and is the integral
operator of no square-integrable kernel (`TauCeti.Examples.not_exists_integralOperatorL2_eq_id`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Examples

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The intervals `(1/(n + 2), 1/(n + 1)]` are pairwise disjoint. -/
private theorem pairwise_disjoint_Ioc_inv :
    Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) := by
  have key {m n : ℕ} (h : m < n) :
      Disjoint (Ioc (1 / ((m : ℝ) + 2)) (1 / ((m : ℝ) + 1)))
        (Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) := by
    refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
    have hmn : (m : ℝ) + 2 ≤ (n : ℝ) + 1 := by
      have : m + 1 ≤ n := h
      have : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      push_cast at this
      linarith
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) hmn
    linarith [hx.1, hx'.2]
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact key h
  · exact (key h).symm

/-- **`L²([0, 1])` is infinite dimensional.** -/
theorem not_finiteDimensional_Lp_two_unitInterval :
    ¬FiniteDimensional 𝕜 (Lp 𝕜 2 (volume.restrict (Icc (0 : ℝ) 1))) := by
  refine not_finiteDimensional_Lp_two_of_pairwise_disjoint (fun _ ↦ measurableSet_Ioc)
    (fun n ↦ ?_) (fun n ↦ ?_) pairwise_disjoint_Ioc_inv
  · exact ((Measure.restrict_apply_le _ _).trans_lt measure_Ioc_lt_top).ne
  · have hsub : Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) ⊆ Icc 0 1 := by
      intro x hx
      refine ⟨(by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2)).trans hx.1.le, hx.2.trans ?_⟩
      rw [div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 hsub, Real.volume_Ioc,
      Ne, ENNReal.ofReal_eq_zero, not_le, sub_pos]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- **Check: the identity of `L²([0, 1])` is not Hilbert–Schmidt.** Its Schatten `2`-gauge is
infinite. -/
theorem schattenGauge_two_id_unitInterval :
    schattenGauge 2 (ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 (volume.restrict (Icc (0 : ℝ) 1)))) =
      ∞ :=
  schattenGauge_id_of_not_finiteDimensional 2 not_finiteDimensional_Lp_two_unitInterval

/-- **Check: the identity of `L²([0, 1])` has no kernel.** It is the integral operator of no
square-integrable kernel on `[0, 1]²`. -/
theorem not_exists_integralOperatorL2_eq_id :
    ¬∃ K : Lp 𝕜 2 ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))),
      integralOperatorL2 _ _ K = ContinuousLinearMap.id 𝕜 _ := by
  rw [exists_integralOperatorL2_eq_iff, schattenGauge_two_id_unitInterval]
  exact lt_irrefl ∞

end TauCeti.Examples
