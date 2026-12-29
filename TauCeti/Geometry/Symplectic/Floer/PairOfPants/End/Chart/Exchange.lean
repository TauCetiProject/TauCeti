/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Analysis.Complex.ThricePuncturedSphere.Exchange

/-!
# The positive end charts under the exchange of the inputs

The exchange `σ(w) = 1 - w` of the two inputs of the pair of pants `S = ℂ ∖ {0, 1}`, which is
`z ↦ (1, 0) - z` in real coordinates, permutes the positive end charts `φ'_0` and `φ'_1`
(`TauCeti.Floer.positiveEndChart`) of the inputs. It does not preserve the chart `φ'_∞` of the
output end, which is centred at `0`: it carries the chart `1 + φ'_∞` centred at `1` to `φ'_∞`
rotated by half a period.

## Main results

* `TauCeti.Floer.recenteredEndChart`: the positive end charts with the output end centred at `c`,
  which are `φ'_0`, `φ'_1` and `c + φ'_∞`; centred at `0` they are the positive end charts
  (`TauCeti.Floer.recenteredEndChart_zero`).
* `TauCeti.Floer.const_sub_positiveEndChart_zero`, `TauCeti.Floer.const_sub_positiveEndChart_one`:
  the exchange permutes the end charts of the inputs.
* `TauCeti.Floer.const_sub_recenteredEndChart_one_inf`: the exchange carries the output end chart
  centred at `1` to `φ'_∞`, rotated by half a period.
-/

public section

noncomputable section

open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

/-- **The positive end charts with the output end centred at `c`**: the positive end charts `φ'_0`
and `φ'_1` at the two inputs, and `c + φ'_∞` at the output. -/
def recenteredEndChart (c : ℝ) : Puncture → ℝ × ℝ → ℝ × ℝ
  | .inf => fun ζ ↦ positiveEndChart inf ζ + (c, 0)
  | q => positiveEndChart q

/-- At the output the recentred end chart is `c + φ'_∞`. -/
@[simp]
theorem recenteredEndChart_apply_inf (c : ℝ) (ζ : ℝ × ℝ) :
    recenteredEndChart c inf ζ = positiveEndChart inf ζ + (c, 0) :=
  (rfl)

/-- At the inputs the recentred end charts are the positive end charts. -/
@[simp]
theorem recenteredEndChart_apply_of_ne_inf {q : Puncture} (hq : q ≠ inf) (c : ℝ) :
    recenteredEndChart c q = positiveEndChart q := by
  cases q
  · rfl
  · rfl
  · exact absurd rfl hq

/-- Centred at `0`, the end charts are the positive end charts. -/
@[simp]
theorem recenteredEndChart_zero : recenteredEndChart 0 = positiveEndChart := by
  funext q
  cases q
  · rfl
  · rfl
  · funext ζ
    simp [recenteredEndChart_apply_inf]

/-- The exchange `w ↦ 1 - w` carries the positive end chart at `0` to the one at `1`. -/
theorem const_sub_positiveEndChart_zero (ζ : ℝ × ℝ) :
    (1, 0) - positiveEndChart zero ζ = positiveEndChart one ζ := by
  refine Complex.equivRealProdCLM.symm.injective ?_
  rw [Complex.equivRealProdCLM_symm_prodMk_zero_sub,
    positiveEndChart_of_endSign_eq_one endSign_zero, positiveEndChart_of_endSign_eq_one endSign_one,
    equivRealProdCLM_symm_endChart, equivRealProdCLM_symm_endChart, Complex.ofReal_one,
    one_sub_cylindricalEndLift_zero]

/-- The exchange `w ↦ 1 - w` carries the positive end chart at `1` to the one at `0`. -/
theorem const_sub_positiveEndChart_one (ζ : ℝ × ℝ) :
    (1, 0) - positiveEndChart one ζ = positiveEndChart zero ζ := by
  rw [← const_sub_positiveEndChart_zero, sub_sub_cancel]

/-- The exchange `w ↦ 1 - w` carries the output end chart centred at `1` to the positive end chart
at `∞`, rotated by half a period. -/
theorem const_sub_recenteredEndChart_one_inf (s t : ℝ) :
    (1, 0) - recenteredEndChart 1 inf (s, t) = positiveEndChart inf (s, t + 1 / 2) := by
  have h : positiveEndChart inf (s, t + 1 / 2) = -positiveEndChart inf (s, t) := by
    refine Complex.equivRealProdCLM.symm.injective ?_
    have hz : Complex.equivRealProdCLM.symm (-s, -t) =
        Complex.equivRealProdCLM.symm (-s, -(t + 1 / 2)) + Complex.I / 2 := by
      apply Complex.ext <;> simp
    rw [map_neg, positiveEndChart_inf, positiveEndChart_inf, equivRealProdCLM_symm_endChart,
      equivRealProdCLM_symm_endChart, hz, cylindricalEndLift_inf_add_I_div_two, neg_neg]
  rw [recenteredEndChart_apply_inf, h, sub_add_cancel_right]

end TauCeti.Floer
