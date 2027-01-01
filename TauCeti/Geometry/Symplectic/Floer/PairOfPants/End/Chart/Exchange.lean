/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Analysis.Complex.ThricePuncturedSphere.Exchange

/-!
# The positive end charts under the exchange of the inputs

The exchange `σ(w) = 1 - w` of the two inputs of the pair of pants `S = ℂ ∖ {0, 1}`, which is
`z ↦ (1, 0) - z` in real coordinates, permutes the positive end charts `φ'_0` and `φ'_1`
(`TauCeti.Floer.positiveEndChart`) of the inputs. It does not preserve the chart `φ'_∞` of the
output end, which is centred at `0`: it carries the chart `c + φ'_∞` centred at `c` to the chart
`(1 - c) + φ'_∞` centred at `1 - c`, rotated by half a period.

## Main definitions

* `TauCeti.Floer.exchangeHomeomorph`: the exchange as a homeomorphism of `S`.

## Main results

* `TauCeti.Floer.recenteredEndChart`: the positive end charts with the output end centred at `c`,
  which are `φ'_0`, `φ'_1` and `c + φ'_∞`; centred at `0` they are the positive end charts
  (`TauCeti.Floer.recenteredEndChart_zero`), and in general they are the positive end charts moved
  by `TauCeti.Floer.endOffset` (`TauCeti.Floer.recenteredEndChart_eq_add_endOffset`).
* `TauCeti.Floer.const_sub_positiveEndChart_zero`, `TauCeti.Floer.const_sub_positiveEndChart_one`:
  the exchange permutes the positive end charts of the inputs, and likewise the end charts
  (`TauCeti.Floer.const_sub_endChart_zero`, `TauCeti.Floer.const_sub_endChart_one`).
* `TauCeti.Floer.const_sub_recenteredEndChart_inf`: the exchange carries the output end chart
  centred at `c` to the one centred at `1 - c`, rotated by half a period, and likewise for the
  output end chart `φ_∞` (`TauCeti.Floer.const_sub_endChart_inf_add`).
-/

public section

noncomputable section

open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

/-- **The positive end charts with the output end centred at `c`**: the positive end charts `φ'_0`
and `φ'_1` at the two inputs, and `c + φ'_∞` at the output. For `0 ≤ c ≤ 1` these are the ends on
which the member `c` of the input-exchange family `TauCeti.Floer.exchangePerturbation` is
cylindrical. -/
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

/-- The recentred end charts are the positive end charts moved by the offsets of the ends. -/
theorem recenteredEndChart_eq_add_endOffset (c : ℝ) (q : Puncture) (ζ : ℝ × ℝ) :
    recenteredEndChart c q ζ = positiveEndChart q ζ + endOffset c q := by
  by_cases hq : q = inf
  · subst hq
    rw [recenteredEndChart_apply_inf, endOffset_inf]
  · rw [recenteredEndChart_apply_of_ne_inf hq, endOffset_of_ne hq, add_zero]

/-- The recentred end charts have period one in the angular coordinate. -/
theorem recenteredEndChart_add_one (c : ℝ) (q : Puncture) (s t : ℝ) :
    recenteredEndChart c q (s, t + 1) = recenteredEndChart c q (s, t) := by
  rw [recenteredEndChart_eq_add_endOffset, recenteredEndChart_eq_add_endOffset,
    positiveEndChart_add_one]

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

/-- The exchange `w ↦ 1 - w` carries the end chart at `0` to the one at `1`. -/
theorem const_sub_endChart_zero (z : ℝ × ℝ) : (1, 0) - endChart zero z = endChart one z := by
  simpa only [positiveEndChart_of_endSign_eq_one endSign_zero,
    positiveEndChart_of_endSign_eq_one endSign_one] using const_sub_positiveEndChart_zero z

/-- The exchange `w ↦ 1 - w` carries the end chart at `1` to the one at `0`. -/
theorem const_sub_endChart_one (z : ℝ × ℝ) : (1, 0) - endChart one z = endChart zero z := by
  rw [← const_sub_endChart_zero, sub_sub_cancel]

/-- The exchange `w ↦ 1 - w` carries the output end chart centred at `c` to the output end chart
centred at `1 - c`, rotated by half a period. -/
theorem const_sub_recenteredEndChart_inf (c s t : ℝ) :
    (1, 0) - recenteredEndChart c inf (s, t) = recenteredEndChart (1 - c) inf (s, t + 1 / 2) := by
  rw [recenteredEndChart_apply_inf, recenteredEndChart_apply_inf, positiveEndChart_inf_add_half]
  ext
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_neg]
    ring
  · simp only [Prod.snd_sub, Prod.snd_add, add_zero, zero_sub, Prod.snd_neg]

/-- The exchange `w ↦ 1 - w` carries the output end chart `φ_∞` moved to the centre `1 - c` to the
one moved to the centre `c`, rotated by half a period. -/
theorem const_sub_endChart_inf_add (c s t : ℝ) :
    (1, 0) - (endChart inf (s, t) + (1 - c, 0)) = endChart inf (s, t + 1 / 2) + (c, 0) := by
  rw [endChart_inf_add_half]
  ext
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_neg]
    ring
  · simp only [Prod.snd_sub, Prod.snd_add, add_zero, zero_sub, Prod.snd_neg]

/-- **The exchange of the inputs of the pair of pants**, `w ↦ 1 - w`, as a homeomorphism of `S`. In
real coordinates it is `z ↦ (1, 0) - z`. -/
def exchangeHomeomorph : thricePuncturedSphereReal ≃ₜ thricePuncturedSphereReal :=
  (Homeomorph.subLeft ((1, 0) : ℝ × ℝ)).subtype fun z ↦
    (const_sub_mem_thricePuncturedSphereReal_iff z).symm

@[simp]
theorem coe_exchangeHomeomorph (z : thricePuncturedSphereReal) :
    (exchangeHomeomorph z : ℝ × ℝ) = (1, 0) - (z : ℝ × ℝ) :=
  (rfl)

/-- The exchange of the inputs is an involution. -/
@[simp]
theorem exchangeHomeomorph_exchangeHomeomorph (z : thricePuncturedSphereReal) :
    exchangeHomeomorph (exchangeHomeomorph z) = z :=
  Subtype.ext (by simp only [coe_exchangeHomeomorph, sub_sub_cancel])

/-- The exchange of the inputs is its own inverse. -/
@[simp]
theorem exchangeHomeomorph_symm : exchangeHomeomorph.symm = exchangeHomeomorph :=
  Homeomorph.ext fun z ↦ exchangeHomeomorph.symm_apply_eq.2
    (exchangeHomeomorph_exchangeHomeomorph z).symm

end TauCeti.Floer
