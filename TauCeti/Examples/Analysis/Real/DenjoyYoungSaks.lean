/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Analysis.Real.DiniDeriv.DenjoyYoungSaks

/-!
# Checks for the Denjoy–Young–Saks theorem

* For a monotone function the lower Dini derivatives are nonnegative, so the theorem contains
  Lebesgue's theorem that a monotone function is differentiable almost everywhere.
* An arbitrary function, measurable or not, has slopes tending to `+∞` from the right only on a
  null set. In particular the points with an infinite derivative form a null set.
* At `0`, the function `|x|` has right Dini derivatives `1` and left Dini derivatives `-1`, so none
  of the four alternatives of `TauCeti.Real.ae_dini_alternatives` holds: the exceptional null set
  cannot be dropped.
* The indicator function of the rationals has `D⁺ = ⊤`, `D₋ = ⊥` and `D₊ = D⁻ = 0` at every
  irrational point. So the second alternative can hold almost everywhere, and the theorem is not a
  statement about differentiability.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.Examples.DenjoyYoungSaks

open TauCeti.Real

/-! ## Two consequences -/

/-- Lebesgue's theorem from the Denjoy–Young–Saks theorem; Mathlib has it as
`Monotone.ae_differentiableAt`. -/
example {f : ℝ → ℝ} (hf : Monotone f) : ∀ᵐ x, DifferentiableAt ℝ f x := by
  have hslope (x y : ℝ) : (0 : EReal) ≤ slope f x y := by
    exact_mod_cast (hf.monotoneOn univ).slope_nonneg (mem_univ x) (mem_univ y)
  have hbot {l : Filter ℝ} (x : ℝ) : liminf (fun y ↦ (slope f x y : EReal)) l ≠ ⊥ :=
    ne_bot_of_le_ne_bot EReal.zero_ne_bot
      (le_liminf_of_le (by isBoundedDefault) (.of_forall (hslope x)))
  filter_upwards [ae_differentiableAt_of_dini f] with x hx
  exact hx (.inr (lowerLeftDini_def f x ▸ hbot x)) (.inr (lowerRightDini_def f x ▸ hbot x))

/-- An arbitrary function has a right derivative equal to `+∞` only on a null set. -/
example (f : ℝ → ℝ) : volume {x | Tendsto (slope f x) (𝓝[>] x) atTop} = 0 := by
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_lowerDini_ne_top_and_upperDini_ne_bot f] with x hx h
  exact hx.1 ((lowerRightDini_def f x).trans (EReal.tendsto_coe_atTop.comp h).liminf_eq)

/-! ## The absolute value at the origin -/

/-- At `0` the function `|x|` has right Dini derivatives `1` and left Dini derivatives `-1`. -/
theorem dini_abs_zero :
    upperRightDini (|·|) 0 = (1 : ℝ) ∧ lowerRightDini (|·|) 0 = (1 : ℝ) ∧
      upperLeftDini (|·|) 0 = (-1 : ℝ) ∧ lowerLeftDini (|·|) 0 = (-1 : ℝ) := by
  refine and_assoc.1 ⟨hasDerivWithinAt_Ioi_iff_dini.1 ?_, hasDerivWithinAt_Iio_iff_dini.1 ?_⟩
  · exact (hasDerivWithinAt_id 0 _).congr (fun x hx ↦ abs_of_pos hx) abs_zero
  · exact (hasDerivWithinAt_id 0 _).neg.congr (fun x hx ↦ abs_of_neg hx) (by simp)

/-! ## The indicator function of the rationals -/

/-- The indicator function of the rational numbers. -/
noncomputable def ratIndicator : ℝ → ℝ := (range ((↑) : ℚ → ℝ)).indicator 1

theorem ratIndicator_ratCast (q : ℚ) : ratIndicator q = 1 :=
  indicator_of_mem (mem_range_self q) _

theorem ratIndicator_of_irrational {x : ℝ} (hx : Irrational x) : ratIndicator x = 0 :=
  indicator_of_notMem hx _

theorem ratIndicator_neg (x : ℝ) : ratIndicator (-x) = ratIndicator x := by
  by_cases hx : Irrational x
  · rw [ratIndicator_of_irrational hx, ratIndicator_of_irrational hx.neg]
  · obtain ⟨q, rfl⟩ := not_not.1 hx
    rw [← Rat.cast_neg, ratIndicator_ratCast, ratIndicator_ratCast]

/-- At an irrational point the right Dini derivatives of the indicator function of the rationals
are `⊤` and `0`. -/
theorem rightDini_ratIndicator {x : ℝ} (hx : Irrational x) :
    upperRightDini ratIndicator x = ⊤ ∧ lowerRightDini ratIndicator x = 0 := by
  rw [upperRightDini_def, lowerRightDini_def]
  constructor
  · -- The slopes from `x` to the rational numbers on its right are not bounded.
    refine EReal.eq_top_iff_forall_lt _ |>.2 fun r ↦ ?_
    refine (EReal.coe_lt_coe_iff.2 (lt_add_one r)).trans_le
      (le_limsup_of_frequently_le ((nhdsGT_basis x).frequently_iff.2 fun u hu ↦ ?_))
    obtain ⟨q, hxq, hq⟩ := exists_rat_btwn (lt_min hu (lt_add_of_pos_right x
      (by positivity : 0 < 1 / (|r + 1| + 1))))
    refine ⟨q, ⟨hxq, hq.trans_le (min_le_left _ _)⟩, EReal.coe_le_coe_iff.2 ?_⟩
    have hqx : 0 < q - x := sub_pos.2 hxq
    have hq' : (q - x) * (|r + 1| + 1) < 1 :=
      (lt_div_iff₀ (by positivity)).1 (sub_lt_iff_lt_add'.2 (hq.trans_le (min_le_right _ _)))
    rw [slope_def_field, ratIndicator_ratCast, ratIndicator_of_irrational hx, sub_zero,
      le_div_iff₀ hqx]
    nlinarith [le_abs_self (r + 1)]
  · -- The slopes from `x` to points on its right are nonnegative, and `0` at irrational points.
    apply le_antisymm
    · refine liminf_le_of_frequently_le ((nhdsGT_basis x).frequently_iff.2 fun u hu ↦ ?_)
      obtain ⟨y, hy, hyI⟩ := exists_irrational_btwn hu
      refine ⟨y, hyI, ?_⟩
      simp [slope_def_field, ratIndicator_of_irrational, hy, hx]
    · refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field, ratIndicator_of_irrational hx, sub_zero]
      exact_mod_cast div_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) y)
        (sub_nonneg.2 (le_of_lt hy))

/-- The indicator function of the rationals satisfies the second alternative of the
Denjoy–Young–Saks theorem, with the finite value `0`, at every irrational point. -/
theorem dini_ratIndicator {x : ℝ} (hx : Irrational x) :
    upperRightDini ratIndicator x = ⊤ ∧ lowerLeftDini ratIndicator x = ⊥ ∧
      lowerRightDini ratIndicator x = 0 ∧ upperLeftDini ratIndicator x = 0 := by
  have hneg : (fun t ↦ ratIndicator (-t)) = ratIndicator := funext ratIndicator_neg
  obtain ⟨h₁, h₂⟩ := rightDini_ratIndicator hx
  obtain ⟨h₃, h₄⟩ := rightDini_ratIndicator hx.neg
  refine ⟨h₁, ?_, h₂, ?_⟩
  · rw [← hneg, lowerLeftDini_comp_neg, h₃, EReal.neg_top]
  · rw [← hneg, upperLeftDini_comp_neg, h₄, neg_zero]

end TauCeti.Examples.DenjoyYoungSaks
