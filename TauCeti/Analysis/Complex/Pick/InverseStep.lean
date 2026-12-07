/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pick.Schur
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# The inverse Schur step

The inverse Schur step `schurUnstep γ g` is `z ↦ (γ + z g z) / (1 + conj γ z g z)`. It undoes the
Schur step `schurStep`: for `‖γ‖ < 1` and a Schur function `g`, it is a Schur function with value
`γ` at `0` whose Schur step is `g` on the open unit disc, and a Schur function `f` with
`‖f 0‖ < 1` is the inverse step at `f 0` of its own Schur step on the disc.

## Main definitions

* `TauCeti.schurUnstep`: the inverse Schur step.

## Main statements

* `TauCeti.IsSchurFunction.schurUnstep`: for `‖γ‖ < 1`, the inverse step of a Schur function is a
  Schur function.
* `TauCeti.schurUnstep_apply_zero`: its value at `0` is `γ`.
* `TauCeti.eqOn_schurStep_schurUnstep`: its Schur step is `g` on the open unit disc.
* `TauCeti.eqOn_schurUnstep_schurStep`: conversely, `schurUnstep (f 0) (schurStep f)` equals `f`
  on the open unit disc when `‖f 0‖ < 1` and `f` maps the disc into the closed disc.

## References

* B. Simon, *OPUC on one foot*, arXiv:math/0502485, version 1 (February 2005), published in
  Bull. Amer. Math. Soc. 42 (2005): the Schur algorithm (3.1), p. 7.
-/

public section

open Metric Set Filter Topology

namespace TauCeti

/-- The inverse Schur step `z ↦ (γ + z g z) / (1 + conj γ z g z)`. For `‖γ‖ < 1` it inverts the
Schur step (Simon, *OPUC on one foot*, (3.1)). -/
noncomputable def schurUnstep (γ : ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (γ + z * g z) / (1 + (starRingEnd ℂ) γ * z * g z)

/-- The defining formula of the inverse Schur step. -/
theorem schurUnstep_apply (γ : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    schurUnstep γ g z = (γ + z * g z) / (1 + (starRingEnd ℂ) γ * z * g z) := by
  rw [schurUnstep]

/-- The inverse Schur step at `γ` takes the value `γ` at `0`. -/
@[simp]
theorem schurUnstep_apply_zero (γ : ℂ) (g : ℂ → ℂ) : schurUnstep γ g 0 = γ := by
  simp [schurUnstep_apply]

/-- The inverse Schur step at `0` multiplies `g` by the variable. -/
@[simp]
theorem schurUnstep_zero (g : ℂ → ℂ) : schurUnstep 0 g = fun z ↦ z * g z := by
  ext z
  simp [schurUnstep_apply]

/-- The inverse Schur step at `γ` is the Moebius formula centred at `-γ` applied to `z * g z`. -/
theorem schurUnstep_eq_unitDiscMoebiusFormula (γ : ℂ) (g : ℂ → ℂ) :
    schurUnstep γ g =
      fun z ↦ (z * g z - -γ) / (1 - (starRingEnd ℂ) (-γ) * (z * g z)) := by
  ext z
  rw [schurUnstep_apply, sub_neg_eq_add, add_comm (z * g z), map_neg, neg_mul, sub_neg_eq_add,
    mul_assoc]

/-- If `g` maps the open unit disc into the closed unit disc, then `z ↦ z * g z` maps the open
unit disc into itself. -/
private lemma mapsTo_ball_mul_self {g : ℂ → ℂ} (hg : MapsTo g (ball 0 1) (closedBall 0 1)) :
    MapsTo (fun z ↦ z * g z) (ball 0 1) (ball 0 1) := by
  intro z hz
  have h₁ := mem_ball_zero_iff.mp hz
  have h₂ := mem_closedBall_zero_iff.mp (hg hz)
  rw [mem_ball_zero_iff, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg z) h₂).trans_lt h₁

/-- For `‖γ‖ < 1`, the inverse Schur step of a Schur function is a Schur function. -/
theorem IsSchurFunction.schurUnstep {γ : ℂ} (hγ : ‖γ‖ < 1) {g : ℂ → ℂ}
    (hg : IsSchurFunction g) : IsSchurFunction (schurUnstep γ g) := by
  rw [schurUnstep_eq_unitDiscMoebiusFormula]
  exact isSchurFunction_unitDiscMoebiusFormula_comp (by rwa [norm_neg])
    (differentiableOn_id.mul hg.differentiableOn) (mapsTo_ball_mul_self hg.mapsTo)

/-- For `‖γ‖ < 1` and a function `g` that maps the open unit disc into the closed unit disc and
is continuous at `0`, the Schur step of `schurUnstep γ g` equals `g` on the open unit disc. -/
theorem eqOn_schurStep_schurUnstep {γ : ℂ} (hγ : ‖γ‖ < 1) {g : ℂ → ℂ}
    (hg : MapsTo g (ball 0 1) (closedBall 0 1)) (hg₀ : ContinuousAt g 0) :
    EqOn (schurStep (schurUnstep γ g)) g (ball 0 1) := by
  have hconj : EqOn (schwarzPickConjugate (schurUnstep γ g) 0) (fun z ↦ z * g z) (ball 0 1) := by
    intro z hz
    have hinv := leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -γ) (by rwa [norm_neg])
      (mapsTo_ball_mul_self hg hz)
    rw [schwarzPickConjugate_zero_apply, schurUnstep_apply_zero,
      schurUnstep_eq_unitDiscMoebiusFormula]
    simpa only [neg_neg] using hinv
  have hev : schwarzPickConjugate (schurUnstep γ g) 0 =ᶠ[𝓝 0] fun z ↦ z * g z :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hconj
  intro z hz
  rw [schurStep_eq_dslope_schwarzPickConjugate]
  rcases eq_or_ne z 0 with rfl | hne
  · rw [dslope_same, hev.deriv_eq]
    have hd : HasDerivAt (fun z ↦ z * g z) (g 0) 0 := by
      rw [hasDerivAt_iff_tendsto_slope]
      refine (hg₀.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [slope_def_field, zero_mul, sub_zero, sub_zero, mul_div_cancel_left₀ _ hz]
    exact hd.deriv
  · rw [dslope_of_ne _ hne, slope_def_field, hconj hz, schwarzPickConjugate_apply_zero]
    simp only [sub_zero]
    exact mul_div_cancel_left₀ _ hne

/-- At a point `z` where `1 - conj (f 0) * f 0` and `1 - conj (f 0) * f z` do not vanish, the
inverse Schur step at `f 0` of the Schur step of `f` takes the value `f z`. -/
theorem schurUnstep_schurStep_apply {f : ℂ → ℂ} {z : ℂ}
    (h₀ : 1 - (starRingEnd ℂ) (f 0) * f 0 ≠ 0) (hz : 1 - (starRingEnd ℂ) (f 0) * f z ≠ 0) :
    schurUnstep (f 0) (schurStep f) z = f z := by
  rcases eq_or_ne z 0 with rfl | hne
  · exact schurUnstep_apply_zero _ _
  · rw [schurUnstep_eq_unitDiscMoebiusFormula]
    simp only [schurStep_apply_of_ne hne, mul_div_cancel₀ _ hne, map_neg, neg_mul,
      sub_neg_eq_add]
    exact unitDiscMoebiusFormula_neg_apply_unitDiscMoebiusFormula hz h₀

/-- If `f` maps the open unit disc into the closed unit disc and `‖f 0‖ < 1`, then the inverse
Schur step at `f 0` of the Schur step of `f` equals `f` on the open unit disc. -/
theorem eqOn_schurUnstep_schurStep {f : ℂ → ℂ} (hf : MapsTo f (ball 0 1) (closedBall 0 1))
    (h₀ : ‖f 0‖ < 1) : EqOn (schurUnstep (f 0) (schurStep f)) f (ball 0 1) := fun _ hz ↦
  schurUnstep_schurStep_apply (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one h₀.le h₀)
    (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp (hf hz)) h₀)

end TauCeti
