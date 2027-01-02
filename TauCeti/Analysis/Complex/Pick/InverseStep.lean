/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pick.Schur
import TauCeti.Analysis.Calculus.Deriv.Mul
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
* `TauCeti.schurUnstep_one`: the inverse step of `1` is `(z + γ) / (1 + conj γ * z)`.
* `TauCeti.hasDerivAt_schurUnstep_zero`: its derivative at `0` is `(1 - conj γ * γ) * g 0`.
* `TauCeti.schurStep_schurUnstep_apply`: for `g` continuous at `0`, its Schur step takes the
  value `g z` at each `z` with `z * g z` in the open unit disc.
* `TauCeti.eventuallyEq_schurStep_schurUnstep`: for `g` continuous at `0`, its Schur step equals
  `g` near `0`.
* `TauCeti.eqOn_schurStep_schurUnstep`: its Schur step is `g` on the open unit disc.
* `TauCeti.eqOn_schurUnstep_iff`: the inverse step is injective on functions on the open unit disc.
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

/-- The inverse Schur step of a function continuous at `0` is continuous at `0`. -/
theorem continuousAt_schurUnstep_zero (γ : ℂ) {g : ℂ → ℂ} (hg : ContinuousAt g 0) :
    ContinuousAt (schurUnstep γ g) 0 :=
  ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)

/-- The inverse Schur step at `γ` takes the value `γ` at `0`. -/
@[simp]
theorem schurUnstep_apply_zero (γ : ℂ) (g : ℂ → ℂ) : schurUnstep γ g 0 = γ := by
  simp [schurUnstep_apply]

/-- The inverse Schur step at `0` multiplies `g` by the variable. -/
@[simp]
theorem schurUnstep_zero (g : ℂ → ℂ) : schurUnstep 0 g = fun z ↦ z * g z := by
  ext z
  simp [schurUnstep_apply]

/-- The inverse Schur step at `γ` of the constant `1` is `(z + γ) / (1 + conj γ * z)`, a disc
automorphism for `‖γ‖ < 1`. -/
theorem schurUnstep_one (γ : ℂ) :
    schurUnstep γ (fun _ ↦ 1) = fun z ↦ (z + γ) / (1 + (starRingEnd ℂ) γ * z) := by
  ext z
  rw [schurUnstep_apply, mul_one, mul_one, add_comm]

/-- The inverse Schur step at `γ` is the Moebius formula centred at `-γ` applied to `z * g z`. -/
theorem schurUnstep_eq_unitDiscMoebiusFormula (γ : ℂ) (g : ℂ → ℂ) :
    schurUnstep γ g =
      fun z ↦ (z * g z - -γ) / (1 - (starRingEnd ℂ) (-γ) * (z * g z)) := by
  ext z
  rw [schurUnstep_apply, sub_neg_eq_add, add_comm (z * g z), map_neg, neg_mul, sub_neg_eq_add,
    mul_assoc]

/-- The inverse Schur step at `γ` of a function `g` continuous at `0` has derivative
`(1 - conj γ * γ) * g 0` at `0`. -/
theorem hasDerivAt_schurUnstep_zero (γ : ℂ) {g : ℂ → ℂ} (hg : ContinuousAt g 0) :
    HasDerivAt (schurUnstep γ g) ((1 - (starRingEnd ℂ) γ * γ) * g 0) 0 := by
  have hd : HasDerivAt (fun w ↦ w * g w) (g 0) 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).smul_of_eq_zero hg rfl
  have h := (hd.const_add γ).fun_div ((hd.const_mul ((starRingEnd ℂ) γ)).const_add 1) (by simp)
  refine (h.congr_deriv (by simp; ring)).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
  rw [schurUnstep_apply, mul_assoc]

/-- For `‖γ‖ < 1`, the inverse Schur step of a Schur function is a Schur function. -/
theorem IsSchurFunction.schurUnstep {γ : ℂ} (hγ : ‖γ‖ < 1) {g : ℂ → ℂ}
    (hg : IsSchurFunction g) : IsSchurFunction (schurUnstep γ g) := by
  rw [schurUnstep_eq_unitDiscMoebiusFormula]
  exact isSchurFunction_unitDiscMoebiusFormula_comp (by rwa [norm_neg])
    (differentiableOn_id.mul hg.differentiableOn)
    (mapsTo_ball_id_mul_of_mapsTo_closedBall hg.mapsTo)

/-- If `g` is continuous at `0`, then `z * g z` lies in the open unit disc for `z` near `0`. -/
private theorem eventually_mul_mem_ball {g : ℂ → ℂ} (hg₀ : ContinuousAt g 0) :
    ∀ᶠ z in 𝓝 0, z * g z ∈ ball (0 : ℂ) 1 :=
  (continuousAt_id.mul hg₀).eventually_mem (by simpa using ball_mem_nhds (0 : ℂ) one_pos)

/-- For `‖γ‖ < 1`, a function `g` that is continuous at `0`, and a point `z` with `z * g z` in the
open unit disc, the Schur step of `schurUnstep γ g` takes the value `g z` at `z`. -/
theorem schurStep_schurUnstep_apply {γ : ℂ} (hγ : ‖γ‖ < 1) {g : ℂ → ℂ}
    (hg₀ : ContinuousAt g 0) {z : ℂ} (hz : z * g z ∈ ball (0 : ℂ) 1) :
    schurStep (schurUnstep γ g) z = g z := by
  -- Where `w * g w` lies in the open unit disc, the Moebius factor at `-γ` inverts.
  have hconj : ∀ w, w * g w ∈ ball (0 : ℂ) 1 →
      schwarzPickConjugate (schurUnstep γ g) 0 w = w * g w := by
    intro w hw
    have hinv := leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -γ) (by rwa [norm_neg]) hw
    rw [schwarzPickConjugate_zero_apply, schurUnstep_apply_zero,
      schurUnstep_eq_unitDiscMoebiusFormula]
    simpa only [neg_neg] using hinv
  rw [schurStep_eq_dslope_schwarzPickConjugate]
  rcases eq_or_ne z 0 with rfl | hne
  · have hev : schwarzPickConjugate (schurUnstep γ g) 0 =ᶠ[𝓝 0] fun w ↦ w * g w :=
      (eventually_mul_mem_ball hg₀).mono hconj
    have hd : HasDerivAt (fun w ↦ w * g w) (g 0) 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).smul_of_eq_zero hg₀ rfl
    rw [dslope_same, hev.deriv_eq, hd.deriv]
  · simp only [dslope_of_ne _ hne, slope_def_field, hconj z hz, schwarzPickConjugate_apply_zero,
      sub_zero, mul_div_cancel_left₀ _ hne]

/-- For `‖γ‖ < 1` and a function `g` that is continuous at `0`, the Schur step of
`schurUnstep γ g` equals `g` near `0`. -/
theorem eventuallyEq_schurStep_schurUnstep {γ : ℂ} (hγ : ‖γ‖ < 1) {g : ℂ → ℂ}
    (hg₀ : ContinuousAt g 0) : schurStep (schurUnstep γ g) =ᶠ[𝓝 0] g :=
  (eventually_mul_mem_ball hg₀).mono fun _ hz ↦ schurStep_schurUnstep_apply hγ hg₀ hz

/-- For `‖γ‖ < 1` and a function `g` that maps the open unit disc into the closed unit disc and
is continuous at `0`, the Schur step of `schurUnstep γ g` equals `g` on the open unit disc. -/
theorem eqOn_schurStep_schurUnstep {γ : ℂ} (hγ : ‖γ‖ < 1) {g : ℂ → ℂ}
    (hg : MapsTo g (ball 0 1) (closedBall 0 1)) (hg₀ : ContinuousAt g 0) :
    EqOn (schurStep (schurUnstep γ g)) g (ball 0 1) := fun _ hz ↦
  schurStep_schurUnstep_apply hγ hg₀ (mapsTo_ball_id_mul_of_mapsTo_closedBall hg hz)

/-- **The inverse Schur step is injective on the disc.** For `‖γ‖ < 1` and functions `f`, `g`
that map the open unit disc into the closed unit disc and are continuous at `0`, the inverse Schur
steps `schurUnstep γ f` and `schurUnstep γ g` agree on the open unit disc exactly when `f` and `g`
do. -/
theorem eqOn_schurUnstep_iff {γ : ℂ} (hγ : ‖γ‖ < 1) {f g : ℂ → ℂ}
    (hf : MapsTo f (ball 0 1) (closedBall 0 1)) (hf₀ : ContinuousAt f 0)
    (hg : MapsTo g (ball 0 1) (closedBall 0 1)) (hg₀ : ContinuousAt g 0) :
    EqOn (schurUnstep γ f) (schurUnstep γ g) (ball 0 1) ↔ EqOn f g (ball 0 1) := by
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ by rw [schurUnstep_apply, schurUnstep_apply, h hz]⟩
  -- The Schur step recovers `f` and `g`.
  rw [← eqOn_schurStep_schurUnstep hγ hf hf₀ hz, ← eqOn_schurStep_schurUnstep hγ hg hg₀ hz]
  exact eqOn_schurStep_of_eqOn (ball_mem_nhds 0 one_pos) h hz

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
