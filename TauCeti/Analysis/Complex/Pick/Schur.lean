/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Taylor.CauchyEstimate

/-!
# Schur functions on the unit disc

`IsSchurFunction` describes holomorphic functions from the open unit disc to the closed unit disc,
the basic objects of the Schur algorithm and Nevanlinna–Pick interpolation.
A Schur function with `‖f 0‖ = 1` is constant on the disc
(`IsSchurFunction.eqOn_const_of_norm_apply_zero_eq_one`), and the norm of its `n`-th derivative
at zero is at most `n.factorial` (`IsSchurFunction.norm_iteratedDeriv_zero_le_factorial`).
The Schur step `schurStep` is again a Schur function by `isSchurFunction_schurStep`,
using the Schwarz–Pick conjugate at zero and `IsSchurFunction.dslope_zero`, which combines the
holomorphic extension of a divided difference with Schwarz’s lemma.
-/

public section

open Metric Set

namespace TauCeti

/-- A complex function is a Schur function if it is holomorphic on `ball 0 1` and maps that disc
into `closedBall 0 1`; see Simon, *OPUC on one foot*, (2.5). -/
structure IsSchurFunction (f : ℂ → ℂ) : Prop where
  /-- A Schur function is holomorphic on the open unit disc. -/
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  /-- A Schur function maps the open unit disc into `closedBall 0 1`. -/
  mapsTo : MapsTo f (ball 0 1) (closedBall 0 1)

/-- A function that agrees with a Schur function on `ball 0 1` is also a Schur function. -/
theorem IsSchurFunction.congr {f g : ℂ → ℂ} (hf : IsSchurFunction f)
    (h : EqOn f g (ball 0 1)) : IsSchurFunction g :=
  ⟨hf.differentiableOn.congr h.symm, hf.mapsTo.congr h⟩

/-- A Schur function has norm at most one on the open unit disc. -/
theorem IsSchurFunction.norm_apply_le_one {f : ℂ → ℂ} (hf : IsSchurFunction f) {z : ℂ}
    (hz : z ∈ ball 0 1) : ‖f z‖ ≤ 1 := by
  exact mem_closedBall_zero_iff.mp (hf.mapsTo hz)

/-- A Schur function with `‖f 0‖ = 1` is constant on the open unit disc. -/
theorem IsSchurFunction.eqOn_const_of_norm_apply_zero_eq_one {f : ℂ → ℂ}
    (hf : IsSchurFunction f) (h₀ : ‖f 0‖ = 1) :
    EqOn f (Function.const ℂ (f 0)) (ball 0 1) := by
  have hmem : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hmax : IsMaxOn (norm ∘ f) (ball 0 1) 0 := by
    refine isMaxOn_iff.mpr fun z hz ↦ ?_
    simpa only [Function.comp_apply, h₀] using hf.norm_apply_le_one hz
  exact Complex.eq_const_of_exists_max hf.differentiableOn hmem hmax

/-- The norm of the `n`-th derivative of a Schur function at zero is at most `n.factorial`. -/
theorem IsSchurFunction.norm_iteratedDeriv_zero_le_factorial {f : ℂ → ℂ}
    (hf : IsSchurFunction f) (n : ℕ) :
    ‖iteratedDeriv n f 0‖ ≤ n.factorial := by
  simpa only [one_pow, div_one, mul_one] using
    hf.differentiableOn.norm_iteratedDeriv_le_of_forall_mem_ball_norm_le zero_lt_one
      (fun _ hz ↦ hf.norm_apply_le_one hz) n

/-- A Schur function whose value at zero is in the open unit disc maps the entire open
unit disc into itself, by the maximum-modulus principle. -/
theorem IsSchurFunction.mapsTo_ball_of_norm_apply_zero_lt_one {f : ℂ → ℂ}
    (hf : IsSchurFunction f) (h₀ : ‖f 0‖ < 1) :
    MapsTo f (ball 0 1) (ball 0 1) := by
  intro z hz
  refine mem_ball_zero_iff.mpr (lt_of_le_of_ne (hf.norm_apply_le_one hz) ?_)
  intro heq
  have hmax : IsMaxOn (norm ∘ f) (ball 0 1) z := by
    refine isMaxOn_iff.mpr fun w hw ↦ ?_
    simpa only [Function.comp_apply, heq] using hf.norm_apply_le_one hw
  have hconst := Complex.eq_const_of_exists_max hf.differentiableOn hz hmax
  have hzero : f 0 = f z := hconst (mem_ball_self zero_lt_one)
  exact h₀.ne (hzero ▸ heq)

/-- The divided difference at zero of a Schur function vanishing at zero is a Schur function. -/
theorem IsSchurFunction.dslope_zero {f : ℂ → ℂ} (hf : IsSchurFunction f) (h₀ : f 0 = 0) :
    IsSchurFunction (dslope f 0) := by
  have hmem : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hmaps : MapsTo f (ball 0 1) (closedBall (f 0) 1) := by
    rw [h₀]
    exact hf.mapsTo
  refine ⟨(Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hmem)).mpr hf.differentiableOn,
    fun z hz ↦ mem_closedBall_zero_iff.mpr ?_⟩
  simpa only [div_one] using Complex.norm_dslope_le_div_of_mapsTo_ball hf.differentiableOn hmaps hz

/-- The Schur step divides the Möbius normalization of `f` at `f 0` by the input `z`.
At zero the divided difference uses `deriv f 0` in place of `(f z - f 0) / z`. -/
noncomputable def schurStep (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  dslope f 0 z / (1 - (starRingEnd ℂ) (f 0) * f z)

/-- At zero the Schur step is the normalized derivative of `f`. -/
@[simp]
theorem schurStep_apply_zero (f : ℂ → ℂ) :
    schurStep f 0 = deriv f 0 / (1 - (starRingEnd ℂ) (f 0) * f 0) := by
  rw [schurStep, dslope_same]

/-- Away from zero the Schur step is the Möbius normalization divided by `z`. -/
@[simp]
theorem schurStep_apply_of_ne {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) :
    schurStep f z = ((f z - f 0) / (1 - (starRingEnd ℂ) (f 0) * f z)) / z := by
  rw [schurStep, dslope_of_ne _ hz, slope_def_field, sub_zero, div_right_comm]

/-- The Schur step preserves holomorphic maps from the open unit disc into the closed unit disc.
For `‖f 0‖ < 1` this is the Schur algorithm step of Simon, *OPUC on one foot*, (3.1);
for `‖f 0‖ = 1` the step is zero on the disc. -/
theorem isSchurFunction_schurStep {f : ℂ → ℂ} (hf : IsSchurFunction f) :
    IsSchurFunction (schurStep f) := by
  have hmem : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  rcases (hf.norm_apply_le_one hmem).lt_or_eq with h₀ | h₀
  · have hnorm : ‖(0 : ℂ)‖ < 1 := by rw [norm_zero]; exact zero_lt_one
    obtain ⟨hg, hmaps, hg₀⟩ :=
      differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate hf.differentiableOn
        (hf.mapsTo_ball_of_norm_apply_zero_lt_one h₀) hnorm
    have hs : IsSchurFunction (schwarzPickConjugate f 0) :=
      ⟨hg, hmaps.mono_right ball_subset_closedBall⟩
    refine (hs.dslope_zero hg₀).congr fun z hz ↦ ?_
    rcases eq_or_ne z 0 with rfl | hne
    · have hden := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one h₀.le h₀
      have hd : HasDerivAt f (deriv f 0) 0 :=
        (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hgd : HasDerivAt (schwarzPickConjugate f 0)
          (deriv f 0 / (1 - (starRingEnd ℂ) (f 0) * f 0)) 0 := by
        simpa only [mul_zero, sub_zero, mul_one] using hasDerivAt_schwarzPickConjugate_zero hden hd
      rw [dslope_same, hgd.deriv, schurStep_apply_zero]
    · have hval : schwarzPickConjugate f 0 z = (f z - f 0) / (1 - (starRingEnd ℂ) (f 0) * f z) := by
        simpa only [sub_zero, map_zero, zero_mul, div_one] using
          schwarzPickConjugate_apply_unitDiscMoebiusFormula hnorm (mem_ball_zero_iff.mp hz)
      have hdiv : dslope (schwarzPickConjugate f 0) 0 z = schwarzPickConjugate f 0 z / z := by
        simp only [dslope_of_ne _ hne, slope_def_field, hg₀, sub_zero]
      rw [hdiv, hval, schurStep_apply_of_ne hne]
  · have hc := hf.eqOn_const_of_norm_apply_zero_eq_one h₀
    have hzero : IsSchurFunction (Function.const ℂ (0 : ℂ)) :=
      ⟨differentiableOn_const 0, fun _ _ ↦ mem_closedBall_self zero_le_one⟩
    refine hzero.congr fun z hz ↦ ?_
    rcases eq_or_ne z 0 with rfl | hne
    · have hd : deriv f 0 = 0 := ((hc.deriv isOpen_ball) hmem).trans (deriv_const _ _)
      simp only [schurStep_apply_zero, hd, zero_div, Function.const_apply]
    · simp only [schurStep_apply_of_ne hne, hc hz, Function.const_apply, sub_self, zero_div]

end TauCeti
