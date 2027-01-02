/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Analysis.ODE.Complex.LinearEquation
public import TauCeti.Analysis.SpecialFunctions.Heun.Basic
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.ODE.Complex.Continuation
import TauCeti.Analysis.ODE.Complex.Wronskian

/-!
# Heun's equation as an analytic linear equation

On an open set `U` that avoids the singular points `0`, `1` and `a`, Heun's equation is a monic
second-order linear equation with holomorphic coefficients, so the general theory of such
equations applies to it. Two consequences are recorded in terms of
`TauCeti.IsHeunSolutionOn`: solutions extend across discs that avoid the singular points, and two
solutions on a connected open set whose Wronskian vanishes at one point are proportional.

## Main definitions

* `TauCeti.heunLinearEquation`: Heun's equation on `U` as a `TauCeti.LinearEquation` of order `2`.

## Main results

* `TauCeti.extend_heunLinearEquation_coeff_zero`, `TauCeti.extend_heunLinearEquation_coeff_one`:
  its coefficients; `TauCeti.heunLinearEquation_restrict`: its restriction to a smaller set.
* `TauCeti.isSolution_heunLinearEquation_iff`: its solutions are those of `IsHeunSolutionOn`.
* `TauCeti.IsHeunSolutionOn.exists_isHeunSolutionOn_of_isSimplyConnected`: continuation on a
  simply connected open set of ordinary points.
* `TauCeti.IsHeunSolutionOn.exists_isHeunSolutionOn_ball`: extension of a solution to a disc of
  ordinary points.
* `TauCeti.IsHeunSolutionOn.exists_eq_const_mul_of_wronskian_eq_zero`: proportional solutions.

## References

* *NIST Digital Library of Mathematical Functions*, 31.2.1.
-/

public section

noncomputable section

open Metric Set TopologicalSpace
open scoped Topology

namespace TauCeti

variable {a q α β γ δ : ℂ} {U : Opens ℂ} {w w₁ w₂ : ℂ → ℂ}

/-- Heun's equation `w'' + (γ/z + δ/(z - 1) + ε/(z - a)) w' + (αβz - q)/(z(z - 1)(z - a)) w = 0`
(DLMF 31.2.1) on an open set `U` that avoids `0`, `1` and `a`, as a linear equation of order `2`
with holomorphic coefficients. -/
def heunLinearEquation (a q α β γ δ : ℂ) (U : Opens ℂ) (hU : (U : Set ℂ) ⊆ {0, 1, a}ᶜ) :
    LinearEquation U 2 where
  order_pos := two_pos
  coeff := ![HolomorphicFunctions.of U (fun z ↦ (α * β * z - q) / (z * (z - 1) * (z - a))) (by
      refine .div (by fun_prop) (by fun_prop) fun z hz ↦ ?_
      have := hU hz
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at this
      simp [sub_eq_zero, this]),
    HolomorphicFunctions.of U (fun z ↦ γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) (by
      have h (z : ℂ) (hz : z ∈ (U : Set ℂ)) : z ≠ 0 ∧ z - 1 ≠ 0 ∧ z - a ≠ 0 := by
        have := hU hz
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at this
        simp [sub_eq_zero, this]
      exact ((DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz ↦ (h z hz).1).add
        (.div (by fun_prop) (by fun_prop) fun z hz ↦ (h z hz).2.1)).add
          (.div (by fun_prop) (by fun_prop) fun z hz ↦ (h z hz).2.2))]

/-- Evaluation of the bundled zeroth-order coefficient at a point of `U`. -/
@[simp]
theorem heunLinearEquation_coeff_zero_apply {hU : (U : Set ℂ) ⊆ {0, 1, a}ᶜ} (z : U) :
    ((heunLinearEquation a q α β γ δ U hU).coeff 0).val z =
      (α * β * z - q) / (z * ((z : ℂ) - 1) * ((z : ℂ) - a)) := by
  simp [heunLinearEquation]

/-- Evaluation of the bundled first-order coefficient at a point of `U`. -/
@[simp]
theorem heunLinearEquation_coeff_one_apply {hU : (U : Set ℂ) ⊆ {0, 1, a}ᶜ} (z : U) :
    ((heunLinearEquation a q α β γ δ U hU).coeff 1).val z =
      γ / z + δ / ((z : ℂ) - 1) + heunEps α β γ δ / ((z : ℂ) - a) := by
  simp [heunLinearEquation]

/-- The zeroth-order coefficient of `TauCeti.heunLinearEquation` on its domain. -/
@[simp]
theorem extend_heunLinearEquation_coeff_zero {hU : (U : Set ℂ) ⊆ {0, 1, a}ᶜ} {z : ℂ} (hz : z ∈ U) :
    HolomorphicFunctions.extend ((heunLinearEquation a q α β γ δ U hU).coeff 0) z =
      (α * β * z - q) / (z * (z - 1) * (z - a)) := by
  simp [heunLinearEquation, HolomorphicFunctions.extend_of _ hz]

/-- The first-order coefficient of `TauCeti.heunLinearEquation` on its domain. -/
@[simp]
theorem extend_heunLinearEquation_coeff_one {hU : (U : Set ℂ) ⊆ {0, 1, a}ᶜ} {z : ℂ} (hz : z ∈ U) :
    HolomorphicFunctions.extend ((heunLinearEquation a q α β γ δ U hU).coeff 1) z =
      γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a) := by
  simp [heunLinearEquation, HolomorphicFunctions.extend_of _ hz]

/-- The solutions of `TauCeti.heunLinearEquation` are the solutions of Heun's equation on `U`. -/
theorem isSolution_heunLinearEquation_iff {hU : (U : Set ℂ) ⊆ {0, 1, a}ᶜ} :
    (heunLinearEquation a q α β γ δ U hU).IsSolution w ↔ IsHeunSolutionOn a q α β γ δ w U := by
  rw [LinearEquation.isSolution_iff_deriv_deriv, isHeunSolutionOn_iff,
    ← Complex.analyticOnNhd_iff_differentiableOn U.isOpen]
  refine and_congr_right fun _ ↦ forall₂_congr fun z hz ↦ ?_
  rw [extend_heunLinearEquation_coeff_zero hz, extend_heunLinearEquation_coeff_one hz]

/-- Restricting `TauCeti.heunLinearEquation` to a smaller open set gives Heun's equation there. -/
@[simp]
theorem heunLinearEquation_restrict {V : Opens ℂ} (h : V ≤ U) {hU : (U : Set ℂ) ⊆ {0, 1, a}ᶜ} :
    (heunLinearEquation a q α β γ δ U hU).restrict h =
      heunLinearEquation a q α β γ δ V ((SetLike.coe_subset_coe.2 h).trans hU) := by
  ext j z
  fin_cases j <;> simp [heunLinearEquation]

/-- A solution on an open set `V` extends to a simply connected open set `B` of ordinary points
provided the overlap is preconnected. -/
theorem IsHeunSolutionOn.exists_isHeunSolutionOn_of_isSimplyConnected {V B : Set ℂ}
    (hw : IsHeunSolutionOn a q α β γ δ w V) (hV : IsOpen V) (ho : IsOpen B)
    (hs : IsSimplyConnected B) (hB : B ⊆ {0, 1, a}ᶜ) (hc : IsPreconnected (V ∩ B)) :
    ∃ g : ℂ → ℂ, IsHeunSolutionOn a q α β γ δ g B ∧ EqOn g w (V ∩ B) := by
  rcases (V ∩ B).eq_empty_or_nonempty with hne | ⟨p, hpV, hpB⟩
  · exact ⟨0, isHeunSolutionOn_iff.2 ⟨differentiableOn_const 0, fun z _ ↦ by simp⟩, by simp [hne]⟩
  let B' : Opens ℂ := ⟨B, ho⟩
  let V' : Opens ℂ := ⟨V ∩ B, hV.inter ho⟩
  have hV'B : V' ≤ B' := fun _ h ↦ h.2
  have hsol : (heunLinearEquation a q α β γ δ V' (inter_subset_right.trans hB)).IsSolution w :=
    isSolution_heunLinearEquation_iff.2 (hw.mono inter_subset_left)
  have hnear : (heunLinearEquation a q α β γ δ B' hB).IsSolutionNear p w := by
    rw [← LinearEquation.isSolutionNear_restrict_iff hV'B ⟨hpV, hpB⟩, heunLinearEquation_restrict]
    exact hsol.isSolutionNear ⟨hpV, hpB⟩
  obtain ⟨g, hg, hgw⟩ := hnear.exists_isSolution hs
  exact ⟨g, isSolution_heunLinearEquation_iff.1 hg,
    (hg.analyticOnNhd.mono inter_subset_right).eqOn_of_preconnected_of_eventuallyEq
      hsol.analyticOnNhd hc ⟨hpV, hpB⟩ hgw⟩

/-- **Extension to a disc of ordinary points.** Let `B` be a disc without `0`, `1` and `a`. A
solution of Heun's equation on an open set `V` whose intersection with `B` is connected agrees on
`V ∩ B` with a solution on `B`. -/
theorem IsHeunSolutionOn.exists_isHeunSolutionOn_ball {V : Set ℂ} {ζ : ℂ} {r : ℝ}
    (hw : IsHeunSolutionOn a q α β γ δ w V) (hV : IsOpen V) (hB : ball ζ r ⊆ {0, 1, a}ᶜ)
    (hc : IsPreconnected (V ∩ ball ζ r)) :
    ∃ g : ℂ → ℂ, IsHeunSolutionOn a q α β γ δ g (ball ζ r) ∧ EqOn g w (V ∩ ball ζ r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr]
    exact ⟨0, isHeunSolutionOn_iff.2 ⟨differentiableOn_const 0, by simp⟩, by simp⟩
  exact hw.exists_isHeunSolutionOn_of_isSimplyConnected hV isOpen_ball
    ((convex_ball ζ r).isSimplyConnected ⟨ζ, mem_ball_self hr⟩) hB hc

/-- **Proportional solutions.** If the Wronskian of two solutions of Heun's equation on a connected
open set without `0`, `1` and `a` vanishes at one point, and `w₂` is not identically zero there,
then `w₁` is a constant multiple of `w₂`. -/
theorem IsHeunSolutionOn.exists_eq_const_mul_of_wronskian_eq_zero {V : Set ℂ} (hV : IsOpen V)
    (hVc : IsPreconnected V) (hVs : V ⊆ {0, 1, a}ᶜ) (hw₁ : IsHeunSolutionOn a q α β γ δ w₁ V)
    (hw₂ : IsHeunSolutionOn a q α β γ δ w₂ V) {z₀ : ℂ} (hz₀ : z₀ ∈ V)
    (hW : w₁ z₀ * deriv w₂ z₀ - deriv w₁ z₀ * w₂ z₀ = 0) (hne : ∃ x ∈ V, w₂ x ≠ 0) :
    ∃ c : ℂ, ∀ x ∈ V, w₁ x = c * w₂ x :=
  LinearEquation.IsSolution.exists_eq_const_mul_of_wronskian_eq_zero
    (E := heunLinearEquation a q α β γ δ ⟨V, hV⟩ hVs) hVc
    (isSolution_heunLinearEquation_iff.2 hw₁) (isSolution_heunLinearEquation_iff.2 hw₂) hz₀ hW hne

end TauCeti
