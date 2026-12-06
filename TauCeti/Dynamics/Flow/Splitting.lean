/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.OfLipschitz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Splitting methods for the flow of a sum of Lipschitz vector fields

For two globally Lipschitz vector fields `f₁`, `f₂` on a Banach space, with flows `φ^{[1]}` and
`φ^{[2]}` (`TauCeti.flowOfLipschitz`), the flow of `f₁ + f₂` is approximated by composing the two
flows. The Lie–Trotter splitting `φ^{[2]}_t ∘ φ^{[1]}_t` has local error `O(t²)`, and the Strang
splitting `φ^{[1]}_{t/2} ∘ φ^{[2]}_t ∘ φ^{[1]}_{t/2}` is symmetric: its step of length `-t`
undoes its step of length `t`.

The local error of Lie–Trotter needs no smoothness: both sides are `y + t (f₁ + f₂) y + O(t²)`,
by the first-order expansion `TauCeti.flowOfLipschitz_sub_sub_smul_isBigO` of each flow, and the
error made by evaluating `φ^{[2]}_t - id` at `φ^{[1]}_t y` instead of at `y` is
`(exp (K₂ |t|) - 1) ‖φ^{[1]}_t y - y‖ = O(t²)`, by
`TauCeti.lipschitzWith_flowOfLipschitz_sub_id`.

## Main declarations

* `TauCeti.strangStep`: the Strang splitting step `φ^{[1]}_{t/2} ∘ φ^{[2]}_t ∘ φ^{[1]}_{t/2}`.
* `TauCeti.strangStep_neg_strangStep`: the Strang splitting is symmetric.
* `TauCeti.lieTrotter_sub_flow_isBigO`: the Lie–Trotter splitting of globally Lipschitz fields
  has local error `O(t²)`.

## References

* E. Hairer, C. Lubich, G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer Series
  in Computational Mathematics 31, Springer, 2006, Section II.5, (5.2) and (5.3), p. 47.
-/

public section

open Asymptotics Filter Topology
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f₁ f₂ : E → E} {K₁ K₂ : ℝ≥0}

/-- The Strang splitting step `φ^{[1]}_{t/2} ∘ φ^{[2]}_t ∘ φ^{[1]}_{t/2}` for the flows of two
globally Lipschitz vector fields `f₁` and `f₂`, an approximation of the flow of `f₁ + f₂`. -/
noncomputable def strangStep (h₁ : LipschitzWith K₁ f₁) (h₂ : LipschitzWith K₂ f₂) (t : ℝ)
    (y : E) : E :=
  flowOfLipschitz f₁ h₁ (t / 2) (flowOfLipschitz f₂ h₂ t (flowOfLipschitz f₁ h₁ (t / 2) y))

/-- The defining composition of the Strang step. -/
theorem strangStep_def (h₁ : LipschitzWith K₁ f₁) (h₂ : LipschitzWith K₂ f₂) (t : ℝ) (y : E) :
    strangStep h₁ h₂ t y =
      flowOfLipschitz f₁ h₁ (t / 2) (flowOfLipschitz f₂ h₂ t (flowOfLipschitz f₁ h₁ (t / 2) y)) :=
  (rfl)

/-- The Strang step of length `0` is the identity. -/
@[simp]
theorem strangStep_zero (h₁ : LipschitzWith K₁ f₁) (h₂ : LipschitzWith K₂ f₂) (y : E) :
    strangStep h₁ h₂ 0 y = y := by
  simp [strangStep]

/-- **The Strang splitting is symmetric**: its step of length `-t` undoes its step of length
`t`. -/
theorem strangStep_neg_strangStep (h₁ : LipschitzWith K₁ f₁) (h₂ : LipschitzWith K₂ f₂)
    (t : ℝ) (y : E) : strangStep h₁ h₂ (-t) (strangStep h₁ h₂ t y) = y := by
  simp only [strangStep, neg_div, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]

/-- **The local error of the Lie–Trotter splitting.** For globally Lipschitz vector fields `f₁`
and `f₂`, the Lie–Trotter splitting `φ^{[2]}_t ∘ φ^{[1]}_t` differs from the flow of `f₁ + f₂`
by `O(t²)` as `t → 0`; no smoothness is needed. -/
theorem lieTrotter_sub_flow_isBigO (h₁ : LipschitzWith K₁ f₁) (h₂ : LipschitzWith K₂ f₂)
    (y : E) :
    (fun t ↦ flowOfLipschitz f₂ h₂ t (flowOfLipschitz f₁ h₁ t y) -
        flowOfLipschitz (fun x ↦ f₁ x + f₂ x) (h₁.add h₂) t y) =O[𝓝 0]
      fun t ↦ t ^ 2 := by
  set a := fun t ↦ flowOfLipschitz f₁ h₁ t y
  -- `exp (K₂ |t|) - 1 = O(t)` and `a t - y = O(t)`.
  have hexp : (fun t : ℝ ↦ Real.exp (K₂ * |t|) - 1) =O[𝓝 0] fun t ↦ t := by
    have hc : Tendsto (fun t : ℝ ↦ (K₂ : ℝ) * |t|) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun t : ℝ ↦ (K₂ : ℝ) * |t| := by fun_prop
      simpa using h.tendsto 0
    have h := ((Real.hasDerivAt_exp 0).isBigO_sub.comp_tendsto hc).trans
      (isBigO_of_le' (c := K₂) (g := fun t ↦ t) (𝓝 0) fun t ↦ by simp)
    exact h.congr_left fun t ↦ by simp
  have ha : (fun t ↦ a t - y) =O[𝓝 0] fun t ↦ t := by
    simpa [a] using (hasDerivAt_flowOfLipschitz h₁ y 0).isBigO_sub
  -- The error of evaluating `φ^{[2]}_t - id` at `a t` instead of `y`.
  have hmove : (fun t ↦ (flowOfLipschitz f₂ h₂ t (a t) - a t) -
      (flowOfLipschitz f₂ h₂ t y - y)) =O[𝓝 0] fun t ↦ t ^ 2 := by
    refine (isBigO_of_le' (c := 1) (𝓝 0) fun t ↦ ?_).trans
      ((hexp.mul ha.norm_left).congr_right fun t ↦ (sq t).symm)
    rw [one_mul, ← dist_eq_norm, norm_mul, Real.norm_of_nonneg
      (sub_nonneg.2 (Real.one_le_exp (by positivity))), norm_norm, ← dist_eq_norm]
    have h := (lipschitzWith_flowOfLipschitz_sub_id h₂ t).dist_le_mul (a t) y
    rwa [Real.coe_toNNReal _ (sub_nonneg.2 (Real.one_le_exp (by positivity)))] at h
  have h := ((hmove.add (flowOfLipschitz_sub_sub_smul_isBigO h₂ y)).add
    (flowOfLipschitz_sub_sub_smul_isBigO h₁ y)).sub
      (flowOfLipschitz_sub_sub_smul_isBigO (h₁.add h₂) y)
  refine h.congr_left fun t ↦ ?_
  simp only [a, smul_add]
  abel

end TauCeti
