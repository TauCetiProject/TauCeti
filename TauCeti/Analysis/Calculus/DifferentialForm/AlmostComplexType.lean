/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
import TauCeti.Analysis.Normed.Module.Alternating.Curry
import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.AlmostComplexType

/-!
# Type preservation for the Poincaré homotopy operator

Let `E` be a real normed space equipped with a continuous real-linear endomorphism `J` satisfying
`J² = -1`, and let `F` be a complex normed space. The Poincaré homotopy operator contracts with
`x - x₀` and integrates along the segment `[x₀, x]`.

Since interval integration preserves the `(p,q)` type of alternating forms
(`TauCeti.isOfType_intervalIntegral`), and inserting any vector into a form of pure type `(n+1,0)`
or `(0,n+1)` lowers its pure degree by one, the Poincaré homotopy operator preserves pure types:
if `ω` has type `(n+1,0)` (respectively `(0,n+1)`) along the segment `[x₀, x]`, then
`poincareHomotopy x₀ ω x` has type `(n,0)` (respectively `(0,n)`).

## Main declarations

* `TauCeti.isOfType_intervalIntegral`: interval integration preserves `(p,q)` type.
* `TauCeti.isOfType_poincareHomotopy_zero_right`: `poincareHomotopy` sends `(n+1,0)`-forms to
  `(n,0)`-forms.
* `TauCeti.isOfType_poincareHomotopy_zero_left`: `poincareHomotopy` sends `(0,n+1)`-forms to
  `(0,n)`-forms.
-/

public section

noncomputable section

open AffineMap MeasureTheory Set
open scoped Interval

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Interval integration preserves the `(p,q)` type of a family of alternating forms for a fixed
continuous linear endomorphism `J`. -/
theorem isOfType_intervalIntegral {J : E →L[ℝ] E} {p q n : ℕ} {a b : ℝ}
    {g : ℝ → E [⋀^Fin n]→L[ℝ] F} (hg : ∀ t ∈ [[a, b]], (g t).IsOfType J p q) :
    (∫ t in a..b, g t).IsOfType J p q := by
  have hpq : p + q = n := (hg a left_mem_uIcc).add_eq
  by_cases hG : CompleteSpace (E [⋀^Fin n]→L[ℝ] F)
  swap
  · simp [intervalIntegral, integral_of_not_completeSpace hG, hpq]
  by_cases hint : IntervalIntegrable g volume a b
  swap
  · simp [intervalIntegral.integral_undef hint, hpq]
  have := hG
  let T := (ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM F
    (ContinuousLinearMap.id ℝ E) (ι := Fin n)).flip J
  have hT (φ : E [⋀^Fin n]→L[ℝ] F) : T φ = J.alternatingDerivation φ := by
    simp only [T, ContinuousLinearMap.flip_apply,
      ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM_apply,
      ← ContinuousLinearMap.alternatingDerivation_eq_fderivCompContinuousLinearMap]
  refine ContinuousAlternatingMap.isOfType_iff.2 ⟨hpq, ?_⟩
  rw [← hT, ← T.intervalIntegral_comp_comm hint, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [hT, (hg t ht).alternatingDerivation_eq]

/-- For `J² = -1`, the Poincaré homotopy operator sends forms of pure type `(n+1,0)` along
`[x₀, x]` to forms of pure type `(n,0)` at `x`. -/
theorem isOfType_poincareHomotopy_zero_right {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v)
    {n : ℕ} (x₀ : E) {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F} {x : E}
    (hω : ∀ y ∈ segment ℝ x₀ x, (ω y).IsOfType J (n + 1) 0) :
    (poincareHomotopy x₀ ω x).IsOfType J n 0 := by
  rw [poincareHomotopy_apply]
  refine isOfType_intervalIntegral fun t ht ↦ ?_
  have hcur := (hω _ (lineMap_mem_segment ℝ x₀ x
    (by rwa [uIcc_of_le zero_le_one] at ht))).curryLeftTopological_zero_right hJ (x - x₀)
  rw [← ContinuousAlternatingMap.curryLeft_eq_curryLeftTopological] at hcur
  simpa only [← Complex.coe_smul] using hcur.smul ((t ^ n : ℝ) : ℂ)

/-- For `J² = -1`, the Poincaré homotopy operator sends forms of pure type `(0,n+1)` along
`[x₀, x]` to forms of pure type `(0,n)` at `x`. -/
theorem isOfType_poincareHomotopy_zero_left {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v)
    {n : ℕ} (x₀ : E) {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F} {x : E}
    (hω : ∀ y ∈ segment ℝ x₀ x, (ω y).IsOfType J 0 (n + 1)) :
    (poincareHomotopy x₀ ω x).IsOfType J 0 n := by
  rw [poincareHomotopy_apply]
  refine isOfType_intervalIntegral fun t ht ↦ ?_
  have hcur := (hω _ (lineMap_mem_segment ℝ x₀ x
    (by rwa [uIcc_of_le zero_le_one] at ht))).curryLeftTopological_zero_left hJ (x - x₀)
  rw [← ContinuousAlternatingMap.curryLeft_eq_curryLeftTopological] at hcur
  simpa only [← Complex.coe_smul] using hcur.smul ((t ^ n : ℝ) : ℂ)

end TauCeti
