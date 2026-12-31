/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.EValue.Class
public import TauCeti.Statistics.EValue.Utility.Log
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Mul
import TauCeti.Analysis.Convex.ENNReal
import TauCeti.Data.EReal.Inv

/-!
# Checks of the utilities of an e-value

* The power utility `x ↦ -x⁻¹` is a utility. It is `-∞` at `0` and `0` at `∞`, and its derivative is
  `x⁻²`, which is `∞` at `0`.
* The constant function `0` is a utility, with derivative `0`. So the derivative of a utility need
  not be strictly antitone.
* The function `x ↦ min x 1` is nondecreasing, continuous and concave, but it is not a utility,
  since it is not differentiable at `1`.
* The bounded logarithm at `N = 1` takes the value `-log 2` at `1`, where the logarithm is `0`: it
  is not the minimum of `log x` and `log N`.
* The tangent inequality fails for the logarithm at `y = 0` and `x > 0`, where its right side is
  `-∞ + ∞ = -∞`. The example is `x = 1`.
* Utilities are concave with weights in `ℝ≥0∞`, which are the weights used for the convexity of a
  class of e-variables. The functions of a class whose utility at a point is at least `u` form a
  convex set.
-/

public section

open Set
open scoped ENNReal Topology

namespace TauCeti.Examples.EVarUtility

open TauCeti.EVarUtility

/-! ### The power utility of exponent `-1` -/

/-- The power utility `x ↦ -x⁻¹`. -/
noncomputable def negInv : EVarUtility :=
  ofConcaveOn (fun x ↦ -((x⁻¹ : ℝ≥0∞) : EReal)) (fun x ↦ -x⁻¹)
    (continuous_neg.comp (continuous_coe_ennreal_ereal.comp continuous_inv))
    (fun x hx ↦ by rw [EReal.coe_ennreal_inv_ofReal hx, EReal.coe_neg])
    (fun x (hx : 0 < x) y _ hxy ↦ neg_le_neg (by gcongr))
    (neg_convexOn_iff.1 (by simpa [Pi.neg_def] using convexOn_zpow (𝕜 := ℝ) (-1)))
    fun x hx ↦ (hasDerivAt_inv (ne_of_gt hx)).differentiableAt.neg.differentiableWithinAt

/-- The values of `negInv`. -/
theorem negInv_apply (x : ℝ≥0∞) : negInv x = -((x⁻¹ : ℝ≥0∞) : EReal) :=
  ofConcaveOn_apply ..

example : negInv 0 = ⊥ := by simp [negInv_apply]

example : negInv ∞ = 0 := by simp [negInv_apply]

/-- The derivative of `x ↦ -x⁻¹` is `x⁻²`. -/
theorem deriv_negInv (x : ℝ≥0∞) : negInv.deriv x = ((x⁻¹ ^ 2 : ℝ≥0∞) : EReal) := by
  refine congrFun (negInv.deriv_eq_of_hasDerivAt (g := fun x ↦ -x⁻¹) (g' := fun x ↦ x⁻¹ ^ 2)
    (continuous_coe_ennreal_ereal.comp ((ENNReal.continuous_pow 2).comp continuous_inv))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) fun x hx ↦ ?_) x
  · rw [negInv_apply, EReal.coe_ennreal_inv_ofReal hx, EReal.coe_neg]
  · simpa using (hasDerivAt_inv hx.ne').fun_neg
  · simp only [Function.comp_apply]
    rw [EReal.coe_ennreal_pow, EReal.coe_ennreal_inv_ofReal hx, EReal.coe_pow]

example : negInv.deriv 0 = ⊤ := by simp [deriv_negInv]

/-! ### The zero utility -/

/-- The constant function `0`, as a utility. -/
noncomputable def zero : EVarUtility :=
  ofConcaveOn (fun _ ↦ 0) (fun _ ↦ 0) continuous_const (fun _ _ ↦ EReal.coe_zero.symm)
    monotoneOn_const (concaveOn_const 0 (convex_Ioi 0)) (differentiableOn_const 0)

/-- The values of `zero`. -/
theorem zero_apply (x : ℝ≥0∞) : zero x = 0 := ofConcaveOn_apply ..

/-- The derivative of the constant function `0` is `0`. -/
theorem deriv_zero (x : ℝ≥0∞) : zero.deriv x = 0 :=
  congrFun (zero.deriv_eq_of_hasDerivAt (g := fun _ ↦ 0) (g' := fun _ ↦ 0) (d := fun _ ↦ 0)
    continuous_const (by simp [zero_apply]) (fun x _ ↦ hasDerivAt_const x 0) (by simp)) x

/-! ### A function which is not a utility -/

/-- The function `x ↦ min x 1` is not a utility. -/
theorem not_exists_forall_eq_min : ¬ ∃ U : EVarUtility, ∀ x, U x = ((min x 1 : ℝ≥0∞) : EReal) := by
  rintro ⟨U, hU⟩
  have hreal {x : ℝ} (hx : 0 < x) : U.real x = min x 1 := by
    rw [real_def, hU, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min, EReal.toReal_coe_ennreal,
      ENNReal.toReal_ofReal (by positivity)]
  -- Near `0`, the absolute value is an affine function of the real function of `U` at `t + 1`.
  have habs : (fun t : ℝ ↦ |t|) =ᶠ[𝓝 0] fun t ↦ t + 2 - 2 * U.real (t + 1) := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t (ht : -1 < t)
    rw [hreal (by linarith)]
    rcases le_total t 0 with h | h
    · rw [abs_of_nonpos h, min_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg h, min_eq_right (by linarith)]
      ring
  have hd : DifferentiableAt ℝ (fun t ↦ U.real (t + 1)) 0 :=
    differentiableAt_comp_add_const.2 (by simpa using U.differentiableAt_real one_pos)
  exact not_differentiableAt_abs_zero <|
    ((differentiableAt_id.add_const 2).sub (hd.const_mul 2)).congr_of_eventuallyEq habs

/-! ### The bounded logarithm and the tangent inequality at `0` -/

example : boundedLog 1 one_pos 1 = ((-Real.log 2 : ℝ) : EReal) := by
  rw [← ENNReal.ofReal_one, boundedLog_ofReal one_pos one_pos, ← Real.log_inv]
  norm_num

example : ¬ log 1 ≤ log 0 + log.deriv 0 * (((1 : ℝ≥0∞) : EReal) - (0 : ℝ≥0∞)) := by
  simp

/-! ### Concavity with weights in `ℝ≥0∞` -/

example (U : EVarUtility) : ConcaveOn ℝ≥0∞ univ U := ENNReal.concaveOn_iff.2 U.concaveOn

example {𝓧 : Type*} [MeasurableSpace 𝓧] {𝓔 : Set (𝓧 → ℝ≥0∞)} (h𝓔 : IsEVarClass 𝓔)
    (U : EVarUtility) (ω : 𝓧) (u : EReal) : Convex ℝ≥0∞ {X ∈ 𝓔 | u ≤ U (X ω)} := by
  refine ENNReal.convex_iff.2 (ConcaveOn.convex_ge ⟨ENNReal.convex_iff.1 h𝓔.convex, ?_⟩ u)
  exact fun X _ Y _ a b ha hb hab ↦ U.concaveOn.2 (mem_univ _) (mem_univ _) ha hb hab

end TauCeti.Examples.EVarUtility
