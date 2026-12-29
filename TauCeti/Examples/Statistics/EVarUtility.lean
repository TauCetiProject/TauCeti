/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.EValue.Utility.Log
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Mul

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
* The tangent inequality fails for the logarithm at `0`, where its right side is `-∞ + ∞`.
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
    (fun x hx ↦ by
      rw [← ENNReal.ofReal_inv_of_pos hx, EReal.coe_ennreal_ofReal, max_eq_left (inv_pos.2 hx).le,
        EReal.coe_neg])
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
  · rw [negInv_apply, ← ENNReal.ofReal_inv_of_pos hx, EReal.coe_ennreal_ofReal,
      max_eq_left (inv_pos.2 hx).le, EReal.coe_neg]
  · simpa using (hasDerivAt_inv hx.ne').fun_neg
  · simp only [Function.comp_apply]
    rw [← ENNReal.ofReal_inv_of_pos hx, ← ENNReal.ofReal_pow (inv_pos.2 hx).le,
      EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]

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
  have hd := (U.differentiableAt_real one_pos).hasDerivAt
  have hright : HasDerivWithinAt U.real 0 (Ici 1) 1 :=
    (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr
      (fun x (hx : 1 ≤ x) ↦ by rw [hreal (one_pos.trans_le hx), min_eq_right hx])
      (by rw [hreal one_pos, min_self])
  have hleft : HasDerivWithinAt U.real 1 (Ioc 0 1) 1 :=
    (hasDerivWithinAt_id (1 : ℝ) (Ioc 0 1)).congr
      (fun x hx ↦ by rw [hreal hx.1, min_eq_left hx.2, id])
      (by rw [hreal one_pos, min_self, id])
  have h₀ := (uniqueDiffOn_Ici (1 : ℝ) 1 self_mem_Ici).eq_deriv _ hd.hasDerivWithinAt hright
  have h₁ := (uniqueDiffOn_Ioc (0 : ℝ) 1 1 ⟨one_pos, le_rfl⟩).eq_deriv _ hd.hasDerivWithinAt hleft
  exact zero_ne_one (h₀.symm.trans h₁)

/-! ### The bounded logarithm and the tangent inequality at `0` -/

example : boundedLog 1 one_pos 1 = ((-Real.log 2 : ℝ) : EReal) := by
  rw [← ENNReal.ofReal_one, boundedLog_ofReal one_pos one_pos, ← Real.log_inv]
  norm_num

example : ¬ log 1 ≤ log 0 + log.deriv 0 * (((1 : ℝ≥0∞) : EReal) - (0 : ℝ≥0∞)) := by
  simp

end TauCeti.Examples.EVarUtility
