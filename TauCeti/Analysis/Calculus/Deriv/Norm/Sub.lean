/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# One-sided derivatives of the distance to a base point

If a curve `f : ℝ → E` in a normed space has derivative `f'` at `a`, then the distance
`t ↦ ‖f t - f a‖` from the base point `f a` is not differentiable at `a` in general (it behaves like
`‖f'‖ |t - a|`), but it has one-sided derivatives there: `‖f'‖` from the right and `-‖f'‖` from
the left. Each one-sided statement needs only the derivative of `f` from the same side.

## Main statements

* `HasDerivWithinAt.hasDerivWithinAt_norm_sub_Ici`: if `f` has right derivative `f'` at `a`, the
  right derivative of `t ↦ ‖f t - f a‖` at `a` is `‖f'‖`.
* `HasDerivWithinAt.hasDerivWithinAt_norm_sub_Iic`: if `f` has left derivative `f'` at `a`, the
  left derivative of `t ↦ ‖f t - f a‖` at `a` is `-‖f'‖`.
-/

public section

open Set

namespace HasDerivWithinAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {f' : E} {a : ℝ}

/-- If `f` has right derivative `f'` at `a`, the distance `‖f t - f a‖` from the base point has
right derivative `‖f'‖` at `a`. -/
theorem hasDerivWithinAt_norm_sub_Ici (hf : HasDerivWithinAt f f' (Ici a) a) :
    HasDerivWithinAt (fun t => ‖f t - f a‖) ‖f'‖ (Ici a) a := by
  have h := (hasDerivWithinAt_iff_tendsto_slope.1 (hf.sub_const (f a))).norm
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hts : 0 < t - a := sub_pos.2 (lt_of_le_of_ne ht.1 (Ne.symm ht.2))
  simp only [slope_def_module, sub_self, norm_zero, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hts, smul_eq_mul]

/-- If `f` has left derivative `f'` at `a`, the distance `‖f t - f a‖` from the base point has
left derivative `-‖f'‖` at `a`. -/
theorem hasDerivWithinAt_norm_sub_Iic (hf : HasDerivWithinAt f f' (Iic a) a) :
    HasDerivWithinAt (fun t => ‖f t - f a‖) (-‖f'‖) (Iic a) a := by
  have hg : HasDerivWithinAt (fun t => f (-t)) (-f') (Ici (-a)) (-a) := by
    have h := (show HasDerivWithinAt f f' (Iic a) (-(-a)) by rwa [neg_neg]).scomp (-a)
      (hasDerivWithinAt_neg (-a) (Ici (-a))) fun t (ht : -a ≤ t) => neg_le_of_neg_le ht
    rwa [neg_one_smul] at h
  have h := hg.hasDerivWithinAt_norm_sub_Ici.scomp a (hasDerivAt_neg a).hasDerivWithinAt
    (fun t (ht : t ∈ Iic a) => neg_le_neg ht)
  simpa [Function.comp_def] using h

end HasDerivWithinAt
