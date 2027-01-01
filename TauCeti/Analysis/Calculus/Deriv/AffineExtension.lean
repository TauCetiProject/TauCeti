/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Affine extension of a function differentiable on a closed interval

Let `𝕜` be a linearly ordered normed field with closed order relation, such as `ℝ`. A function on
`𝕜` that has a derivative `f'` relative to `[a, b]` at every point of `[a, b]`, `a ≤ b`, is
continued to the left of `a` and to the right of `b` by its tangent lines at the endpoints. The
result is differentiable on `𝕜`, and its derivative is `f'` composed with the projection of `𝕜`
onto `[a, b]`. For `𝕜 = ℝ` this lets us apply results about derivatives on `ℝ`, such as Baire's
continuity theorem, to derivatives relative to a compact interval.

## Main results

* `TauCeti.hasDerivAt_comp_projIcc_add_sub_smul`: the derivative of the extension.
-/

public section

namespace TauCeti

open Set

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [LinearOrder 𝕜] [OrderClosedTopology 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f f' : 𝕜 → E} {a b : 𝕜}

/-- Let `p` project `𝕜` onto `[a, b]`. The extension `y ↦ f (p y) + (y - p y) • f' (p y)`
agrees with `f` on the interval and is affine on each side. Its derivative at `x` is `f' (p x)`,
provided that if `x ∈ [a, b]`, then `f` has derivative `f' x` there relative to `[a, b]`. -/
theorem hasDerivAt_comp_projIcc_add_sub_smul (hab : a ≤ b) {x : 𝕜}
    (hf : x ∈ Icc a b → HasDerivWithinAt f (f' x) (Icc a b) x) :
    HasDerivAt
      (fun y ↦ f (projIcc a b hab y) + (y - projIcc a b hab y) • f' (projIcc a b hab y))
      (f' (projIcc a b hab x)) x := by
  -- the tangent line at `c` has derivative `f' c`
  have hline (c : 𝕜) (s : Set 𝕜) :
      HasDerivWithinAt (fun y ↦ f c + (y - c) • f' c) (f' c) s x := by
    simpa only [one_smul] using
      ((((hasDerivAt_id' x).sub_const c).smul_const (f' c)).const_add (f c)).hasDerivWithinAt
  have hleft : HasDerivWithinAt
      (fun y ↦ f (projIcc a b hab y) + (y - projIcc a b hab y) • f' (projIcc a b hab y))
      (f' (projIcc a b hab x)) (Iic a) x := by
    by_cases hx : x ∈ Iic a
    · rw [projIcc_of_le_left hab hx]
      exact (hline a _).congr_of_mem (fun y hy ↦ by rw [projIcc_of_le_left hab hy]) hx
    · exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 (.of_notMem_closure <| by rwa [closure_Iic])
  have hright : HasDerivWithinAt
      (fun y ↦ f (projIcc a b hab y) + (y - projIcc a b hab y) • f' (projIcc a b hab y))
      (f' (projIcc a b hab x)) (Ici b) x := by
    by_cases hx : x ∈ Ici b
    · rw [projIcc_of_right_le hab hx]
      exact (hline b _).congr_of_mem (fun y hy ↦ by rw [projIcc_of_right_le hab hy]) hx
    · exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 (.of_notMem_closure <| by rwa [closure_Ici])
  have hmid : HasDerivWithinAt
      (fun y ↦ f (projIcc a b hab y) + (y - projIcc a b hab y) • f' (projIcc a b hab y))
      (f' (projIcc a b hab x)) (Icc a b) x := by
    by_cases hx : x ∈ Icc a b
    · rw [projIcc_of_mem hab hx]
      refine (hf hx).congr_of_mem (fun y hy ↦ ?_) hx
      rw [projIcc_of_mem hab hy, sub_self, zero_smul, add_zero]
    · exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 (.of_notMem_closure <| by rwa [closure_Icc])
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := a), ← Icc_union_Ici_eq_Ici hab]
  exact hleft.union (hmid.union hright)

end TauCeti
