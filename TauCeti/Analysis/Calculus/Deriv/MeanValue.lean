/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Mean value results for functions of one real variable

## Monotonicity from a pointwise nonnegative derivative

Mathlib's `monotoneOn_of_hasDerivWithinAt_nonneg` asks for continuity on a convex set `D ⊆ ℝ` and
for derivatives within `interior D` at each interior point
(`HasDerivWithinAt f (f' x) (interior D) x`). When the function has a derivative (`HasDerivAt`)
at every point of `D`, both hypotheses follow, and `TauCeti.monotoneOn_of_hasDerivAt_nonneg`
packages this common special case; as in Mathlib, the derivative need only be nonnegative on
`interior D`.

## The mean value theorem for second differences

If `f` is continuous on `[x - h, x + h]` and twice differentiable on `(x - h, x + h)`, then the
symmetric second difference is `f (x + h) + f (x - h) - 2 f x = h² f''(ξ)` for some
`ξ ∈ (x - h, x + h)` (`TauCeti.exists_hasDerivAt_add_sub_two_mul_eq`). The proof applies
Mathlib's `exists_hasDerivAt_eq_slope` twice: to `y ↦ f (y + h) - f y` on `[x - h, x]`, and then
to `f'` on `[η, η + h]`.
-/

public section

open Set

namespace TauCeti

/-- A function with a derivative at every point of a convex set `D ⊆ ℝ`, nonnegative on the
interior of `D`, is monotone on `D`. -/
theorem monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ interior D, 0 ≤ f' x) :
    MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt) hf'

/-- **Mean value theorem for second differences.** If `f` is continuous on `[x - h, x + h]`, with
derivative `f'` on `(x - h, x + h)` which itself has derivative `f''` there, then
`f (x + h) + f (x - h) - 2 f x = h ^ 2 f'' ξ` for some `ξ ∈ (x - h, x + h)`. -/
theorem exists_hasDerivAt_add_sub_two_mul_eq {f f' f'' : ℝ → ℝ} {x h : ℝ} (hh : 0 < h)
    (hfc : ContinuousOn f (Icc (x - h) (x + h)))
    (hf : ∀ y ∈ Ioo (x - h) (x + h), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Ioo (x - h) (x + h), HasDerivAt f' (f'' y) y) :
    ∃ ξ ∈ Ioo (x - h) (x + h), f (x + h) + f (x - h) - 2 * f x = h ^ 2 * f'' ξ := by
  -- First mean value theorem: for `y ↦ f (y + h) - f y` on `[x - h, x]`.
  obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope (fun y => f (y + h) - f y)
    (fun y => f' (y + h) - f' y) (by linarith : x - h < x)
    ((hfc.comp (continuousOn_id.add continuousOn_const) fun y hy =>
        show y + h ∈ _ from ⟨by linarith [hy.1], by linarith [hy.2]⟩).sub
      (hfc.mono (Icc_subset_Icc le_rfl (by linarith))))
    (fun y hy => ((hf (y + h) ⟨by linarith [hy.1], by linarith [hy.2]⟩).comp_add_const y h).sub
      (hf y ⟨hy.1, by linarith [hy.2]⟩))
  -- Second mean value theorem: for `f'` on `[η, η + h]`.
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f' f'' (by linarith : η < η + h)
    (fun y hy => (hf' y ⟨by linarith [hy.1, hη.1], by linarith [hy.2, hη.2]⟩).continuousAt
      |>.continuousWithinAt)
    (fun y hy => hf' y ⟨by linarith [hy.1, hη.1], by linarith [hy.2, hη.2]⟩)
  refine ⟨ξ, ⟨by linarith [hη.1, hξ.1], by linarith [hη.2, hξ.2]⟩, ?_⟩
  rw [sub_add_cancel, sub_sub_cancel] at hηeq
  rw [add_sub_cancel_left] at hξeq
  rw [hξeq, hηeq]
  field_simp
  ring

end TauCeti
