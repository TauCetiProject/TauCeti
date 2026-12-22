/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# A positive definite second derivative makes the derivative strictly monotone

Let `η` be a real function on a real normed space `E` whose second derivative is positive definite
on a convex set `U`: `0 < D²η(u)(v, v)` for every `u ∈ U` and every `v ≠ 0`. Along the segment from
`b` to `a` in `U`, the slope `t ↦ Dη(b + t (a − b))(a − b)` has derivative
`D²η(a − b, a − b) > 0`, so it is strictly increasing on `[0, 1]`. Comparing its ends shows that
`Dη : E → StrongDual ℝ E` is strictly monotone on `U`, `(Dη(a) − Dη(b))(a − b) > 0` for `a ≠ b`;
in particular `Dη` is injective on `U`. No differentiability of `η` itself is assumed: the
positivity hypothesis already forces `Dη` to be differentiable on `U`.

## Main results

* `TauCeti.strictMonoOn_fderiv_add_smul_apply`: the slope along a segment is strictly increasing.
* `TauCeti.fderiv_sub_fderiv_apply_sub_pos`, `TauCeti.injOn_fderiv_of_fderiv_fderiv_pos`: the
  derivative is strictly monotone, hence injective, on `U`.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Theorem 4.5
  (second-order characterisation of convexity).
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {η : E → ℝ} {U : Set E}

/-- Along the segment from `b` to `a` in a convex set on which the second derivative of `η` is
positive definite, the slope `t ↦ Dη(b + t (a − b))(a − b)` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_fderiv_add_smul_apply (hUc : Convex ℝ U)
    (hpos : ∀ u ∈ U, ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ η) u v v) {a b : E} (ha : a ∈ U)
    (hb : b ∈ U) (hab : a ≠ b) :
    StrictMonoOn (fun t : ℝ ↦ fderiv ℝ η (b + t • (a - b)) (a - b)) (Icc 0 1) := by
  have hv : a - b ≠ 0 := sub_ne_zero.2 hab
  set v := a - b
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ fderiv ℝ η (b + t • v) v)
        (fderiv ℝ (fderiv ℝ η) (b + t • v) v v) t := by
    intro t ht
    have hmem : b + t • v ∈ U := hUc.add_smul_sub_mem hb ha ht
    -- `Dη` is differentiable along the segment: otherwise its derivative there would be `0`.
    have hdiff : DifferentiableAt ℝ (fderiv ℝ η) (b + t • v) := by
      by_contra h
      have h' := hpos _ hmem v hv
      rw [fderiv_zero_of_not_differentiableAt h] at h'
      simp at h'
    have hline : HasDerivAt (fun t : ℝ ↦ b + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add b
    have h := (hdiff.hasFDerivAt.comp_hasDerivAt t hline).clm_apply (hasDerivAt_const t v)
    simp only [Function.comp_apply, map_zero, add_zero] at h
    exact h
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
  exact hpos _ (hUc.add_smul_sub_mem hb ha (interior_subset ht)) _ hv

/-- **The derivative is strictly monotone** on a convex set on which the second derivative is
positive definite: `(Dη(a) − Dη(b))(a − b) > 0` for distinct `a, b ∈ U`. No differentiability of
`η` itself is assumed. -/
theorem fderiv_sub_fderiv_apply_sub_pos (hUc : Convex ℝ U)
    (hpos : ∀ u ∈ U, ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ η) u v v) {a b : E} (ha : a ∈ U)
    (hb : b ∈ U) (hab : a ≠ b) : 0 < (fderiv ℝ η a - fderiv ℝ η b) (a - b) := by
  have h := strictMonoOn_fderiv_add_smul_apply hUc hpos ha hb hab
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  simpa using h

/-- On a convex set on which the second derivative of `η` is positive definite, the derivative
`Dη` is injective. -/
theorem injOn_fderiv_of_fderiv_fderiv_pos (hUc : Convex ℝ U)
    (hpos : ∀ u ∈ U, ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ η) u v v) :
    InjOn (fderiv ℝ η) U := by
  intro a ha b hb h
  by_contra hab
  simpa [h] using fderiv_sub_fderiv_apply_sub_pos hUc hpos ha hb hab

end TauCeti
