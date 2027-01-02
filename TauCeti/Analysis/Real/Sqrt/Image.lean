/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Real.Sqrt

/-!
# Images of rays under substitutions with a square root

This file computes the images of open rays, and of the real line, under the substitutions
`r ↦ √(r² + q)` and `t ↦ t + √(t² + p)`, as used in changes of variables in integrals.

## Main results

* `Real.image_sqrt_sq_add_Ioi`: `r ↦ √(r² + q)` maps `(√(-q), ∞)` onto `(√q, ∞)`.
* `Real.image_sqrt_sq_add_sq_Ioi`: `s ↦ √(s² + x²)` maps `(0, ∞)` onto `(|x|, ∞)`.
* `Real.image_add_sqrt_sq_add_eq_Ioi`: for `p > 0`, `t ↦ t + √(t² + p)` maps `ℝ` onto `(0, ∞)`.

## References

`Real.image_add_sqrt_sq_add_eq_Ioi` is extracted from, and its proof adapted from, Jeremy Tan's
[Mathlib PR #34397](https://github.com/leanprover-community/mathlib4/pull/34397), commit
`376352b6e080265bc0380074baaf9aafa0b70a80`.
-/

public section

namespace Real

/-- For every real `q`, the map `r ↦ √(r² + q)` sends `(√(-q), ∞)` onto `(√q, ∞)`. -/
theorem image_sqrt_sq_add_Ioi (q : ℝ) :
    (fun r : ℝ ↦ √(r ^ 2 + q)) '' Set.Ioi √(-q) = Set.Ioi √q := by
  have hpos {r : ℝ} (hr : r ∈ Set.Ioi √(-q)) : 0 < r ^ 2 + q := by
    linarith [(Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hr)).1 hr]
  ext t
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr0 : 0 < r := (Real.sqrt_nonneg _).trans_lt hr
    exact Real.sqrt_lt_sqrt_iff_of_pos (hpos hr) |>.2 (by linarith [pow_pos hr0 2])
  · intro ht
    have ht0 : 0 < t := (Real.sqrt_nonneg _).trans_lt ht
    have hq : q < t ^ 2 := (Real.sqrt_lt' ht0).1 ht
    refine ⟨√(t ^ 2 - q), Real.sqrt_lt_sqrt_iff_of_pos (sub_pos.2 hq) |>.2
      (by linarith [pow_pos ht0 2]), ?_⟩
    simp only [Real.sq_sqrt (sub_pos.2 hq).le, sub_add_cancel, Real.sqrt_sq ht0.le]

/-- `s ↦ √(s² + x²)` maps `(0, ∞)` onto `(|x|, ∞)`. -/
theorem image_sqrt_sq_add_sq_Ioi (x : ℝ) :
    (fun s : ℝ ↦ √(s ^ 2 + x ^ 2)) '' Set.Ioi 0 = Set.Ioi |x| := by
  have h := image_sqrt_sq_add_Ioi (x ^ 2)
  rwa [sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg x)), sqrt_sq_eq_abs] at h

/-- For `0 < p`, the map `t ↦ t + √(t² + p)` sends `ℝ` onto `(0, ∞)`. -/
theorem image_add_sqrt_sq_add_eq_Ioi {p : ℝ} (hp : 0 < p) :
    (fun t : ℝ ↦ t + √(t ^ 2 + p)) '' Set.univ = Set.Ioi 0 := by
  ext x
  rw [Set.image_univ, Set.mem_range, Set.mem_Ioi]
  refine ⟨fun ⟨t, ht⟩ ↦ ht.symm ▸ add_sqrt_sq_add_pos hp t, fun hx ↦ ?_⟩
  use (x ^ 2 - p) / (2 * x)
  have hradicand : ((x ^ 2 - p) / (2 * x)) ^ 2 + p = ((x ^ 2 + p) / (2 * x)) ^ 2 := by
    field_simp
    ring
  have hsqrt : √(((x ^ 2 - p) / (2 * x)) ^ 2 + p) = (x ^ 2 + p) / (2 * x) := by
    rw [hradicand, sqrt_sq (by positivity)]
  rw [hsqrt]
  field_simp
  ring

end Real
