/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Convexity of powers of the norm, and the strict triangle inequality for series

In every real seminormed space, the `q`-th power of the norm is a convex function for every exponent
`1 ≤ q`, as the composition of the convex norm with the convex nondecreasing function `t ↦ t ^ q`
on `[0, ∞)`. In particular, for `0 ≤ a` every quadratic `x ↦ (a / 2) ‖x‖² + c` is convex.

In a strictly convex real normed space, the `q`-th power of the norm is a strictly convex function
for every exponent `1 < q`. Both kinds of strictness are needed: strict convexity of `t ↦ t ^ q` on
`[0, ∞)` separates points of different norms, and strict convexity of the space separates distinct
points of equal norm. The exponent `q = 1` is excluded, since the norm itself is affine along every
ray.

This is the pointwise input for strict convexity of the spaces `Lᵖ(μ; E)` with `1 < p < ∞`
(`MeasureTheory.Lp.strictConvexSpace`).

In a strictly convex real normed space the triangle inequality for a series with summable norms is
strict as soon as two of its terms do not lie on a common ray.

## Main statements

* `TauCeti.convexOn_norm_rpow` — `x ↦ ‖x‖ ^ q` is convex on a real seminormed space, for `1 ≤ q`.
* `TauCeti.convexOn_mul_norm_sq_add` — `x ↦ (a / 2) ‖x‖² + c` is convex on every convex set, for
  `0 ≤ a`.
* `TauCeti.strictConvexOn_norm_rpow` — `x ↦ ‖x‖ ^ q` is strictly convex on a strictly convex real
  normed space, for `1 < q`.
* `TauCeti.strictConvexOn_mul_norm_sq_add` — `x ↦ (a / 2) ‖x‖² + c` is strictly convex on every
  convex set in a strictly convex real normed space, for `0 < a`.
* `TauCeti.norm_tsum_lt_tsum_norm_of_not_sameRay` — `‖∑' i, f i‖ < ∑' i, ‖f i‖` in a strictly
  convex real normed space when the norms are summable and two terms are not on a common ray.
-/

public section

open Set

namespace TauCeti

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Convexity of powers of the norm.** In a real seminormed space, the function `x ↦ ‖x‖ ^ q` is
convex for every exponent `1 ≤ q`. -/
theorem convexOn_norm_rpow {q : ℝ} (hq : 1 ≤ q) : ConvexOn ℝ univ fun x : E ↦ ‖x‖ ^ q := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hle := convexOn_univ_norm.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hle ⊢
  calc ‖a • x + b • y‖ ^ q ≤ (a * ‖x‖ + b * ‖y‖) ^ q :=
        Real.rpow_le_rpow (norm_nonneg _) hle (zero_le_one.trans hq)
    _ ≤ a * ‖x‖ ^ q + b * ‖y‖ ^ q := by
        simpa only [smul_eq_mul] using
          (convexOn_rpow hq).2 (mem_Ici.2 (norm_nonneg x)) (mem_Ici.2 (norm_nonneg y)) ha hb hab

/-- For `0 ≤ a`, the quadratic `x ↦ (a / 2) ‖x‖² + c` is convex on every convex set in a real
seminormed space. -/
theorem convexOn_mul_norm_sq_add {s : Set E} (hs : Convex ℝ s) {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    ConvexOn ℝ s fun x : E ↦ a / 2 * ‖x‖ ^ 2 + c :=
  (((convexOn_norm hs).pow (fun _ _ ↦ norm_nonneg _) 2).smul
    (by positivity : 0 ≤ a / 2)).add_const c

end Seminormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]

/-- **Strict convexity of powers of the norm.** In a strictly convex real normed space, the
function `x ↦ ‖x‖ ^ q` is strictly convex for every exponent `1 < q`. -/
theorem strictConvexOn_norm_rpow {q : ℝ} (hq : 1 < q) :
    StrictConvexOn ℝ univ fun x : E ↦ ‖x‖ ^ q := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  -- The norm of the combination is at most the combination of the norms.
  have hle := convexOn_univ_norm.2 (mem_univ x) (mem_univ y) ha.le hb.le hab
  simp only [smul_eq_mul] at hle ⊢
  rcases ne_or_eq ‖x‖ ‖y‖ with hn | hn
  · -- Points of different norms: strict convexity of `t ↦ t ^ q`.
    calc ‖a • x + b • y‖ ^ q ≤ (a * ‖x‖ + b * ‖y‖) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) hle hq0.le
      _ < a * ‖x‖ ^ q + b * ‖y‖ ^ q := by
          simpa only [smul_eq_mul] using
            (strictConvexOn_rpow hq).2 (mem_Ici.2 (norm_nonneg x)) (mem_Ici.2 (norm_nonneg y))
              hn ha hb hab
  · -- Distinct points of equal norm: strict convexity of the space.
    have hlt : ‖a • x + b • y‖ < ‖x‖ :=
      norm_combo_lt_of_ne le_rfl hn.symm.le hxy ha hb hab
    calc ‖a • x + b • y‖ ^ q < ‖x‖ ^ q := Real.rpow_lt_rpow (norm_nonneg _) hlt hq0
      _ = a * ‖x‖ ^ q + b * ‖y‖ ^ q := by rw [← hn, ← add_mul, hab, one_mul]

/-- For `0 < a`, the quadratic `x ↦ (a / 2) ‖x‖² + c` is strictly convex on every convex set in a
strictly convex real normed space. -/
theorem strictConvexOn_mul_norm_sq_add {s : Set E} (hs : Convex ℝ s) {a : ℝ} (ha : 0 < a)
    (c : ℝ) : StrictConvexOn ℝ s fun x : E ↦ a / 2 * ‖x‖ ^ 2 + c := by
  have h := (strictConvexOn_norm_rpow (E := E) one_lt_two).subset (subset_univ s) hs
  refine StrictConvexOn.add_const ⟨hs, fun x hx y hy hxy t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩ c
  have key := mul_lt_mul_of_pos_left (h.2 hx hy hxy ht₁ ht₂ ht) (half_pos ha)
  simp only [Real.rpow_two, smul_eq_mul] at key ⊢
  linarith

/-- **Strict triangle inequality for series.** In a strictly convex real normed space, if the
norms of a family `f` are summable and two of its terms `f i`, `f j` do not lie on a common ray,
then the norm of the sum is strictly smaller than the sum of the norms. -/
theorem norm_tsum_lt_tsum_norm_of_not_sameRay {ι : Type*} {f : ι → E}
    (hf : Summable fun i ↦ ‖f i‖) {i j : ι} (hij : ¬SameRay ℝ (f i) (f j)) :
    ‖∑' k, f k‖ < ∑' k, ‖f k‖ := by
  by_cases hs : Summable f
  · classical
    have hne : i ≠ j := by
      rintro rfl
      exact hij (SameRay.refl _)
    -- Split off the two terms `f i` and `f j`; the strict inequality comes from them.
    rw [← hs.sum_add_tsum_compl (s := {i, j}), ← hf.sum_add_tsum_compl (s := {i, j}),
      Finset.sum_pair hne, Finset.sum_pair hne]
    exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (norm_add_lt_of_not_sameRay hij)
      (norm_tsum_le_tsum_norm (hf.subtype _)))
  · rw [tsum_eq_zero_of_not_summable hs, norm_zero]
    exact hf.tsum_pos (fun _ ↦ norm_nonneg _) i
      (norm_pos_iff.2 fun h ↦ hij (h ▸ SameRay.zero_left _))

end TauCeti
