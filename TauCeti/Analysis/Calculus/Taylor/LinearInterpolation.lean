/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Taylor.LipschitzDeriv

/-!
# The linear interpolation residual of a curve with a Lipschitz derivative

Let `w : ℝ → E` be a curve in a real normed space with derivative `w' r` within `[a, b]` at every
`r ∈ [a, b]`, and let `w'` be `M`-Lipschitz on `[a, b]`. On a subinterval `[t, t + h]`, the value
of `w` at `t + s` differs from the linear interpolant of its values at the endpoints by
`‖w (t + s) - w t - (s / h) • (w (t + h) - w t)‖ ≤ M s (h - s) / 2` for `0 ≤ s ≤ h`
(`TauCeti.norm_sub_sub_div_smul_sub_le_of_lipschitzOnWith`). At `s = h / 2` this is the
midpoint interpolation residual `M h² / 8` of
`TauCeti.norm_sub_half_smul_add_le_of_lipschitzOnWith`, and integrated over `s ∈ [0, h]` it
gives `M h³ / 12`, the constant of the trapezoidal rule. The constant is attained by `w r = r²`,
whose residual is `-s (h - s)` with `M = 2`. If the interpolant takes arbitrary values `p` and `q`
at the nodes instead of `w t` and `w (t + h)`, the bound increases by
`(1 - s / h) ‖w t - p‖ + (s / h) ‖w (t + h) - q‖`
(`TauCeti.norm_sub_sub_div_smul_sub_le_add_of_lipschitzOnWith`).

The bound is the weighted sum of the forward and the backward first-order Taylor residuals at
`t + s` (`TauCeti.norm_sub_sub_smul_le_of_lipschitzOnWith`), with weights `s / h` and
`1 - s / h` chosen so that the slope terms cancel.

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  Section 2.1.4, for the error of polynomial interpolation, whose case of two nodes is
  `f x - P x = f''(ξ) (x - x₀) (x - x₁) / 2` for a `C²` function; the bound for a Lipschitz
  derivative is proved here.
-/

public section

open Set
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w w' : ℝ → E} {a b t h s : ℝ} {M : ℝ≥0}

/-- **The linear interpolation residual.** If `w` has derivative `w' r` within `[a, b]` at every
`r ∈ [a, b]` and `w'` is `M`-Lipschitz on `[a, b]`, then for `a ≤ t`, `0 ≤ s ≤ h` and
`t + h ≤ b`, the value of `w` at `t + s` differs from the linear interpolant of its values at `t`
and `t + h` by at most `M s (h - s) / 2`:
`‖w (t + s) - w t - (s / h) • (w (t + h) - w t)‖ ≤ M s (h - s) / 2`. -/
theorem norm_sub_sub_div_smul_sub_le_of_lipschitzOnWith
    (hw : ∀ r ∈ Icc a b, HasDerivWithinAt w (w' r) (Icc a b) r)
    (hM : LipschitzOnWith M w' (Icc a b)) (ht : a ≤ t) (hs : 0 ≤ s) (hsh : s ≤ h)
    (hth : t + h ≤ b) :
    ‖w (t + s) - w t - (s / h) • (w (t + h) - w t)‖ ≤ M * s * (h - s) / 2 := by
  rcases (hs.trans hsh).eq_or_lt with rfl | hh
  · obtain rfl : s = 0 := le_antisymm hsh hs
    simp
  -- Write `s = q h` with `q ∈ [0, 1]`.
  obtain ⟨q, rfl⟩ : ∃ q, s = q * h := ⟨s / h, by field_simp⟩
  have hq0 : 0 ≤ q := nonneg_of_mul_nonneg_left hs hh
  have hq1 : q ≤ 1 := by nlinarith
  have hc : t + q * h ∈ Icc a b := ⟨by nlinarith, by nlinarith⟩
  have h₁ := norm_sub_sub_smul_le_of_lipschitzOnWith hw hM hc (u := t + h) ⟨by linarith, hth⟩
  have h₂ := norm_sub_sub_smul_le_of_lipschitzOnWith hw hM hc (u := t) ⟨ht, by linarith⟩
  -- The forward and backward first-order residuals at `t + q h`, with weights `q` and `1 - q`,
  -- have slope terms `-q (1 - q) h` and `(1 - q) q h`, which cancel in their sum.
  have heq : w (t + q * h) - w t - (q * h / h) • (w (t + h) - w t) =
      -(q • (w (t + h) - w (t + q * h) - (t + h - (t + q * h)) • w' (t + q * h)) +
        (1 - q) • (w t - w (t + q * h) - (t - (t + q * h)) • w' (t + q * h))) := by
    rw [mul_div_cancel_right₀ q hh.ne']
    module
  rw [heq, norm_neg]
  calc _ ≤ q * (M * (t + h - (t + q * h)) ^ 2 / 2) + (1 - q) * (M * (t - (t + q * h)) ^ 2 / 2) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg hq0]
          exact mul_le_mul_of_nonneg_left h₁ hq0
        · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hq1)]
          exact mul_le_mul_of_nonneg_left h₂ (sub_nonneg.2 hq1)
    _ = M * (q * h) * (h - q * h) / 2 := by ring

/-- **Linear interpolation between perturbed node values.** If `w` has derivative `w' r` within
`[a, b]` at every `r ∈ [a, b]` and `w'` is `M`-Lipschitz on `[a, b]`, then for `a ≤ t`,
`0 ≤ s ≤ h`, `t + h ≤ b` and any vectors `p` and `q`, the value of `w` at `t + s` differs from the
linear interpolant between `p` at `t` and `q` at `t + h` by at most the interpolation residual plus
the linear interpolant between the errors at the two nodes:
`‖w (t + s) - p - (s / h) • (q - p)‖ ≤
M s (h - s) / 2 + (1 - s / h) ‖w t - p‖ + (s / h) ‖w (t + h) - q‖`.
At `p = w t` and `q = w (t + h)` this is `norm_sub_sub_div_smul_sub_le_of_lipschitzOnWith`. -/
theorem norm_sub_sub_div_smul_sub_le_add_of_lipschitzOnWith
    (hw : ∀ r ∈ Icc a b, HasDerivWithinAt w (w' r) (Icc a b) r)
    (hM : LipschitzOnWith M w' (Icc a b)) (ht : a ≤ t) (hs : 0 ≤ s) (hsh : s ≤ h)
    (hth : t + h ≤ b) (p q : E) :
    ‖w (t + s) - p - (s / h) • (q - p)‖ ≤
      M * s * (h - s) / 2 + (1 - s / h) * ‖w t - p‖ + s / h * ‖w (t + h) - q‖ := by
  have hh : 0 ≤ h := hs.trans hsh
  have heq : w (t + s) - p - (s / h) • (q - p) =
      (w (t + s) - w t - (s / h) • (w (t + h) - w t)) + (1 - s / h) • (w t - p) +
        (s / h) • (w (t + h) - q) := by
    module
  rw [heq]
  refine norm_add₃_le.trans (add_le_add (add_le_add
    (norm_sub_sub_div_smul_sub_le_of_lipschitzOnWith hw hM ht hs hsh hth) ?_) ?_)
  · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (div_le_one_of_le₀ hsh hh))]
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs hh)]

/-- **The midpoint interpolation residual.** If `w` has derivative `w' r` within `[a, b]` at every
`r ∈ [a, b]` and `w'` is `M`-Lipschitz on `[a, b]`, then for `a ≤ t`, `0 ≤ h` and `t + h ≤ b`,
`‖w (t + h / 2) - (1 / 2) • (w t + w (t + h))‖ ≤ M h ^ 2 / 8`. -/
theorem norm_sub_half_smul_add_le_of_lipschitzOnWith
    (hw : ∀ r ∈ Icc a b, HasDerivWithinAt w (w' r) (Icc a b) r)
    (hM : LipschitzOnWith M w' (Icc a b)) (ht : a ≤ t) (hh : 0 ≤ h) (hth : t + h ≤ b) :
    ‖w (t + h / 2) - (1 / 2 : ℝ) • (w t + w (t + h))‖ ≤ M * h ^ 2 / 8 := by
  rcases hh.eq_or_lt with rfl | hpos
  · simp only [zero_div, add_zero, ← two_smul ℝ (w t), smul_smul]
    norm_num
  convert norm_sub_sub_div_smul_sub_le_of_lipschitzOnWith hw hM ht (s := h / 2) (by positivity)
    (by linarith) hth using 1
  · rw [div_div_cancel_left₀ hpos.ne']
    congr 1
    module
  · ring

end TauCeti
