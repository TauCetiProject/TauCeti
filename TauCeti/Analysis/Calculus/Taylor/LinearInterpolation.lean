/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Taylor.LipschitzDeriv
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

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
whose residual is `-s (h - s)` with `M = 2`.

The bound is the weighted sum of the forward and the backward first-order Taylor residuals at
`t + s` (`TauCeti.norm_sub_sub_smul_le_of_lipschitzOnWith`), with weights `s / h` and
`1 - s / h` chosen so that the slope terms cancel.

The derivative `w' (t + s)` differs from the slope `h⁻¹ • (w (t + h) - w t)` of the interpolant by
at most `M h / 2` (`TauCeti.norm_apply_sub_inv_smul_sub_le_of_lipschitzOnWith`): the same two
residuals, subtracted, cancel the values at `t + s`. Both bounds apply to the difference of two
`C²` functions that agree at the ends of a subinterval `[c, d]` and whose second derivatives differ
there by at most `C`: their first derivatives differ by at most `C (d - c) / 2`
(`ContDiffOn.norm_derivWithin_sub_le_of_norm_iteratedDerivWithin_two_sub_le`) and their values by
at most `C (d - c)² / 8` (`ContDiffOn.norm_sub_le_of_norm_iteratedDerivWithin_two_sub_le`).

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

/-- **The slope residual of linear interpolation.** If `w` has derivative `w' r` within `[a, b]` at
every `r ∈ [a, b]` and `w'` is `M`-Lipschitz on `[a, b]`, then for `a ≤ t`, `0 ≤ s ≤ h`, `0 < h` and
`t + h ≤ b`, the derivative at `t + s` differs from the slope of the linear interpolant of `w` at
`t` and `t + h` by at most `M h / 2`: `‖w' (t + s) - h⁻¹ • (w (t + h) - w t)‖ ≤ M h / 2`. -/
theorem norm_apply_sub_inv_smul_sub_le_of_lipschitzOnWith
    (hw : ∀ r ∈ Icc a b, HasDerivWithinAt w (w' r) (Icc a b) r)
    (hM : LipschitzOnWith M w' (Icc a b)) (ht : a ≤ t) (hs : 0 ≤ s) (hsh : s ≤ h) (hh : 0 < h)
    (hth : t + h ≤ b) :
    ‖w' (t + s) - h⁻¹ • (w (t + h) - w t)‖ ≤ M * h / 2 := by
  have hc : t + s ∈ Icc a b := ⟨by linarith, by linarith⟩
  have h₁ := norm_sub_sub_smul_le_of_lipschitzOnWith hw hM hc (u := t + h) ⟨by linarith, hth⟩
  have h₂ := norm_sub_sub_smul_le_of_lipschitzOnWith hw hM hc (u := t) ⟨ht, by linarith⟩
  -- The value `w (t + s)` cancels in the difference of the two first-order residuals.
  have heq : w' (t + s) - h⁻¹ • (w (t + h) - w t) =
      h⁻¹ • ((w t - w (t + s) - (t - (t + s)) • w' (t + s)) -
        (w (t + h) - w (t + s) - (t + h - (t + s)) • w' (t + s))) := by
    match_scalars <;> field_simp <;> ring
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le), inv_mul_le_iff₀ hh]
  refine (norm_sub_le _ _).trans ((add_le_add h₂ h₁).trans ?_)
  nlinarith [mul_nonneg M.coe_nonneg (mul_nonneg hs (sub_nonneg.2 hsh))]

/-! ### Two functions that agree at the ends of an interval -/

section ContDiffOn

variable {f g : ℝ → E} {c d y C : ℝ}

/-- On `[c, d] ⊆ [a, b]`, the difference of two `C²` functions on `[a, b]` has derivative the
difference of their derivatives within `[a, b]`, which is `C`-Lipschitz if their second derivatives
differ by at most `C`. -/
private theorem hasDerivWithinAt_sub_and_lipschitzOnWith (hsub : Icc c d ⊆ Icc a b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hg : ContDiffOn ℝ 2 g (Icc a b)) {C : ℝ≥0}
    (hC : ∀ r ∈ Icc c d,
      ‖iteratedDerivWithin 2 f (Icc a b) r - iteratedDerivWithin 2 g (Icc a b) r‖ ≤ C) :
    (∀ r ∈ Icc c d, HasDerivWithinAt (f - g)
      (derivWithin f (Icc a b) r - derivWithin g (Icc a b) r) (Icc c d) r) ∧
    LipschitzOnWith C (fun r ↦ derivWithin f (Icc a b) r - derivWithin g (Icc a b) r)
      (Icc c d) := by
  rcases le_or_gt b a with hba | hab
  · have hss : (Icc c d).Subsingleton := (subsingleton_Icc_of_ge hba).anti hsub
    exact ⟨fun r _ ↦ hasDerivWithinAt_iff_hasFDerivWithinAt.2 (.of_subsingleton hss),
      fun u hu v hv ↦ by simp [hss hu hv]⟩
  have hI := uniqueDiffOn_Icc hab
  have h₁ {g : ℝ → E} (hg : ContDiffOn ℝ 2 g (Icc a b)) {r : ℝ} (hr : r ∈ Icc c d) :
      HasDerivWithinAt g (derivWithin g (Icc a b) r) (Icc c d) r :=
    ((hg.differentiableOn (by norm_num) r (hsub hr)).hasDerivWithinAt).mono hsub
  have h₂ {g : ℝ → E} (hg : ContDiffOn ℝ 2 g (Icc a b)) {r : ℝ} (hr : r ∈ Icc c d) :
      HasDerivWithinAt (derivWithin g (Icc a b)) (iteratedDerivWithin 2 g (Icc a b) r)
        (Icc c d) r := by
    simpa only [iteratedDerivWithin_one] using
      (hg.hasDerivWithinAt_iteratedDerivWithin (k := 1) (by norm_num) hI (hsub hr)).mono hsub
  exact ⟨fun r hr ↦ (h₁ hf hr).sub (h₁ hg hr),
    (convex_Icc c d).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun r hr ↦ (h₂ hf hr).fun_sub (h₂ hg hr))
      fun r hr ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hC r hr⟩

/-- Let `f` and `g` be `C²` on `[a, b]`, equal at the ends `c < d` of a subinterval `[c, d]`, with
second derivatives within `[a, b]` differing by at most `C` on `[c, d]`. Then their first
derivatives within `[a, b]` differ by at most `C (d - c) / 2` on `[c, d]`. -/
theorem _root_.ContDiffOn.norm_derivWithin_sub_le_of_norm_iteratedDerivWithin_two_sub_le
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hg : ContDiffOn ℝ 2 g (Icc a b)) (hcd : c < d)
    (hsub : Icc c d ⊆ Icc a b) (hc : f c = g c) (hd : f d = g d)
    (hC : ∀ r ∈ Icc c d,
      ‖iteratedDerivWithin 2 f (Icc a b) r - iteratedDerivWithin 2 g (Icc a b) r‖ ≤ C)
    (hy : y ∈ Icc c d) :
    ‖derivWithin f (Icc a b) y - derivWithin g (Icc a b) y‖ ≤ C * (d - c) / 2 := by
  lift C to ℝ≥0 using (norm_nonneg _).trans (hC y hy)
  obtain ⟨hw, hL⟩ := hasDerivWithinAt_sub_and_lipschitzOnWith hsub hf hg hC
  simpa [hc, hd] using norm_apply_sub_inv_smul_sub_le_of_lipschitzOnWith hw hL le_rfl
    (sub_nonneg.2 hy.1) (sub_le_sub_right hy.2 c) (sub_pos.2 hcd) (add_sub_cancel c d).le

/-- Let `f` and `g` be `C²` on `[a, b]`, equal at the ends of a subinterval `[c, d]`, with second
derivatives within `[a, b]` differing by at most `C` on `[c, d]`. Then `f` and `g` differ by at most
`C (d - c) ^ 2 / 8` on `[c, d]`. -/
theorem _root_.ContDiffOn.norm_sub_le_of_norm_iteratedDerivWithin_two_sub_le
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hg : ContDiffOn ℝ 2 g (Icc a b)) (hsub : Icc c d ⊆ Icc a b)
    (hc : f c = g c) (hd : f d = g d)
    (hC : ∀ r ∈ Icc c d,
      ‖iteratedDerivWithin 2 f (Icc a b) r - iteratedDerivWithin 2 g (Icc a b) r‖ ≤ C)
    (hy : y ∈ Icc c d) : ‖f y - g y‖ ≤ C * (d - c) ^ 2 / 8 := by
  lift C to ℝ≥0 using (norm_nonneg _).trans (hC y hy)
  obtain ⟨hw, hL⟩ := hasDerivWithinAt_sub_and_lipschitzOnWith hsub hf hg hC
  have h := norm_sub_sub_div_smul_sub_le_of_lipschitzOnWith hw hL le_rfl (sub_nonneg.2 hy.1)
    (sub_le_sub_right hy.2 c) (add_sub_cancel c d).le
  simp only [add_sub_cancel, Pi.sub_apply, hc, hd, sub_self, sub_zero, smul_zero] at h
  -- `4 (y - c) (d - y) ≤ (d - c)²`
  nlinarith [mul_nonneg C.coe_nonneg (sq_nonneg (y - c - (d - y)))]

end ContDiffOn

end TauCeti
