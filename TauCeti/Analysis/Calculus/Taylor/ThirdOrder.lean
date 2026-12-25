/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Taylor.LipschitzDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Third-order Taylor residuals of curves with a Lipschitz third derivative

Let `w : ℝ → E` be a curve in a real normed space with successive derivatives `w'`, `w''`, `w'''`
within `[a, b]`, the last of them `M`-Lipschitz on `[a, b]`. For `s` and `u` in `[a, b]`, in either
order, and `d = u - s`, this file bounds three expressions that vanish when `w` is a cubic
polynomial:

* the Taylor residual `w u - w s - d • w' s - (d² / 2) • w'' s - (d³ / 6) • w''' s`, by `M d⁴ / 24`
  (`TauCeti.norm_sub_sub_smul_sub_smul_sub_smul_le_of_lipschitzOnWith`);
* `3 • (w u - w s) - d • (w' u + 2 • w' s) - (d² / 2) • w'' s`, by `M d⁴ / 24`
  (`TauCeti.norm_three_smul_sub_sub_smul_sub_smul_le_of_lipschitzOnWith`);
* `6 • (w u - w s) - (6 d) • w' s - d² • (w'' u + 2 • w'' s)`, by `M d⁴ / 4`
  (`TauCeti.norm_six_smul_sub_sub_smul_sub_smul_le_of_lipschitzOnWith`).

The last two do not involve `w'''`. They relate the values and first two derivatives of `w` at two
points: the second derivative at `s` is expressed by values and slopes, or the slope at `s` by
values and second derivatives. On consecutive intervals they give the equations of cubic spline
interpolation for the slopes and for the moments at the breakpoints, with the sharp defects.

All three constants are attained by `w r = (r - s) ^ 4`, for which `M = 24`.

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  §2.4.2, for the equations for the moments and §2.4.3 for their defects.
-/

public section

open Set
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w w' w'' w''' : ℝ → E} {a b s u : ℝ} {M : ℝ≥0}

/-- **The third-order Taylor residual.** If `w`, `w'`, `w''` have derivatives `w'`, `w''`, `w'''`
within `[a, b]` and `w'''` is `M`-Lipschitz on `[a, b]`, then for `s`, `u` in `[a, b]`, in either
order, `w u` differs from the cubic Taylor polynomial of `w` at `s` by at most
`M (u - s) ^ 4 / 24`. -/
theorem norm_sub_sub_smul_sub_smul_sub_smul_le_of_lipschitzOnWith
    (hw : ∀ r ∈ Icc a b, HasDerivWithinAt w (w' r) (Icc a b) r)
    (hw' : ∀ r ∈ Icc a b, HasDerivWithinAt w' (w'' r) (Icc a b) r)
    (hw'' : ∀ r ∈ Icc a b, HasDerivWithinAt w'' (w''' r) (Icc a b) r)
    (hM : LipschitzOnWith M w''' (Icc a b)) (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) :
    ‖w u - w s - (u - s) • w' s - ((u - s) ^ 2 / 2) • w'' s - ((u - s) ^ 3 / 6) • w''' s‖ ≤
      M * (u - s) ^ 4 / 24 := by
  have hd (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt (fun ρ ↦ w ρ - (ρ - s) • w' s - ((ρ - s) ^ 2 / 2) • w'' s -
          ((ρ - s) ^ 3 / 6) • w''' s)
        (w' r - w' s - (r - s) • w'' s - ((r - s) ^ 2 / 2) • w''' s) (Icc a b) r := by
    have h1 := (hasDerivAt_id' r).sub_const s
    convert (((hw r hr).fun_sub (h1.smul_const (w' s)).hasDerivWithinAt).fun_sub
      (((h1.fun_pow 2).div_const 2).smul_const (w'' s)).hasDerivWithinAt).fun_sub
      (((h1.fun_pow 3).div_const 6).smul_const (w''' s)).hasDerivWithinAt using 1
    push_cast
    module
  have key := norm_image_sub_le_of_norm_deriv_le_mul_abs_sub_pow (n := 3) (C := M / 6) hd
    (fun r hr ↦ (norm_sub_sub_smul_sub_smul_le_of_lipschitzOnWith hw' hw'' hM hs hr).trans_eq
      (by ring)) hs hu
  convert key using 1
  · congr 1
    simp only [sub_self, zero_smul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div]
    abel
  · rw [Even.pow_abs (by decide)]
    push_cast
    ring

/-- The two-sided residual of the trapezoidal rule, doubled. -/
private lemma norm_two_smul_sub_sub_smul_le_of_lipschitzOnWith
    (hw : ∀ r ∈ Icc a b, HasDerivWithinAt w (w' r) (Icc a b) r)
    (hw' : ∀ r ∈ Icc a b, HasDerivWithinAt w' (w'' r) (Icc a b) r)
    (hM : LipschitzOnWith M w'' (Icc a b)) (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) :
    ‖(2 : ℝ) • (w u - w s) - (u - s) • (w' u + w' s)‖ ≤ M * |u - s| ^ 3 / 6 := by
  wlog hsu : s ≤ u generalizing s u
  · rw [abs_sub_comm, ← norm_neg]
    convert this hu hs (le_of_not_ge hsu) using 2
    module
  have h := norm_sub_sub_smul_add_le_of_lipschitzOnWith hw hw' hM hs.1 (sub_nonneg.2 hsu)
    (by linarith [hu.2])
  rw [add_sub_cancel] at h
  calc ‖(2 : ℝ) • (w u - w s) - (u - s) • (w' u + w' s)‖
      = 2 * ‖w u - w s - ((u - s) / 2) • (w' s + w' u)‖ := by
        rw [← Real.norm_of_nonneg (zero_le_two (α := ℝ)), ← norm_smul,
          Real.norm_of_nonneg zero_le_two]
        congr 1
        module
    _ ≤ M * |u - s| ^ 3 / 6 := by
        rw [abs_of_nonneg (sub_nonneg.2 hsu)]
        linarith

/-- **Slopes and one second derivative of a curve.** If `w`, `w'`, `w''` have derivatives `w'`,
`w''`, `w'''` within `[a, b]` and `w'''` is `M`-Lipschitz on `[a, b]`, then for `s`, `u` in
`[a, b]`, in either order, the second derivative at `s` is given by values and slopes at `s` and
`u` up to the stated error, which is zero for cubic polynomials. -/
theorem norm_three_smul_sub_sub_smul_sub_smul_le_of_lipschitzOnWith
    (hw : ∀ r ∈ Icc a b, HasDerivWithinAt w (w' r) (Icc a b) r)
    (hw' : ∀ r ∈ Icc a b, HasDerivWithinAt w' (w'' r) (Icc a b) r)
    (hw'' : ∀ r ∈ Icc a b, HasDerivWithinAt w'' (w''' r) (Icc a b) r)
    (hM : LipschitzOnWith M w''' (Icc a b)) (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) :
    ‖(3 : ℝ) • (w u - w s) - (u - s) • (w' u + (2 : ℝ) • w' s) - ((u - s) ^ 2 / 2) • w'' s‖ ≤
      M * (u - s) ^ 4 / 24 := by
  have hd (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt (fun ρ ↦ (3 : ℝ) • (w ρ - w s) - (ρ - s) • (w' ρ + (2 : ℝ) • w' s) -
          ((ρ - s) ^ 2 / 2) • w'' s)
        ((2 : ℝ) • (w' r - w' s) - (r - s) • (w'' r + w'' s)) (Icc a b) r := by
    have h1 := (hasDerivAt_id' r).sub_const s
    convert ((((hw r hr).sub_const (w s)).fun_const_smul (3 : ℝ)).fun_sub
      (h1.hasDerivWithinAt.fun_smul ((hw' r hr).add_const ((2 : ℝ) • w' s)))).fun_sub
      (((h1.fun_pow 2).div_const 2).smul_const (w'' s)).hasDerivWithinAt using 1
    push_cast
    module
  have key := norm_image_sub_le_of_norm_deriv_le_mul_abs_sub_pow (n := 3) (C := M / 6) hd
    (fun r hr ↦ (norm_two_smul_sub_sub_smul_le_of_lipschitzOnWith hw' hw'' hM hs hr).trans_eq
      (by ring)) hs hu
  convert key using 1
  · simp
  · rw [Even.pow_abs (by decide)]
    push_cast
    ring

/-- **Second derivatives and one slope of a curve.** If `w`, `w'`, `w''` have derivatives `w'`,
`w''`, `w'''` within `[a, b]` and `w'''` is `M`-Lipschitz on `[a, b]`, then for `s`, `u` in
`[a, b]`, in either order, the slope at `s` is given by values and second derivatives at `s` and
`u` up to the stated error, which is zero for cubic polynomials. -/
theorem norm_six_smul_sub_sub_smul_sub_smul_le_of_lipschitzOnWith
    (hw : ∀ r ∈ Icc a b, HasDerivWithinAt w (w' r) (Icc a b) r)
    (hw' : ∀ r ∈ Icc a b, HasDerivWithinAt w' (w'' r) (Icc a b) r)
    (hw'' : ∀ r ∈ Icc a b, HasDerivWithinAt w'' (w''' r) (Icc a b) r)
    (hM : LipschitzOnWith M w''' (Icc a b)) (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) :
    ‖(6 : ℝ) • (w u - w s) - (6 * (u - s)) • w' s - (u - s) ^ 2 • (w'' u + (2 : ℝ) • w'' s)‖ ≤
      M * (u - s) ^ 4 / 4 := by
  -- The derivative is a combination of a doubled trapezoidal residual of `w'` and a first-order
  -- Taylor residual of `w''`.
  have hd (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt (fun ρ ↦ (6 : ℝ) • (w ρ - w s) - (6 * (ρ - s)) • w' s -
          (ρ - s) ^ 2 • (w'' ρ + (2 : ℝ) • w'' s))
        ((3 : ℝ) • ((2 : ℝ) • (w' r - w' s) - (r - s) • (w'' r + w'' s)) -
          (r - s) • (w'' s - w'' r - (s - r) • w''' r)) (Icc a b) r := by
    have h1 := (hasDerivAt_id' r).sub_const s
    convert ((((hw r hr).sub_const (w s)).fun_const_smul (6 : ℝ)).fun_sub
      ((h1.const_mul 6).smul_const (w' s)).hasDerivWithinAt).fun_sub
      ((h1.fun_pow 2).hasDerivWithinAt.fun_smul
        ((hw'' r hr).add_const ((2 : ℝ) • w'' s))) using 1
    push_cast
    module
  have key := norm_image_sub_le_of_norm_deriv_le_mul_abs_sub_pow (n := 3) (C := M) hd
    (fun r hr ↦ by
      have h₁ := norm_two_smul_sub_sub_smul_le_of_lipschitzOnWith hw' hw'' hM hs hr
      have h₂ := norm_sub_sub_smul_le_of_lipschitzOnWith hw'' hM hr hs
      rw [← neg_sub r s, neg_sq, ← sq_abs, neg_sub] at h₂
      calc _ ≤ 3 * (M * |r - s| ^ 3 / 6) + |r - s| * (M * |r - s| ^ 2 / 2) := by
            refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul, Real.norm_ofNat]
              gcongr
            · rw [norm_smul, Real.norm_eq_abs]
              gcongr
        _ = M * |r - s| ^ 3 := by ring) hs hu
  convert key using 1
  · simp
  · rw [Even.pow_abs (by decide)]
    push_cast
    ring

end TauCeti
