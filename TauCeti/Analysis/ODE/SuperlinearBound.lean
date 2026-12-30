/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Global functions with superlinear growth are bounded

A solution of `y' = y ^ 2` with a positive value blows up in finite time. The same holds for a
function `f` whose derivative dominates a multiple of `f ^ 2 - A`: once `f` exceeds a threshold
depending only on the constants, it increases, and `-1 / f` grows at least linearly, which is
impossible on a half-line, since `-1 / f` is negative. So a differentiable function defined on a
whole half-line `[a, ∞)` with

`f ^ 2 ≤ C (1 + f')`

is bounded above by `√(2C)`, whatever its initial value. The bound is a priori: it holds for every
such function with the same constant. This is how a quadratic isoperimetric inequality between a
functional and its dissipation bounds the functional along every gradient half-line.

## Main results

* `TauCeti.le_sqrt_of_forall_sq_le_mul_one_add`: the bound `f ≤ √(2C)`.

## References

* G. Teschl, *Ordinary differential equations and dynamical systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, Section 1.5, on comparison with
  sub-solutions and blow-up in finite time.
-/

public section

open Set

namespace TauCeti

/-- **A half-line of superlinear growth is bounded.** Let `f` be differentiable on `[a, ∞)` with
derivative `f'`, and suppose that `f ^ 2 ≤ C (1 + f')` there, for a constant `C ≥ 0`. Then
`f ≤ √(2C)` on `[a, ∞)`. -/
theorem le_sqrt_of_forall_sq_le_mul_one_add {f f' : ℝ → ℝ} {C a : ℝ} (hC : 0 ≤ C)
    (hf : ∀ s, a ≤ s → HasDerivAt f (f' s) s) (h : ∀ s, a ≤ s → f s ^ 2 ≤ C * (1 + f' s)) {s : ℝ}
    (hs : a ≤ s) : f s ≤ √(2 * C) := by
  by_contra! hlt
  have hm : 0 < f s := (Real.sqrt_nonneg _).trans_lt hlt
  have hm2 : 2 * C < f s ^ 2 := (Real.sqrt_lt' hm).1 hlt
  have hC0 : 0 < C := hC.lt_of_ne fun h0 ↦ by
    have := h s hs
    rw [← h0] at this hm2
    linarith
  -- Beyond `s` the function stays above `f s`: where it takes the value `f s`, its derivative is
  -- positive, since `f s ^ 2 > 2C`.
  have hpos {r : ℝ} (hr : r ∈ Ici s) : f s ≤ f r := by
    have hle := image_le_of_deriv_right_lt_deriv_boundary' (a := s) (b := r) (f := fun r ↦ -f r)
      (f' := fun r ↦ -f' r) (B := fun _ ↦ -f s) (B' := fun _ ↦ 0)
      (fun x hx ↦ (hf x (hs.trans hx.1)).continuousAt.neg.continuousWithinAt)
      (fun x hx ↦ (hf x (hs.trans hx.1)).neg.hasDerivWithinAt) le_rfl continuousOn_const
      (fun _ _ ↦ hasDerivWithinAt_const _ _ _) (fun x hx hfx ↦ by
        have hx' := h x (hs.trans hx.1)
        rw [neg_inj.1 hfx] at hx'
        nlinarith) ⟨hr, le_rfl⟩
    exact neg_le_neg_iff.1 hle
  -- So `-1 / f` grows at least with slope `1 / (2C)`.
  have hd {r : ℝ} (hr : r ∈ Ici s) :
      HasDerivAt (fun r ↦ -(f r)⁻¹ - r / (2 * C)) (f' r / f r ^ 2 - 1 / (2 * C)) r := by
    refine (((hf r (hs.trans hr)).fun_inv (hm.trans_le (hpos hr)).ne').fun_neg.fun_sub
      ((hasDerivAt_id' r).div_const (2 * C))).congr_deriv ?_
    rw [neg_div, neg_neg]
  have hmono' : MonotoneOn (fun r ↦ -(f r)⁻¹ - r / (2 * C)) (Ici s) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s)
      (fun r hr ↦ (hd hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hd (interior_subset hr)).hasDerivWithinAt) fun r hr ↦ by
        have hr' := interior_subset hr
        have h1 := pow_le_pow_left₀ hm.le (hpos hr') 2
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) (hm2.trans_le h1 |>.trans' (by positivity))]
        nlinarith [h r (hs.trans hr')]
  -- At the time `s + 2C / f s` this contradicts `-1 / f < 0`.
  have hr : s + 2 * C / f s ∈ Ici s := le_add_of_nonneg_right (by positivity)
  have hle := hmono' self_mem_Ici hr hr
  have hinv : 0 < (f (s + 2 * C / f s))⁻¹ := inv_pos.2 (hm.trans_le (hpos hr))
  have hcancel : (s + 2 * C / f s) / (2 * C) = s / (2 * C) + (f s)⁻¹ := by field_simp
  simp only [hcancel] at hle
  linarith

end TauCeti
