/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic

/-!
# Sturm comparison with the model solution of arbitrary initial data

Let `s_κ = curvatureSine κ` and `c_κ = curvatureCosine κ` be the solutions of `y'' + κ y = 0`
with `y(0) = 0`, `y'(0) = 1` and `y(0) = 1`, `y'(0) = 0`, and let `h = f₀ c_κ + a s_κ` be the model
solution with value `f₀` and slope `a` at `0`. If `f(0) = f₀`, `f'(0) = a` and `f'' + κ f ≤ 0` on
`[0, b]`, and if `h` is positive on `[0, b]`, then `f ≤ h` on `[0, b]`.

The proof uses the Wronskian `w = f' h - f h'`, which vanishes at `0` and satisfies
`w' = (f'' + κ f) h ≤ 0`, so that `w ≤ 0` and `f / h`, whose derivative is `w / h²`, decreases
from its initial value `1`.

This is the scalar form of the comparison of parallel curves under a lower curvature bound: the
density `a(s, t)` of the normal strip of an arc with geodesic curvature `k_g` satisfies
`a_tt + K a = 0`, `a(s, 0) = 1` and `a_t(s, 0) = -k_g(s)`, so `K ≥ κ` gives
`a(s, t) ≤ c_κ(t) - k_g(s) s_κ(t)`. The sine case `f₀ = 0` with the reverse inequality is
`TauCeti.mul_curvatureSine_le_of_hasDerivAt`.

## Main results

* `TauCeti.le_mul_curvatureCosine_add_mul_curvatureSine`: `f ≤ f₀ c_κ + a s_κ`.

## References

* J.-H. Eschenburg, *Comparison theorems in Riemannian geometry*, Lecture Notes, Trento (1994),
  Section 3.
-/

public section

namespace TauCeti

open Set

variable {κ b t : ℝ} {f f' f'' : ℝ → ℝ}

/-- **Sturm comparison** with the model solution of arbitrary initial data. Let `f` have value
`f₀` and derivative `a` at `0`, two derivatives on `[0, b]`, and `f'' + κ f ≤ 0` there. If the model
solution `f₀ c_κ + a s_κ` of `y'' + κ y = 0` with the same initial data is positive on `[0, b]`,
then `f ≤ f₀ c_κ + a s_κ` on `[0, b]`. -/
theorem le_mul_curvatureCosine_add_mul_curvatureSine
    (hh : ∀ r ∈ Icc 0 b, 0 < f 0 * curvatureCosine κ r + f' 0 * curvatureSine κ r)
    (hf' : ∀ r ∈ Icc 0 b, HasDerivWithinAt f (f' r) (Icc 0 b) r)
    (hf'' : ∀ r ∈ Icc 0 b, HasDerivWithinAt f' (f'' r) (Icc 0 b) r)
    (hineq : ∀ r ∈ Ioo 0 b, f'' r + κ * f r ≤ 0) (ht : t ∈ Icc 0 b) :
    f t ≤ f 0 * curvatureCosine κ t + f' 0 * curvatureSine κ t := by
  set h : ℝ → ℝ := fun r ↦ f 0 * curvatureCosine κ r + f' 0 * curvatureSine κ r
  set h' : ℝ → ℝ := fun r ↦ -κ * f 0 * curvatureSine κ r + f' 0 * curvatureCosine κ r
  have hdh (r : ℝ) : HasDerivAt h (h' r) r :=
    (((hasDerivAt_curvatureCosine κ r).const_mul (f 0)).add
      ((hasDerivAt_curvatureSine κ r).const_mul (f' 0))).congr_deriv (by simp only [h']; ring)
  have hdh' (r : ℝ) : HasDerivAt h' (-κ * h r) r :=
    (((hasDerivAt_curvatureSine κ r).const_mul (-κ * f 0)).add
      ((hasDerivAt_curvatureCosine κ r).const_mul (f' 0))).congr_deriv (by simp only [h]; ring)
  have hW (r : ℝ) (hr : r ∈ Icc 0 b) :
      HasDerivWithinAt (fun r ↦ f' r * h r - f r * h' r)
        ((f'' r + κ * f r) * h r) (Icc 0 b) r :=
    (((hf'' r hr).mul (hdh r).hasDerivWithinAt).sub
      ((hf' r hr).mul (hdh' r).hasDerivWithinAt)).congr_deriv (by ring)
  have hWanti : AntitoneOn (fun r ↦ f' r * h r - f r * h' r) (Icc 0 b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 b)
      (fun r hr ↦ (hW r hr).continuousWithinAt)
      (fun r hr ↦ (hW r (interior_subset hr)).mono interior_subset)
      (fun r hr ↦ mul_nonpos_of_nonpos_of_nonneg (hineq r (by simpa only [interior_Icc] using hr))
        (hh r (interior_subset hr)).le)
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hW0 : f' 0 * h 0 - f 0 * h' 0 = 0 := by
    simp only [h, h', curvatureCosine_zero_right, curvatureSine_zero_right]
    ring
  have hWle (r : ℝ) (hr : r ∈ Icc 0 b) : f' r * h r - f r * h' r ≤ 0 :=
    hW0 ▸ hWanti h0 hr hr.1
  have hq (r : ℝ) (hr : r ∈ Icc 0 b) :
      HasDerivWithinAt (fun r ↦ f r / h r) ((f' r * h r - f r * h' r) / h r ^ 2)
        (Icc 0 b) r :=
    (hf' r hr).div (hdh r).hasDerivWithinAt (hh r hr).ne'
  have hqanti : AntitoneOn (fun r ↦ f r / h r) (Icc 0 b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 b)
      (fun r hr ↦ (hq r hr).continuousWithinAt)
      (fun r hr ↦ (hq r (interior_subset hr)).mono interior_subset)
      (fun r hr ↦ div_nonpos_of_nonpos_of_nonneg (hWle r (interior_subset hr)) (sq_nonneg _))
  have hq0 : f 0 / h 0 = 1 := by
    have hpos := hh 0 h0
    simp only [curvatureCosine_zero_right, curvatureSine_zero_right, mul_one, mul_zero,
      add_zero] at hpos
    simp only [h, curvatureCosine_zero_right, curvatureSine_zero_right, mul_one, mul_zero,
      add_zero]
    exact div_self hpos.ne'
  have hle : f t / h t ≤ 1 := hq0 ▸ hqanti h0 ht ht.1
  exact (div_le_one (hh t ht)).mp hle

end TauCeti
