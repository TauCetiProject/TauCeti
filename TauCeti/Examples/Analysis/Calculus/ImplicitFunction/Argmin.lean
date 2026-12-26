/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Strong.Basic
public import TauCeti.Analysis.SpecialFunctions.Pow.CubeRoot
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.Gradient.LocalExtr

/-!
# Examples: a strictly convex inner problem with a nondifferentiable minimizer

The derivative of the minimizer `w l` of a parametrized inner problem `v ↦ g (l, v)` is
`-(∂²_ww g)⁻¹ ∘ ∂²_lw g` when every slice is `μ`-strongly convex with `μ > 0` and `g` is `C²`
(Ghadimi and Wang, Lemma 2.1). These examples show that strong convexity cannot be weakened to
strict convexity, nor the invertibility of the weight Hessian dropped, for the quartic family

`g (l, v) = v ^ 4 / 4 - l * v` on `ℝ × ℝ`.

* `g` is `C²`, and every slice `g (l, ·)` is strictly convex but strongly convex with no
  positive modulus.
* Every slice has a unique minimizer, the real cube root `TauCeti.cubeRoot l`: a point `v`
  minimizes `g (l, ·)` exactly when `v ^ 3 = l`.
* For every map of minimizers `w` the difference quotients at `0` along `l = (1 / 8) ^ k` are
  `w l / l = 4 ^ k`, which are unbounded; `w` is not differentiable at `0` (so its `fderiv` at
  `0` is the junk value `0`), and the second derivative of the slice `g (0, ·)` vanishes at the
  minimizer `0`.

## References

* S. Ghadimi and M. Wang, *Approximation methods for bilevel programming*, arXiv:1802.02246,
  2018, Lemma 2.1.
-/

public section

open Set

namespace TauCeti.Examples.QuarticArgmin

/-- The slice `v ↦ v ^ 4 / 4 - l * v` of the quartic family. -/
local notation "q" l:max => fun v : ℝ ↦ v ^ 4 / 4 - l * v

/-- The slice of the quartic family has derivative `v ^ 3 - l`. -/
theorem hasDerivAt_quartic (l v : ℝ) : HasDerivAt (q l) (v ^ 3 - l) v := by
  convert ((hasDerivAt_pow 4 v).div_const 4).fun_sub ((hasDerivAt_id' v).const_mul l) using 1
  norm_num

/-- The derivative of the slice of the quartic family is `v ↦ v ^ 3 - l`. -/
theorem deriv_quartic (l : ℝ) : deriv (q l) = fun v ↦ v ^ 3 - l :=
  funext fun v ↦ (hasDerivAt_quartic l v).deriv

/-- Every slice of the quartic family is strictly convex. -/
theorem strictConvexOn_quartic (l : ℝ) : StrictConvexOn ℝ univ (q l) := by
  refine StrictMono.strictConvexOn_univ_of_deriv (by fun_prop) ?_
  rw [deriv_quartic]
  simpa only [sub_eq_add_neg] using (Odd.strictMono_pow (R := ℝ) (by decide)).add_const (-l)

/-- A point minimizes the slice of the quartic family exactly when it is a cube root of `l`. -/
theorem isMinOn_quartic_iff {l v : ℝ} : IsMinOn (q l) univ v ↔ v ^ 3 = l := by
  rw [← (strictConvexOn_quartic l).convexOn.gradient_eq_zero_iff_isMinOn Filter.univ_mem
    (hasDerivAt_quartic l v).differentiableAt, gradient_eq_deriv', deriv_quartic, sub_eq_zero]

/-- The only map of minimizers of the quartic family is the real cube root. -/
theorem eq_cubeRoot_of_isMinOn_quartic {w : ℝ → ℝ} (hw : ∀ l, IsMinOn (q l) univ (w l)) :
    w = cubeRoot :=
  funext fun l ↦ (cubeRoot_eq_iff.2 (isMinOn_quartic_iff.1 (hw l))).symm

/-! ### Smoothness and convexity -/

/-- The quartic family is `C²`, as the derivative formula for minimizers requires. -/
example : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ p.2 ^ 4 / 4 - p.1 * p.2 := by
  fun_prop

/-- No slice of the quartic family is strongly convex with a positive modulus: the strong convexity
inequality between `-√μ` and `√μ`, with weights `1 / 2`, would give `0 ≤ -μ ^ 2 / 4`. -/
example (l : ℝ) {μ : ℝ} (hμ : 0 < μ) : ¬StrongConvexOn univ μ (q l) := by
  intro h
  set t := √μ
  have ht : t ^ 2 = μ := Real.sq_sqrt hμ.le
  have := h.2 (mem_univ (-t)) (mem_univ t) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.norm_eq_abs] at this
  have habs : |-t - t| ^ 2 = 4 * μ := by rw [sq_abs]; nlinarith
  have h4 : t ^ 4 = μ ^ 2 := by rw [← ht]; ring
  nlinarith [habs, h4]

/-! ### The minimizers -/

/-- Every slice of the quartic family has a unique minimizer. -/
example (l : ℝ) : ∃! v : ℝ, IsMinOn (q l) univ v :=
  ⟨cubeRoot l, isMinOn_quartic_iff.2 (pow_three_cubeRoot l), fun _ hu ↦
    (cubeRoot_eq_iff.2 (isMinOn_quartic_iff.1 hu)).symm⟩

/-- For a map of minimizers `w` of the quartic family, the difference quotients at `0` along
`l = (1 / 8) ^ k` are `4 ^ k`; for `k = 1, 2, 3` they are `4, 16, 64`. -/
example (w : ℝ → ℝ) (hw : ∀ l, IsMinOn (q l) univ (w l)) (k : ℕ) :
    (w ((1 / 8) ^ k) - w 0) / ((1 / 8) ^ k - 0) = 4 ^ k := by
  have h8 : ((1 / 2 : ℝ) ^ k) ^ 3 = (1 / 8) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [eq_cubeRoot_of_isMinOn_quartic hw, cubeRoot_zero, cubeRoot_eq_iff.2 h8, sub_zero, sub_zero,
    div_eq_iff (by positivity), ← mul_pow]
  norm_num

/-- A map of minimizers of the quartic family is not differentiable at `0`, because it is the real
cube root. -/
theorem not_differentiableAt_of_isMinOn_quartic (w : ℝ → ℝ) (hw : ∀ l, IsMinOn (q l) univ (w l)) :
    ¬DifferentiableAt ℝ w 0 :=
  eq_cubeRoot_of_isMinOn_quartic hw ▸ not_differentiableAt_cubeRoot_zero

/-- The derivative of a map of minimizers of the quartic family at `0` is the junk value `0`. -/
example (w : ℝ → ℝ) (hw : ∀ l, IsMinOn (q l) univ (w l)) : fderiv ℝ w 0 = 0 :=
  fderiv_zero_of_not_differentiableAt (not_differentiableAt_of_isMinOn_quartic w hw)

/-- The second derivative of the slice `g (0, ·) = v ↦ v ^ 4 / 4` vanishes at its minimizer `0`, so
the weight Hessian is not invertible there. -/
example : deriv (deriv (q 0)) 0 = 0 := by
  rw [deriv_quartic]
  simp

end TauCeti.Examples.QuarticArgmin
