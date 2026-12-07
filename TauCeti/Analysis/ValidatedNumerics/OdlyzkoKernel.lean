/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Odlyzko tail kernel

The function `r(x) = 2 π² e^{-x} / (x² + π²)²` is the exponentially decaying kernel in the
explicit formulas for the Odlyzko test functions used by Chenevier and Lannes. It is positive,
and strictly decreasing on all of `ℝ`: its derivative is
`-2 π² e^{-x} ((x + 2)² + π² - 4) / (x² + π²)³`, which is negative because `π² > 4`. For
`x, t ≥ 0` the factor `e^{-x}` gives `r(x + t) ≤ e^{-t} r(x)`, since the denominator does not
decrease. Along an arithmetic progression
`α (b + n)` with `α > 0` and `b ≥ 0` this gives a geometric majorant with ratio `e^{-α} < 1`:
the series converges, and its tail after `N` terms lies in `[0, r(α (b + N)) / (1 - e^{-α})]`.
The kernel is not even: `r(1) < r(-1)`.

## Main definitions

* `TauCeti.Computational.odlyzkoTailKernel`: the kernel `r`.

## Main results

* `TauCeti.Computational.odlyzkoTailKernel_pos`, `TauCeti.Computational.odlyzkoTailKernel_zero`:
  `r` is positive, and `r(0) = 2 / π²`.
* `TauCeti.Computational.odlyzkoTailKernel_add_le`: `r(x + t) ≤ e^{-t} r(x)` for `x, t ≥ 0`.
* `TauCeti.Computational.hasDerivAt_odlyzkoTailKernel`,
  `TauCeti.Computational.deriv_odlyzkoTailKernel`: the derivative of `r`.
* `TauCeti.Computational.strictAnti_odlyzkoTailKernel`,
  `TauCeti.Computational.strictAntiOn_odlyzkoTailKernel`: `r` is strictly decreasing on `ℝ`, and
  so on `[0, ∞)`.
* `TauCeti.Computational.summable_odlyzkoTailKernel`: `∑ r(α (b + n))` converges for `α > 0`.
* `TauCeti.Computational.tsum_odlyzkoTailKernel_mem_Icc`: the geometric bound on its tails.

The file ends with computed checks: `r(0) = 2 / π²`, `r(1) < r(0)` and `r(1) < r(-1)`.

## References

* G. Chenevier and J. Lannes, *Formes automorphes et voisins de Kneser des réseaux de Niemeier*,
  arXiv:1409.7616, §3.16, Proposition 3.17 and the numerical comments (3), pp. 304–307.
-/

public section

open Real

namespace TauCeti.Computational

/-- The Odlyzko tail kernel `2 π² e^{-x} / (x² + π²)²`. -/
noncomputable def odlyzkoTailKernel (x : ℝ) : ℝ := 2 * π ^ 2 * Real.exp (-x) / (x ^ 2 + π ^ 2) ^ 2

theorem odlyzkoTailKernel_def (x : ℝ) :
    odlyzkoTailKernel x = 2 * π ^ 2 * Real.exp (-x) / (x ^ 2 + π ^ 2) ^ 2 :=
  (rfl)

/-- The Odlyzko tail kernel is positive. -/
theorem odlyzkoTailKernel_pos (x : ℝ) : 0 < odlyzkoTailKernel x := by
  rw [odlyzkoTailKernel_def]
  positivity

/-- The value of the Odlyzko tail kernel at zero. -/
@[simp]
theorem odlyzkoTailKernel_zero : odlyzkoTailKernel 0 = 2 / π ^ 2 := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  simp [odlyzkoTailKernel_def]
  field_simp

/-- For `x, t ≥ 0`, `odlyzkoTailKernel (x + t) ≤ e^{-t} * odlyzkoTailKernel x`. -/
theorem odlyzkoTailKernel_add_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    odlyzkoTailKernel (x + t) ≤ Real.exp (-t) * odlyzkoTailKernel x := by
  have hd : (x ^ 2 + π ^ 2) ^ 2 ≤ ((x + t) ^ 2 + π ^ 2) ^ 2 := by
    gcongr
    nlinarith
  have hdpos : 0 < (x ^ 2 + π ^ 2) ^ 2 := by positivity
  simp only [odlyzkoTailKernel_def]
  rw [show -(x + t) = -t + -x by ring, Real.exp_add]
  have h := div_le_div_of_nonneg_left (show 0 ≤ 2 * π ^ 2 * Real.exp (-x) by positivity)
    hdpos hd
  calc
    _ = Real.exp (-t) * (2 * π ^ 2 * Real.exp (-x) / ((x + t) ^ 2 + π ^ 2) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- The derivative of the Odlyzko tail kernel. -/
theorem hasDerivAt_odlyzkoTailKernel (x : ℝ) :
    HasDerivAt odlyzkoTailKernel
      (-(2 * π ^ 2 * Real.exp (-x) * ((x + 2) ^ 2 + (π ^ 2 - 4)) / (x ^ 2 + π ^ 2) ^ 3)) x := by
  have hq : x ^ 2 + π ^ 2 ≠ 0 := by positivity
  have h := HasDerivAt.div (((hasDerivAt_neg x).exp).const_mul (2 * π ^ 2))
    ((HasDerivAt.add_const (π ^ 2) (hasDerivAt_pow 2 x)).pow 2)
    (by simp only [Pi.pow_apply]; exact pow_ne_zero 2 hq)
  rw [show odlyzkoTailKernel = _ from funext odlyzkoTailKernel_def]
  convert h using 1
  simp only [Pi.pow_apply]
  norm_num
  field_simp
  ring

/-- The derivative of the Odlyzko tail kernel, as a rewrite rule. -/
theorem deriv_odlyzkoTailKernel (x : ℝ) :
    deriv odlyzkoTailKernel x =
      -(2 * π ^ 2 * Real.exp (-x) * ((x + 2) ^ 2 + (π ^ 2 - 4)) / (x ^ 2 + π ^ 2) ^ 3) :=
  (hasDerivAt_odlyzkoTailKernel x).deriv

/-- The Odlyzko tail kernel is strictly decreasing. -/
theorem strictAnti_odlyzkoTailKernel : StrictAnti odlyzkoTailKernel := by
  refine strictAnti_of_deriv_neg fun x ↦ ?_
  rw [deriv_odlyzkoTailKernel, neg_lt_zero]
  have h4 : 0 < (x + 2) ^ 2 + (π ^ 2 - 4) := by nlinarith [Real.pi_gt_three, sq_nonneg (x + 2)]
  exact div_pos (mul_pos (by positivity) h4) (by positivity)

/-- The Odlyzko tail kernel is strictly decreasing on the nonnegative reals. -/
theorem strictAntiOn_odlyzkoTailKernel : StrictAntiOn odlyzkoTailKernel (Set.Ici 0) :=
  strictAnti_odlyzkoTailKernel.strictAntiOn _

/-- For `α > 0`, the samples `odlyzkoTailKernel (α * (b + n))` are summable. -/
theorem summable_odlyzkoTailKernel {α b : ℝ} (hα : 0 < α) :
    Summable fun n : ℕ ↦ odlyzkoTailKernel (α * (b + n)) := by
  have hg := (summable_geometric_of_lt_one (Real.exp_pos (-α)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))).mul_left (2 * Real.exp (-α * b) / π ^ 2)
  apply Summable.of_nonneg_of_le (fun n ↦ (odlyzkoTailKernel_pos _).le) _ hg
  intro n
  have hp : 0 < π ^ 2 := by positivity
  have hd' : (π ^ 2) ^ 2 ≤ ((α * (b + n)) ^ 2 + π ^ 2) ^ 2 := by nlinarith
  have he : Real.exp (-(α * (b + n))) = Real.exp (-α * b) * Real.exp (-α) ^ n := by
    rw [show -(α * (b + n)) = -α * b + n * -α by ring, Real.exp_add, Real.exp_natCast_mul]
  rw [odlyzkoTailKernel_def, he]
  have hn : 0 ≤ 2 * π ^ 2 * (Real.exp (-α * b) * Real.exp (-α) ^ n) := by positivity
  have h := div_le_div_of_nonneg_left hn (sq_pos_of_pos hp) hd'
  calc
    _ ≤ (2 * π ^ 2 * (Real.exp (-α * b) * Real.exp (-α) ^ n)) / (π ^ 2) ^ 2 := h
    _ = _ := by field_simp

/-- For `α > 0` and `b ≥ 0`, the tail `∑ n, odlyzkoTailKernel (α * (b + (n + N)))` after `N`
terms lies in `[0, odlyzkoTailKernel (α * (b + N)) / (1 - e^{-α})]`. -/
theorem tsum_odlyzkoTailKernel_mem_Icc {α b : ℝ} (hα : 0 < α) (hb : 0 ≤ b) (N : ℕ) :
    ∑' n : ℕ, odlyzkoTailKernel (α * (b + ((n : ℝ) + N))) ∈
      Set.Icc 0 (odlyzkoTailKernel (α * (b + N)) / (1 - Real.exp (-α))) := by
  refine ⟨tsum_nonneg fun n ↦ (odlyzkoTailKernel_pos _).le, ?_⟩
  have hr : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hg := (summable_geometric_of_lt_one (Real.exp_pos (-α)).le hr).mul_left
    (odlyzkoTailKernel (α * (b + N)))
  have hs : Summable (fun n : ℕ ↦ odlyzkoTailKernel (α * (b + ((n : ℝ) + N)))) :=
    ((summable_nat_add_iff N).2 (summable_odlyzkoTailKernel hα)).congr fun n ↦ by
      rw [Nat.cast_add]
  have hpoint (n : ℕ) : odlyzkoTailKernel (α * (b + ((n : ℝ) + N))) ≤
      odlyzkoTailKernel (α * (b + N)) * Real.exp (-α) ^ n := by
    have h := odlyzkoTailKernel_add_le (x := α * (b + N)) (t := α * n)
      (by positivity) (by positivity)
    rw [show -(α * n) = n * -α by ring, Real.exp_natCast_mul] at h
    rw [show α * (b + ((n : ℝ) + N)) = α * (b + N) + α * n by ring]
    exact h.trans_eq (mul_comm _ _)
  calc
    _ ≤ ∑' n : ℕ, odlyzkoTailKernel (α * (b + N)) * Real.exp (-α) ^ n :=
      Summable.tsum_le_tsum hpoint hs hg
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr, div_eq_mul_inv]

example : odlyzkoTailKernel 0 = 2 / π ^ 2 := odlyzkoTailKernel_zero

example : odlyzkoTailKernel 1 < odlyzkoTailKernel 0 := by
  exact strictAntiOn_odlyzkoTailKernel (by simp) (by simp) (by norm_num)

example : odlyzkoTailKernel 1 < odlyzkoTailKernel (-1) :=
  strictAnti_odlyzkoTailKernel (by norm_num)

end TauCeti.Computational
