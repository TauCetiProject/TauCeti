/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Odlyzko tail kernel

The function `r(x) = 2 π² e^{-x} / (x² + π²)²` is the exponentially decaying kernel in the
explicit formulas for the Odlyzko test functions used by Chenevier and Lannes. It is positive.
For `x, t ≥ 0` the factor `e^{-x}` gives `r(x + t) ≤ e^{-t} r(x)`, since the denominator does not
decrease; so `r` is strictly decreasing on `[0, ∞)`. Along an arithmetic progression
`α (b + n)` with `α > 0` and `b ≥ 0` this gives a geometric majorant with ratio `e^{-α} < 1`:
the series converges, and its tail after `N` terms lies in `[0, r(α (b + N)) / (1 - e^{-α})]`.
The kernel is not even: `r(1) < r(-1)`.

## Main definitions

* `TauCeti.Computational.odlyzkoTailKernel`: the kernel `r`.

## Main results

* `TauCeti.Computational.odlyzkoTailKernel_pos`, `TauCeti.Computational.odlyzkoTailKernel_zero`:
  `r` is positive, and `r(0) = 2 / π²`.
* `TauCeti.Computational.odlyzkoTailKernel_add_le`: `r(x + t) ≤ e^{-t} r(x)` for `x, t ≥ 0`.
* `TauCeti.Computational.strictAntiOn_odlyzkoTailKernel`: `r` is strictly decreasing on
  `[0, ∞)`.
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

/-- The Odlyzko tail kernel is positive. -/
theorem odlyzkoTailKernel_pos (x : ℝ) : 0 < odlyzkoTailKernel x := by
  unfold odlyzkoTailKernel
  positivity

/-- The value of the Odlyzko tail kernel at zero. -/
theorem odlyzkoTailKernel_zero : odlyzkoTailKernel 0 = 2 / π ^ 2 := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  simp [odlyzkoTailKernel]
  field_simp

/-- For `x, t ≥ 0`, `odlyzkoTailKernel (x + t) ≤ e^{-t} * odlyzkoTailKernel x`. -/
theorem odlyzkoTailKernel_add_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    odlyzkoTailKernel (x + t) ≤ Real.exp (-t) * odlyzkoTailKernel x := by
  have hd : (x ^ 2 + π ^ 2) ^ 2 ≤ ((x + t) ^ 2 + π ^ 2) ^ 2 := by
    gcongr
    nlinarith
  have hdpos : 0 < (x ^ 2 + π ^ 2) ^ 2 := by positivity
  unfold odlyzkoTailKernel
  rw [show -(x + t) = -t + -x by ring, Real.exp_add]
  have h := div_le_div_of_nonneg_left (show 0 ≤ 2 * π ^ 2 * Real.exp (-x) by positivity)
    hdpos hd
  calc
    _ = Real.exp (-t) * (2 * π ^ 2 * Real.exp (-x) / ((x + t) ^ 2 + π ^ 2) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- The Odlyzko tail kernel is strictly decreasing on the nonnegative reals. -/
theorem strictAntiOn_odlyzkoTailKernel : StrictAntiOn odlyzkoTailKernel (Set.Ici 0) := by
  intro x hx y _hy hxy
  have ht : 0 < y - x := sub_pos.mpr hxy
  have h := odlyzkoTailKernel_add_le hx ht.le
  have he : Real.exp (-(y - x)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp := odlyzkoTailKernel_pos x
  have : odlyzkoTailKernel (x + (y - x)) < odlyzkoTailKernel x := by
    calc
      _ ≤ Real.exp (-(y - x)) * odlyzkoTailKernel x := h
      _ < 1 * odlyzkoTailKernel x := mul_lt_mul_of_pos_right he hp
      _ = _ := one_mul _
  simpa only [add_sub_cancel] using this

/-- For `α > 0`, the samples `odlyzkoTailKernel (α * (b + n))` are summable. -/
theorem summable_odlyzkoTailKernel {α b : ℝ} (hα : 0 < α) :
    Summable fun n : ℕ ↦ odlyzkoTailKernel (α * (b + n)) := by
  have hr : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hg := (summable_geometric_of_lt_one (Real.exp_pos (-α)).le hr).mul_left
    (2 * Real.exp (-α * b) / π ^ 2)
  apply Summable.of_nonneg_of_le (fun n ↦ (odlyzkoTailKernel_pos _).le) _ hg
  intro n
  have hp : 0 < π ^ 2 := by positivity
  have hd' : (π ^ 2) ^ 2 ≤ ((α * (b + n)) ^ 2 + π ^ 2) ^ 2 := by nlinarith
  have he : Real.exp (-(α * (b + n))) = Real.exp (-α * b) * Real.exp (-α) ^ n := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring
  unfold odlyzkoTailKernel
  rw [he]
  have hn : 0 ≤ 2 * π ^ 2 * (Real.exp (-α * b) * Real.exp (-α) ^ n) := by positivity
  have h := div_le_div_of_nonneg_left hn (sq_pos_of_pos hp) hd'
  calc
    _ ≤ (2 * π ^ 2 * (Real.exp (-α * b) * Real.exp (-α) ^ n)) / (π ^ 2) ^ 2 := h
    _ = _ := by field_simp

/-- For `α > 0` and `b ≥ 0`, the tail `∑ n, odlyzkoTailKernel (α * (b + (n + N)))` after `N`
terms lies in `[0, odlyzkoTailKernel (α * (b + N)) / (1 - e^{-α})]`. -/
theorem tsum_odlyzkoTailKernel_mem_Icc {α b : ℝ} (hα : 0 < α) (hb : 0 ≤ b) (N : ℕ) :
    ∑' n : ℕ, odlyzkoTailKernel (α * (b + ↑(n + N))) ∈
      Set.Icc 0 (odlyzkoTailKernel (α * (b + N)) / (1 - Real.exp (-α))) := by
  refine ⟨tsum_nonneg fun n ↦ (odlyzkoTailKernel_pos _).le, ?_⟩
  have hr : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hg := (summable_geometric_of_lt_one (Real.exp_pos (-α)).le hr).mul_left
    (odlyzkoTailKernel (α * (b + N)))
  have hs : Summable (fun n : ℕ ↦ odlyzkoTailKernel (α * (b + ↑(n + N)))) :=
    (summable_nat_add_iff N).2 (summable_odlyzkoTailKernel hα)
  have hpoint (n : ℕ) : odlyzkoTailKernel (α * (b + ↑(n + N))) ≤
      odlyzkoTailKernel (α * (b + N)) * Real.exp (-α) ^ n := by
    have h := odlyzkoTailKernel_add_le (x := α * (b + N)) (t := α * n)
      (by positivity) (by positivity)
    have he : Real.exp (-(α * n)) = Real.exp (-α) ^ n := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    rw [he] at h
    have heq : α * (b + ↑(n + N)) = α * (b + N) + α * n := by
      push_cast
      ring
    rw [heq]
    simpa [mul_comm] using h
  calc
    _ ≤ ∑' n : ℕ, odlyzkoTailKernel (α * (b + N)) * Real.exp (-α) ^ n :=
      Summable.tsum_le_tsum hpoint hs hg
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr, div_eq_mul_inv]

example : odlyzkoTailKernel 0 = 2 / π ^ 2 := odlyzkoTailKernel_zero

example : odlyzkoTailKernel 1 < odlyzkoTailKernel 0 := by
  exact strictAntiOn_odlyzkoTailKernel (by simp) (by simp) (by norm_num)

example : odlyzkoTailKernel 1 < odlyzkoTailKernel (-1) := by
  simp only [odlyzkoTailKernel, neg_neg, neg_one_sq, one_pow]
  gcongr
  norm_num

end TauCeti.Computational
