/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import TauCeti.RingTheory.Polynomial.Bernstein.Operator
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import TauCeti.Data.Nat.Cast.Order.Field
import TauCeti.RingTheory.Polynomial.Bernstein.DegreeSucc

/-!
# Bernstein polynomials of convex functions

Let `f` be convex on `[0, 1]`, with values in a linearly ordered field. For `n ≥ 1` its Bernstein
polynomials `Bₙ f` (`TauCeti.bernsteinPoly`) lie above `f` on `[0, 1]` and decrease with `n`:
`f ≤ Bₙ f` and `Bₙ₊₁ f ≤ Bₙ f`. If `f` is strictly convex, both inequalities are strict on
`(0, 1)`. At `0` and `1` all `Bₙ f`, `n ≥ 1`, agree with `f`.

The first inequality is Jensen's inequality for the weights `bₙ,ₖ(x)` at the nodes `k/n`, whose
barycentre is `x`. The second follows from Averbach's formula
(`TauCeti.bernsteinPoly_sub_bernsteinPoly_succ`), since the second divided differences of a convex
function are nonnegative. For `n = 0` both comparisons can fail. For example, if `f(x) = x`, then
`B₀ f = 0` while `B₁ f = f`.

## Main statements

* `ConvexOn.le_eval_bernsteinPoly`, `StrictConvexOn.lt_eval_bernsteinPoly`: `f ≤ Bₙ f` on `[0, 1]`,
  respectively `f < Bₙ f` on `(0, 1)`.
* `ConvexOn.eval_bernsteinPoly_succ_le`, `StrictConvexOn.eval_bernsteinPoly_succ_lt`:
  `Bₙ₊₁ f ≤ Bₙ f` on `[0, 1]`, respectively `Bₙ₊₁ f < Bₙ f` on `(0, 1)`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer, 1993,
  Chapter 10, Theorem 4.1, p. 309, and Corollary 4.2, p. 310.
-/

public section

open Polynomial TauCeti
open Finset hiding Icc Ioo
open Set (Icc Ioo)

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {f : K → K} {n : ℕ} {x : K}

/-! ### Comparison with the function -/

/-- For `n ≥ 1`, the Bernstein polynomial `Bₙ f` of a function that is convex on `[0, 1]` is at
least `f` on `[0, 1]`. -/
theorem ConvexOn.le_eval_bernsteinPoly (hf : ConvexOn K (Icc 0 1) f) (hn : 1 ≤ n)
    (hx : x ∈ Icc 0 1) : f x ≤ (bernsteinPoly n f).eval x := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hn)
  have h := hf.map_sum_le (t := range (n + 1)) (p := fun k ↦ (k : K) / n)
    (fun k _ ↦ bernsteinPolynomial.eval_nonneg n k hx.1 hx.2)
    (by rw [← eval_finsetSum, bernsteinPolynomial.sum, eval_one])
    fun k hk ↦ Nat.cast_div_mem_Icc (mem_range_succ_iff.1 hk)
  rw [sum_eval_bernsteinPolynomial_smul_div hn0] at h
  simpa only [TauCeti.eval_bernsteinPoly, smul_eq_mul, mul_comm] using h

/-- For `n ≥ 1`, the Bernstein polynomial `Bₙ f` of a function that is strictly convex on `[0, 1]`
is greater than `f` on `(0, 1)`. -/
theorem StrictConvexOn.lt_eval_bernsteinPoly (hf : StrictConvexOn K (Icc 0 1) f) (hn : 1 ≤ n)
    (hx : x ∈ Ioo 0 1) : f x < (bernsteinPoly n f).eval x := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hn)
  have h := (hf.map_sum_lt_iff_of_pos (t := range (n + 1)) (p := fun k ↦ (k : K) / n)
    (fun k hk ↦ bernsteinPolynomial.eval_pos (mem_range_succ_iff.1 hk) hx.1 hx.2)
    (by rw [← eval_finsetSum, bernsteinPolynomial.sum, eval_one])
    fun k hk ↦ Nat.cast_div_mem_Icc (mem_range_succ_iff.1 hk)).2
      -- the nodes `0` and `1` differ
      ⟨0, by simp, n, by simp, by simp [hn0]⟩
  rw [sum_eval_bernsteinPolynomial_smul_div hn0] at h
  simpa only [TauCeti.eval_bernsteinPoly, smul_eq_mul, mul_comm] using h

/-! ### Decrease in the degree -/

/-- For `n ≥ 1`, the Bernstein polynomials of a function that is convex on `[0, 1]` satisfy
`Bₙ₊₁ f ≤ Bₙ f` on `[0, 1]`. -/
theorem ConvexOn.eval_bernsteinPoly_succ_le (hf : ConvexOn K (Icc 0 1) f) (hn : 1 ≤ n)
    (hx : x ∈ Icc 0 1) : (bernsteinPoly (n + 1) f).eval x ≤ (bernsteinPoly n f).eval x := by
  rw [← sub_nonneg, eval_bernsteinPoly_sub_eval_succ hn]
  have hx1 : 0 ≤ 1 - x := sub_nonneg.2 hx.2
  have hx0 := hx.1
  refine mul_nonneg (by positivity) (sum_nonneg fun k hk ↦ ?_)
  have hk := mem_range.1 hk
  obtain ⟨h1, h2⟩ := Nat.cast_add_one_div_add_one_mem_Ioo (α := K) hk
  refine mul_nonneg (div_nonneg (sub_nonneg.2 ?_) (sub_nonneg.2 (h1.trans h2).le))
    (bernsteinPolynomial.eval_nonneg _ _ hx.1 hx.2)
  rw [slope_def_field, slope_def_field]
  exact hf.slope_mono_adjacent (Nat.cast_div_mem_Icc hk.le) (Nat.cast_add_one_div_mem_Icc hk) h1 h2

/-- For `n ≥ 1`, the Bernstein polynomials of a function that is strictly convex on `[0, 1]` satisfy
`Bₙ₊₁ f < Bₙ f` on `(0, 1)`. -/
theorem StrictConvexOn.eval_bernsteinPoly_succ_lt (hf : StrictConvexOn K (Icc 0 1) f) (hn : 1 ≤ n)
    (hx : x ∈ Ioo 0 1) : (bernsteinPoly (n + 1) f).eval x < (bernsteinPoly n f).eval x := by
  rw [← sub_pos, eval_bernsteinPoly_sub_eval_succ hn]
  have hx1 : 0 < 1 - x := sub_pos.2 hx.2
  have hx0 := hx.1
  refine mul_pos (by positivity) (sum_pos (fun k hk ↦ ?_) ⟨0, mem_range.2 hn⟩)
  have hk := mem_range.1 hk
  obtain ⟨h1, h2⟩ := Nat.cast_add_one_div_add_one_mem_Ioo (α := K) hk
  refine mul_pos (div_pos (sub_pos.2 ?_) (sub_pos.2 (h1.trans h2)))
    (bernsteinPolynomial.eval_pos (Nat.le_sub_one_of_lt hk) hx.1 hx.2)
  rw [slope_def_field, slope_def_field]
  exact hf.slope_strict_mono_adjacent (Nat.cast_div_mem_Icc hk.le) (Nat.cast_add_one_div_mem_Icc hk)
    h1 h2
