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
`f ≤ Bₙ₊₁ f ≤ Bₙ f`. If `f` is strictly convex, both inequalities are strict on `(0, 1)`; at `0` and
`1` all `Bₙ f`, `n ≥ 1`, agree with `f`.

The first inequality is Jensen's inequality for the weights `bₙ,ₖ(x)` at the nodes `k/n`, whose
barycentre is `x`. The second follows from Averbach's formula
(`TauCeti.bernsteinPoly_sub_bernsteinPoly_succ`), since the second divided differences of a convex
function are nonnegative. For `n = 0` they fail, as `B₀ f` is the constant `f 0`.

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

/-- The barycentre of the nodes `k/n` with the weights `bₙ,ₖ(x)` is `x`. -/
private theorem sum_eval_bernsteinPolynomial_smul_div (hn : 1 ≤ n) (x : K) :
    ∑ k ∈ range (n + 1), (bernsteinPolynomial K n k).eval x • ((k : K) / n) = x := by
  have h := TauCeti.eval_bernsteinPoly n (fun t : K ↦ t) x
  rw [bernsteinPoly_id (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hn)), eval_X] at h
  simpa only [smul_eq_mul, mul_comm] using h.symm

/-- For `n ≥ 1`, the Bernstein polynomial `Bₙ f` of a function that is convex on `[0, 1]` is at
least `f` on `[0, 1]`. -/
theorem ConvexOn.le_eval_bernsteinPoly (hf : ConvexOn K (Icc 0 1) f) (hn : 1 ≤ n)
    (hx : x ∈ Icc 0 1) : f x ≤ (bernsteinPoly n f).eval x := by
  have h := hf.map_sum_le (t := range (n + 1)) (p := fun k ↦ (k : K) / n)
    (fun k _ ↦ bernsteinPolynomial.eval_nonneg n k hx.1 hx.2)
    (by rw [← eval_finsetSum, bernsteinPolynomial.sum, eval_one])
    fun k hk ↦ Nat.cast_div_mem_Icc (mem_range_succ_iff.1 hk)
  rw [sum_eval_bernsteinPolynomial_smul_div hn] at h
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
  rw [sum_eval_bernsteinPolynomial_smul_div hn] at h
  simpa only [TauCeti.eval_bernsteinPoly, smul_eq_mul, mul_comm] using h

/-! ### Decrease in the degree -/

/-- Averbach's formula at a point, with the second divided differences written as quotients. -/
private theorem eval_bernsteinPoly_sub_eval_succ (hn : 1 ≤ n) (f : K → K) (x : K) :
    (bernsteinPoly n f).eval x - (bernsteinPoly (n + 1) f).eval x =
      1 / ((n : K) * (n + 1)) * x * (1 - x) *
        ∑ k ∈ range n,
          (slope f ((k + 1) / (n + 1)) ((k + 1) / n) - slope f (k / n) ((k + 1) / (n + 1))) /
            ((k + 1) / n - k / n) * (bernsteinPolynomial K (n - 1) k).eval x := by
  rw [← eval_sub, bernsteinPoly_sub_bernsteinPoly_succ hn]
  simp only [eval_mul, eval_finsetSum, eval_C, eval_X, eval_sub, eval_one]

/-- The nodes of Averbach's formula: `k/n < (k + 1)/(n + 1) < (k + 1)/n` for `k < n`. -/
private theorem averbach_node_lt {k : ℕ} (hk : k < n) :
    (k / n : K) < (k + 1) / (n + 1) ∧ ((k + 1) / (n + 1) : K) < (k + 1) / n := by
  have hn : (0 : K) < n := Nat.cast_pos.2 (Nat.zero_lt_of_lt hk)
  have hk' : (k : K) < n := Nat.cast_lt.2 hk
  refine ⟨?_, by gcongr; exact lt_add_one _⟩
  rw [div_lt_div_iff₀ hn (by positivity)]
  linarith

/-- For `n ≥ 1`, the Bernstein polynomials of a function that is convex on `[0, 1]` satisfy
`Bₙ₊₁ f ≤ Bₙ f` on `[0, 1]`. -/
theorem ConvexOn.eval_bernsteinPoly_succ_le (hf : ConvexOn K (Icc 0 1) f) (hn : 1 ≤ n)
    (hx : x ∈ Icc 0 1) : (bernsteinPoly (n + 1) f).eval x ≤ (bernsteinPoly n f).eval x := by
  rw [← sub_nonneg, eval_bernsteinPoly_sub_eval_succ hn]
  have hx1 : 0 ≤ 1 - x := sub_nonneg.2 hx.2
  have hx0 := hx.1
  refine mul_nonneg (by positivity) (sum_nonneg fun k hk ↦ ?_)
  have hk := mem_range.1 hk
  obtain ⟨h1, h2⟩ := averbach_node_lt (K := K) hk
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
  obtain ⟨h1, h2⟩ := averbach_node_lt (K := K) hk
  refine mul_pos (div_pos (sub_pos.2 ?_) (sub_pos.2 (h1.trans h2)))
    (bernsteinPolynomial.eval_pos (Nat.le_sub_one_of_lt hk) hx.1 hx.2)
  rw [slope_def_field, slope_def_field]
  exact hf.slope_strict_mono_adjacent (Nat.cast_div_mem_Icc hk.le) (Nat.cast_add_one_div_mem_Icc hk)
    h1 h2
