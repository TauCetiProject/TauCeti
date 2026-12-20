/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import TauCeti.RingTheory.Polynomial.Bernstein.Operator
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Algebra.Polynomial

/-!
# Shape preservation by Bernstein polynomials

The Bernstein polynomials `Bₙ f = ∑_{k ≤ n} f(k/n) bₙ,ₖ` (`TauCeti.bernsteinPoly`) inherit the shape
of `f` on `[0, 1]`: if the `k`-th forward differences of `f` with step `1/n` are nonnegative at the
nodes, then the `k`-th derivative of `Bₙ f` is nonnegative on `[0, 1]`. For `k = 1` and `k = 2` this
shows that `Bₙ f` is monotone, respectively convex, on `[0, 1]` when `f` is.

## Main statements

* `TauCeti.eval_iterate_derivative_bernsteinPoly_nonneg`: monotonicity of order `k`, over any
  linearly ordered field.
* `TauCeti.monotoneOn_eval_bernsteinPoly`: `Bₙ f` is monotone on `[0, 1]` when `f` is.
* `TauCeti.strictMonoOn_eval_bernsteinPoly`: for `n ≥ 1`, `Bₙ f` is strictly increasing on `[0, 1]`
  when `f` is.
* `TauCeti.convexOn_eval_bernsteinPoly`: `Bₙ f` is convex on `[0, 1]` when `f` is.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer, 1993,
  Chapter 10, Theorem 3.3, pp. 308-309.
* J. de Villiers, *Mathematics of Approximation*, Mathematics Textbooks for Science and
  Engineering 1, Atlantis Press, 2012, Theorem 3.4.3, p. 66.
-/

public section

open Polynomial Set
open scoped fwdDiff

namespace TauCeti

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Monotonicity of order `k`**: if the `k`-th forward differences of `f` with step `1/n` are
nonnegative at the nodes `ν/n`, `ν ≤ n - k`, then the `k`-th derivative of the Bernstein polynomial
`Bₙ f` is nonnegative on `[0, 1]`. For `k > n` there is no such node, and the derivative is
zero. -/
theorem eval_iterate_derivative_bernsteinPoly_nonneg {n k : ℕ} {f : K → K}
    (hf : ∀ ν, ν + k ≤ n → 0 ≤ Δ_[1 / (n : K)]^[k] f (ν / n)) {x : K} (hx : x ∈ Icc 0 1) :
    0 ≤ (derivative^[k] (bernsteinPoly n f)).eval x := by
  rw [iterate_derivative_bernsteinPoly, eval_smul, eval_finsetSum, smul_eq_mul]
  rcases lt_or_ge n k with hnk | hkn
  · rw [Nat.descFactorial_of_lt hnk, Nat.cast_zero, zero_mul]
  refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun ν hν ↦ ?_)
  rw [eval_mul, eval_C]
  rw [Finset.mem_range] at hν
  exact mul_nonneg (hf ν (by omega)) (bernsteinPolynomial.eval_nonneg _ _ hx.1 hx.2)

/-- The nodes `ν/n`, `ν ≤ n`, lie in `[0, 1]`. -/
private theorem natCast_div_mem_Icc {ν n : ℕ} (h : ν ≤ n) : (ν / n : K) ∈ Icc 0 1 :=
  ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.2 h) (Nat.cast_nonneg n)⟩

end OrderedField

/-- The first forward difference of `f` with step `1/n` at the node `ν/n`. -/
private theorem fwdDiff_iter_one_natCast_div (f : ℝ → ℝ) (n ν : ℕ) :
    Δ_[1 / (n : ℝ)]^[1] f (ν / n) = f ((ν + 1 : ℕ) / n) - f (ν / n) := by
  rw [Function.iterate_one, fwdDiff, Nat.cast_add_one, add_div]

variable {f : ℝ → ℝ}

/-- The Bernstein polynomials of a function that is monotone on `[0, 1]` are monotone on
`[0, 1]`. -/
theorem monotoneOn_eval_bernsteinPoly (hf : MonotoneOn f (Icc 0 1)) (n : ℕ) :
    MonotoneOn (fun x ↦ (bernsteinPoly n f).eval x) (Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (bernsteinPoly n f).continuousOn
    (bernsteinPoly n f).differentiable.differentiableOn fun x hx ↦ ?_
  rw [Polynomial.deriv]
  refine eval_iterate_derivative_bernsteinPoly_nonneg (k := 1) (fun ν hν ↦ ?_) (interior_subset hx)
  rw [fwdDiff_iter_one_natCast_div, sub_nonneg]
  exact hf (natCast_div_mem_Icc (by omega)) (natCast_div_mem_Icc hν) (by gcongr; omega)

/-- For `n ≥ 1`, the Bernstein polynomial `Bₙ f` of a function that is strictly increasing on
`[0, 1]` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_eval_bernsteinPoly (hf : StrictMonoOn f (Icc 0 1)) {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (fun x ↦ (bernsteinPoly n f).eval x) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (bernsteinPoly n f).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hΔ : ∀ ν, ν + 1 ≤ n → 0 < Δ_[1 / (n : ℝ)]^[1] f (ν / n) := fun ν hν ↦ by
    rw [fwdDiff_iter_one_natCast_div, sub_pos]
    exact hf (natCast_div_mem_Icc (by omega)) (natCast_div_mem_Icc hν) (by gcongr; omega)
  -- all terms of the derivative are nonnegative, and the one with `ν = 0` is positive
  have h := iterate_derivative_bernsteinPoly n 1 f
  rw [Function.iterate_one] at h
  rw [Polynomial.deriv, h, Nat.descFactorial_one, eval_smul, eval_finsetSum, smul_eq_mul]
  refine mul_pos hn0 (Finset.sum_pos' (fun ν hν ↦ ?_) ⟨0, by simp, ?_⟩) <;> rw [eval_mul, eval_C]
  · rw [Finset.mem_range] at hν
    exact mul_nonneg (hΔ ν (by omega)).le (bernsteinPolynomial.eval_nonneg _ _ hx.1.le hx.2.le)
  · refine mul_pos (hΔ 0 (by omega)) ?_
    simpa [bernsteinPolynomial] using pow_pos (sub_pos.2 hx.2) (n - 1)

/-- The Bernstein polynomials of a function that is convex on `[0, 1]` are convex on `[0, 1]`. -/
theorem convexOn_eval_bernsteinPoly (hf : ConvexOn ℝ (Icc 0 1) f) (n : ℕ) :
    ConvexOn ℝ (Icc 0 1) fun x ↦ (bernsteinPoly n f).eval x := by
  have hderiv : _root_.deriv (fun x ↦ (bernsteinPoly n f).eval x) =
      fun x ↦ (derivative (bernsteinPoly n f)).eval x := funext fun x ↦ Polynomial.deriv _
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) (bernsteinPoly n f).continuousOn
    (bernsteinPoly n f).differentiable.differentiableOn ?_ fun x hx ↦ ?_
  · rw [hderiv]
    exact (derivative (bernsteinPoly n f)).differentiable.differentiableOn
  rw [Function.iterate_succ_apply, Function.iterate_one, hderiv, Polynomial.deriv]
  refine eval_iterate_derivative_bernsteinPoly_nonneg (k := 2) (fun ν hν ↦ ?_) (interior_subset hx)
  have hn0 : (0 : ℝ) < 1 / n := one_div_pos.2 (by exact_mod_cast (by omega : 0 < n))
  have hnode : (ν / n + 1 / n + 1 / n : ℝ) = (ν + 2 : ℕ) / n := by push_cast; ring
  -- the slopes of `f` over two consecutive steps of length `1/n` increase
  have h := hf.slope_mono_adjacent (natCast_div_mem_Icc (by omega))
    (hnode ▸ natCast_div_mem_Icc hν) (lt_add_of_pos_right (ν / n : ℝ) hn0)
    (lt_add_of_pos_right _ hn0)
  rw [add_sub_cancel_left, add_sub_cancel_left, div_le_div_iff_of_pos_right hn0] at h
  simpa only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, fwdDiff, sub_nonneg]
    using h

end TauCeti
