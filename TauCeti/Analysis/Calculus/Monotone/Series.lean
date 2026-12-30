/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Calculus.Monotone.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Termwise differentiation of series of monotone functions

Fubini's theorem on termwise differentiation: if a family of monotone functions is summable at every
point, then at almost every point its sum is differentiable and the derivative of the sum is the sum
of the derivatives. Nothing is assumed about the convergence of the series of derivatives, which is
part of the conclusion.

## Main results

* `TauCeti.ae_hasDerivAt_tsum_of_monotoneOn_Icc`: the theorem on an interval `[a, b]`, where
  summability is only needed at the two endpoints, since it extends to `[a, b]` by
  `TauCeti.summable_of_monotoneOn_Icc`.
* `TauCeti.ae_hasDerivAt_tsum_of_monotone`: the theorem on the real line.

Convergence always means `Summable`, that is unconditional convergence, which for real series is
absolute convergence. Convergence of the partial sums of a sequence of functions in a given order is
not enough for the hypotheses below.

The index type is arbitrary. This is no real gain in generality over a sequence: when the family is
summable at `a` and at `b`, all but countably many of the functions vanish on `[a, b]`.

## Implementation notes

For a finite set `s` of indices the remainder `x ↦ ∑' i, f i x - ∑ i ∈ s, f i x` is monotone. Where
all the functions are differentiable this bounds the finite sums of the derivatives `(f i)' x` by
the derivative of the sum, hence gives their summability, and it bounds the defect
`(∑' i, f i)' x - ∑' i, (f i)' x ≥ 0` by the derivative of every remainder. The integral over
`[a, b]` of the derivative of a monotone function is at most its increment, and the increments of
the remainders tend to `0`, so the defect vanishes almost everywhere.

## References

* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., AMS Graduate Studies in Mathematics 181
  (2017), Theorem 1.34, p. 23.
* E. Hewitt and K. Stromberg, *Real and Abstract Analysis*, Springer, 1965, (17.18), p. 267.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {ι : Type*} {f : ι → ℝ → ℝ} {a b : ℝ}

/-- At almost every point of `(a, b)` all the functions of a family monotone on `[a, b]` and
summable at `a` and `b` are differentiable. -/
private theorem ae_forall_differentiableAt (hf : ∀ i, MonotoneOn (f i) (Icc a b))
    (ha : Summable fun i ↦ f i a) (hb : Summable fun i ↦ f i b) :
    ∀ᵐ x, x ∈ Ioo a b → ∀ i, DifferentiableAt ℝ (f i) x := by
  -- All but countably many of the functions vanish at `a` and at `b`, hence on `[a, b]`.
  have hT : (Function.support (f · a) ∪ Function.support (f · b)).Countable :=
    ha.countable_support.union hb.countable_support
  filter_upwards [(ae_ball_iff hT).2 fun i _ ↦
    interior_Icc (a := a) ▸ (hf i).ae_differentiableAt_of_mem_interior]
    with x hx hxab i
  by_cases hi : i ∈ Function.support (f · a) ∪ Function.support (f · b)
  · exact hx i hi hxab
  simp only [mem_union, Function.mem_support, not_or, not_not] at hi
  have hab : a ≤ b := hxab.1.le.trans hxab.2.le
  have h0 : f i =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hxab] with y hy
    have hy := Ioo_subset_Icc_self hy
    exact le_antisymm ((hf i hy (right_mem_Icc.2 hab) hy.2).trans_eq hi.2)
      (hi.1.symm.trans_le (hf i (left_mem_Icc.2 hab) hy hy.1))
  exact h0.differentiableAt_iff.2 (differentiableAt_const 0)

/-- **Fubini's theorem on termwise differentiation**, on an interval. If the functions `f i` are
monotone on `[a, b]` and the family `f i` is summable at `a` and at `b`, then at almost every point
`x` of `(a, b)` the family of the derivatives is summable and its sum is the derivative of
`fun y ↦ ∑' i, f i y` at `x`. -/
theorem ae_hasDerivAt_tsum_of_monotoneOn_Icc (hf : ∀ i, MonotoneOn (f i) (Icc a b))
    (ha : Summable fun i ↦ f i a) (hb : Summable fun i ↦ f i b) :
    ∀ᵐ x, x ∈ Ioo a b → Summable (fun i ↦ deriv (f i) x) ∧
      HasDerivAt (fun y ↦ ∑' i, f i y) (∑' i, deriv (f i) x) x := by
  have hmono := monotoneOn_tsum_sub_sum hf ha hb
  -- The increments of the remainders over `[a, b]` tend to `0`.
  have hinc (ε : ℝ) (hε : 0 < ε) : ∃ s : Finset ι,
      (∑' i, f i b - ∑ i ∈ s, f i b) - (∑' i, f i a - ∑ i ∈ s, f i a) < ε := by
    have h := (tendsto_const_nhds (x := ∑' i, f i b)).sub hb.hasSum |>.sub <|
      (tendsto_const_nhds (x := ∑' i, f i a)).sub ha.hasSum
    rw [sub_self, sub_self, sub_self] at h
    exact (h.eventually_lt_const hε).exists
  have hsum : MonotoneOn (fun x ↦ ∑' i, f i x) (Icc a b) := by simpa using hmono ∅
  filter_upwards [ae_forall_differentiableAt hf ha hb,
    interior_Icc (a := a) ▸ hsum.ae_differentiableAt_of_mem_interior,
    ae_nonpos_of_forall_le_deriv hmono hinc] with x hdf hdF hle hx
  specialize hdf hx
  specialize hdF hx
  have hnonneg {g : ℝ → ℝ} (hg : MonotoneOn g (Icc a b)) : 0 ≤ deriv g x := by
    rw [← derivWithin_of_isOpen isOpen_Ioo hx]
    exact (hg.mono Ioo_subset_Icc_self).derivWithin_nonneg
  have hderiv (s : Finset ι) : deriv (fun y ↦ ∑' i, f i y - ∑ i ∈ s, f i y) x =
      deriv (fun y ↦ ∑' i, f i y) x - ∑ i ∈ s, deriv (f i) x :=
    (hdF.hasDerivAt.fun_sub (.fun_sum fun i _ ↦ (hdf i).hasDerivAt)).deriv
  have hbound (s : Finset ι) : ∑ i ∈ s, deriv (f i) x ≤ deriv (fun y ↦ ∑' i, f i y) x :=
    sub_nonneg.1 <| hderiv s ▸ hnonneg (hmono s)
  have hs : Summable fun i ↦ deriv (f i) x :=
    summable_of_sum_le (fun i ↦ hnonneg (hf i)) hbound
  refine ⟨hs, ?_⟩
  -- The defect is at most the derivative of every remainder.
  have hdefect := hle hx (deriv (fun y ↦ ∑' i, f i y) x - ∑' i, deriv (f i) x) fun s ↦
    (sub_le_sub_left (hs.sum_le_tsum s fun i _ ↦ hnonneg (hf i)) _).trans_eq (hderiv s).symm
  rw [le_antisymm (hs.tsum_le_of_sum_le hbound) (sub_nonpos.1 hdefect)]
  exact hdF.hasDerivAt

/-- **Fubini's theorem on termwise differentiation.** If the functions `f i` are monotone and the
family `f i x` is summable at every `x`, then at almost every `x` the family of the derivatives is
summable and its sum is the derivative of `fun y ↦ ∑' i, f i y` at `x`. -/
theorem ae_hasDerivAt_tsum_of_monotone (hf : ∀ i, Monotone (f i))
    (hs : ∀ x, Summable fun i ↦ f i x) :
    ∀ᵐ x, Summable (fun i ↦ deriv (f i) x) ∧
      HasDerivAt (fun y ↦ ∑' i, f i y) (∑' i, deriv (f i) x) x := by
  have h (n : ℕ) := ae_hasDerivAt_tsum_of_monotoneOn_Icc (a := -n) (b := n)
    (fun i ↦ (hf i).monotoneOn _) (hs _) (hs _)
  filter_upwards [ae_all_iff.2 h] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  exact hx n (abs_lt.1 hn)

end TauCeti
