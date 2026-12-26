/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# The odd harmonics of a Fourier series of an antiperiodic function

Let `f` be antiperiodic with antiperiod `c`, for example `sin` or `cos` with `c = π`, and consider
the series `∑ₘ aₘ f(m • y)` of its harmonics. Shifting `y` by `c` multiplies the `m`-th term by
`(-1)ᵐ`. In the difference of the series at `y` and at `y + c` the even terms therefore cancel and
the odd terms double, which gives the series `∑ₖ a_{2k+1} f((2k+1) • y)` of the odd harmonics.
Only the addition of the domain is used, so the domain can be any additive commutative monoid,
for example `ℝ` or an additive circle.

## Main statements

* `Function.Antiperiodic.hasSum_smul_odd`: `∑ₖ a_{2k+1} f((2k+1) • y) = (s₀ - s₁)/2`, where `s₀`
  and `s₁` are the sums of the full series at `y` and at `y + c`.
-/

public section

/-- **The odd harmonics of a Fourier series.** Let `f` be antiperiodic with antiperiod `c`. If the
series `∑ₘ aₘ f(m • y)` has the sum `s₀` at `y` and the sum `s₁` at `y + c`, then
`∑ₖ a_{2k+1} f((2k+1) • y) = (s₀ - s₁)/2`. -/
theorem Function.Antiperiodic.hasSum_smul_odd {K R E : Type*} [AddCommMonoid K]
    [Ring R] [Invertible (2 : R)] [AddCommGroup E] [Module R E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousConstSMul R E] {f : K → E} {c : K}
    (hf : Function.Antiperiodic f c) {a : ℕ → R} {y : K} {s₀ s₁ : E}
    (h₀ : HasSum (fun m : ℕ ↦ a m • f (m • y)) s₀)
    (h₁ : HasSum (fun m : ℕ ↦ a m • f (m • (y + c))) s₁) :
    HasSum (fun k : ℕ ↦ a (2 * k + 1) • f ((2 * k + 1) • y)) ((⅟2 : R) • (s₀ - s₁)) := by
  have h := HasSum.odd_of_neg_one_pow_sub_one_smul (R := R)
    (a := fun m : ℕ ↦ a m • f (m • y)) (h₁.add (h₀.const_smul (-1 : R)) |>.congr_fun fun m ↦ ?_)
  · rwa [neg_one_smul, ← sub_eq_add_neg, neg_smul, ← smul_neg, neg_sub] at h
  · -- Shifting the argument by `c` multiplies the `m`-th term by `(-1)ᵐ`.
    rw [neg_one_smul, ← sub_eq_add_neg, nsmul_add, hf.add_nsmul_eq]
    rcases m.even_or_odd with hm | hm <;> simp [hm.neg_one_pow, sub_smul]
