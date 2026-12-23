/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.FieldSimp
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# The odd harmonics of a Fourier series of an antiperiodic function

Let `f` be antiperiodic with antiperiod `c`, for example `sin` or `cos` with `c = π`, and consider
the series `∑ₘ aₘ f(2cmy)`, which has period `1` in `y`. Shifting `y` by the half period `1/2`
multiplies the `m`-th term by `(-1)ᵐ`. In the difference of the series at `x/2` and at `(x+1)/2`
the even terms therefore cancel and the odd terms double, which gives the series
`∑ₖ a_{2k+1} f((2k+1)cx)` of the odd harmonics.

## Main statements

* `Function.Antiperiodic.hasSum_smul_odd`: `∑ₖ a_{2k+1} f((2k+1)cx) = (s₀ - s₁)/2`, where `s₀` and
  `s₁` are the sums of the full series at `x/2` and at `(x+1)/2`.
-/

public section

/-- **The odd harmonics of a Fourier series.** Let `f` be antiperiodic with antiperiod `c`. If the
series `∑ₘ aₘ f(2cmy)` has the sum `s₀` at `y = x/2` and the sum `s₁` at the point `y = (x+1)/2`
half a period further, then `∑ₖ a_{2k+1} f((2k+1)cx) = (s₀ - s₁)/2`. -/
theorem Function.Antiperiodic.hasSum_smul_odd {K R E : Type*} [Field K] [NeZero (2 : K)]
    [Ring R] [Invertible (2 : R)] [AddCommGroup E] [Module R E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul R E] {f : K → E} {c : K}
    (hf : Function.Antiperiodic f c) {a : ℕ → R} {x : K} {s₀ s₁ : E}
    (h₀ : HasSum (fun m : ℕ ↦ a m • f (2 * c * m * (x / 2))) s₀)
    (h₁ : HasSum (fun m : ℕ ↦ a m • f (2 * c * m * ((x + 1) / 2))) s₁) :
    HasSum (fun k : ℕ ↦ a (2 * k + 1) • f ((2 * k + 1) * c * x)) ((⅟2 : R) • (s₀ - s₁)) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h := HasSum.odd_of_neg_one_pow_sub_one_smul (R := R)
    (a := fun m : ℕ ↦ a m • f (m * c * x)) (h₁.sub h₀ |>.congr_fun fun m ↦ ?_)
  · rw [neg_smul, ← smul_neg, neg_sub] at h
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
  · -- Shifting the argument by half a period multiplies the `m`-th term by `(-1)ᵐ`.
    have hs₁ : 2 * c * m * ((x + 1) / 2) = m * c * x + m • c := by
      rw [nsmul_eq_mul]
      field_simp
    have hs₀ : 2 * c * m * (x / 2) = m * c * x := by field_simp
    rw [hs₁, hs₀, hf.add_nsmul_eq]
    rcases m.even_or_odd with hm | hm <;> simp [hm.neg_one_pow, sub_smul]
