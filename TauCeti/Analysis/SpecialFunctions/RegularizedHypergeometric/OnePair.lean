/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Analytic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# The regularized `₁F₂(1; b₁, b₂; x)` as a function of its parameters

The regularized hypergeometric function
`𝐅₁₂(b₁, b₂; x) = Complex.regularizedHGFun {1} {b₁, b₂} x = ∑ₙ xⁿ / (Γ(b₁ + n) Γ(b₂ + n))`
underlies the Struve and Lommel functions. Because `1 / Γ` is entire, every term of the series is
entire in `(b₁, b₂, x)`, and the series converges locally uniformly in all three variables, so
`𝐅₁₂(b₁, b₂; x)` is jointly analytic in its parameters and its argument. When a lower parameter
is `1 − n` with `n ∈ ℕ`, the first `n` coefficients vanish and the series reduces to a `₀F₁`.

## Main results

* `Complex.analyticAt_uncurry_regularizedHGFun_one_pair`, `AnalyticAt.regularizedHGFun_one_pair`:
  `𝐅₁₂(b₁, b₂; x)` is jointly analytic in `(b₁, b₂, x) ∈ ℂ × ℂ × ℂ`, and so is its composition
  with analytic maps.
* `Complex.regularizedHGFun_one_pair_one_sub_natCast`: `𝐅₁₂(1 − n, c; x) = xⁿ ₀F₁(; c + n; x)`.

The joint analyticity is the case `p = 1`, `q = 2` of
`Complex.analyticOnNhd_uncurry_regularizedHGFun`; the reduction is adapted from
B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file `DLMF/Struve/Lommel.lean`
(`differentiable_regularized1F2_params`, `regularized1F2_one_neg_nat`).
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology

namespace Complex

/-- `𝐅₁₂(b₁, b₂; x) = Complex.regularizedHGFun {1} {b₁, b₂} x` is jointly analytic in the
parameters `b₁`, `b₂` and the argument `x`, at every point of `ℂ × ℂ × ℂ`. -/
theorem analyticAt_uncurry_regularizedHGFun_one_pair (p : ℂ × ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => regularizedHGFun {1} {q.1, q.2.1} q.2.2) p := by
  have h : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => (![q.1, q.2.1] : Fin 2 → ℂ)) p :=
    AnalyticAt.pi fun i => by
      fin_cases i
      · exact analyticAt_fst
      · exact analyticAt_fst.comp analyticAt_snd
  -- The `p = 1`, `q = 2` case of the joint holomorphy of the generalized series.
  refine ((analyticOnNhd_uncurry_regularizedHGFun (p := 1) (by omega) _ (by simp)).comp
    ((analyticAt_const (v := ![1])).prod (h.prod (analyticAt_snd.comp analyticAt_snd)))).congr
    (Eventually.of_forall fun q => ?_)
  simp only [Function.comp_apply, Fin.univ_val_map]
  simp [List.ofFn_succ, Multiset.insert_eq_cons, ← Multiset.cons_coe]

/-- `𝐅₁₂(b₁, b₂; x)` composed with three functions analytic at `y` is analytic at `y`. -/
@[fun_prop]
theorem _root_.AnalyticAt.regularizedHGFun_one_pair {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f₁ f₂ g : E → ℂ} {y : E} (h₁ : AnalyticAt ℂ f₁ y)
    (h₂ : AnalyticAt ℂ f₂ y) (hg : AnalyticAt ℂ g y) :
    AnalyticAt ℂ (fun w => regularizedHGFun {1} {f₁ w, f₂ w} (g w)) y :=
  AnalyticAt.comp (f := fun w => (f₁ w, f₂ w, g w))
    (analyticAt_uncurry_regularizedHGFun_one_pair (f₁ y, f₂ y, g y)) (h₁.prod (h₂.prod hg))

/-- When the first lower parameter is `1 − n` with `n ∈ ℕ`, the first `n` coefficients of
`𝐅₁₂(1 − n, c; x)` vanish, and `𝐅₁₂(1 − n, c; x) = xⁿ ₀F₁(; c + n; x)`, for all complex `c`
and `x`. -/
theorem regularizedHGFun_one_pair_one_sub_natCast (n : ℕ) (c x : ℂ) :
    regularizedHGFun {1} {1 - (n : ℂ), c} x = x ^ n * regularizedHGFun 0 {c + n} x := by
  have hS := hasSum_regularizedHGFun (a := {1}) (b := {1 - (n : ℂ), c}) (by simp) x
  rw [← hS.tsum_eq, ← hS.summable.sum_add_tsum_nat_add n, Finset.sum_eq_zero, zero_add,
    ← (hasSum_regularizedHGFun (a := 0) (b := {c + n}) (by simp) x).tsum_eq, ← tsum_mul_left]
  · refine tsum_congr fun k => ?_
    have h₁ : 1 - (n : ℂ) + ↑(k + n) = k + 1 := by push_cast; ring
    have h₂ : c + ↑(k + n) = c + n + k := by push_cast; ring
    rw [Multiset.insert_eq_cons, regularizedHGFunCoeff_one_pair,
      regularizedHGFunCoeff_zero_singleton, h₁, h₂, Gamma_nat_eq_factorial, pow_add, mul_inv]
    ring
  · intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    have h : -(k : ℂ) - ↑(n - k - 1) = 1 - n := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [regularizedHGFunCoeff_eq_zero_right {1} {1 - (n : ℂ), c} k (n - k - 1) (by simp [h]),
      zero_mul]

end Complex
