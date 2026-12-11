/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities

/-!
# Log-convexity of the moments of a positive family

For nonnegative weights `w` and positive data `x` on a finite set `s`, the moment sum
`r ↦ ∑ i ∈ s, w i * x i ^ r` is log-convex on all of `ℝ`:

`∑ w x ^ (θ p + (1 - θ) q) ≤ (∑ w x ^ p) ^ θ * (∑ w x ^ q) ^ (1 - θ)` for `0 ≤ θ ≤ 1`.

Mathlib proves this inequality, Lyapunov's inequality, for nonnegative data and nonnegative
exponents (`Real.lyapunov_inequality_of_nonneg`). For positive data every real exponent is
allowed: moving the factor `x i ^ min p q` into the weights reduces both exponents to
nonnegative ones. The logarithmic form says that `r ↦ log (∑ w x ^ r)` is convex on `ℝ`. Since
the weighted power mean of exponent `r` is `(∑ w x ^ r) ^ r⁻¹`, this is the convexity behind the
monotonicity of power means in their exponent.

## Main results

* `TauCeti.lyapunov_inequality_of_pos`: Lyapunov's inequality for positive data and arbitrary
  real exponents.
* `TauCeti.convexOn_log_sum_mul_rpow`: `r ↦ log (∑ i ∈ s, w i * x i ^ r)` is convex on `ℝ`.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
  Press, 1952, Theorem 17.
-/

public section

open Finset Real

namespace TauCeti

variable {ι : Type*}

/-- **Lyapunov's inequality** for positive data: the weighted moments
`r ↦ ∑ i ∈ s, w i * x i ^ r` of a positive family are log-convex on all of `ℝ`. Compare
`Real.lyapunov_inequality_of_nonneg`, which allows zero entries but only nonnegative
exponents. -/
theorem lyapunov_inequality_of_pos (s : Finset ι) {w x : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hx : ∀ i ∈ s, 0 < x i) (p q : ℝ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ∑ i ∈ s, w i * x i ^ (θ * p + (1 - θ) * q) ≤
      (∑ i ∈ s, w i * x i ^ p) ^ θ * (∑ i ∈ s, w i * x i ^ q) ^ (1 - θ) := by
  set c := min p q
  -- Moving `x i ^ c` into the weights turns each exponent `e` into the exponent `e - c`.
  have shift (e : ℝ) :
      ∑ i ∈ s, w i * x i ^ e = ∑ i ∈ s, w i * x i ^ c * x i ^ (e - c) :=
    sum_congr rfl fun i hi ↦ by rw [mul_assoc, ← rpow_add (hx i hi), add_sub_cancel]
  have h := lyapunov_inequality_of_nonneg (s := s) (w := fun i ↦ w i * x i ^ c)
    (fun i hi ↦ mul_nonneg (hw i hi) (rpow_nonneg (hx i hi).le c)) (fun i hi ↦ (hx i hi).le)
    (sub_nonneg.2 (min_le_left p q)) (sub_nonneg.2 (min_le_right p q)) hθ₀ hθ₁
  rw [shift, shift p, shift q]
  convert h using 4
  ring

/-- **Log-convexity of moments.** For nonnegative weights `w` and positive data `x` on a finite
set `s`, the function `r ↦ log (∑ i ∈ s, w i * x i ^ r)` is convex on `ℝ`. If every weight
vanishes, the sum is `0` and the function is the constant `log 0 = 0`. -/
theorem convexOn_log_sum_mul_rpow (s : Finset ι) {w x : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hx : ∀ i ∈ s, 0 < x i) :
    ConvexOn ℝ Set.univ fun r : ℝ ↦ log (∑ i ∈ s, w i * x i ^ r) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul]
  by_cases hw0 : ∀ i ∈ s, w i = 0
  · have hzero (r : ℝ) : ∑ i ∈ s, w i * x i ^ r = 0 :=
      sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul]
    simp [hzero]
  push Not at hw0
  obtain ⟨j, hj, hwj⟩ := hw0
  have hpos (r : ℝ) : 0 < ∑ i ∈ s, w i * x i ^ r :=
    sum_pos' (fun i hi ↦ mul_nonneg (hw i hi) (rpow_nonneg (hx i hi).le r))
      ⟨j, hj, mul_pos ((hw j hj).lt_of_ne' hwj) (rpow_pos_of_pos (hx j hj) r)⟩
  calc log (∑ i ∈ s, w i * x i ^ (a * p + (1 - a) * q))
      ≤ log ((∑ i ∈ s, w i * x i ^ p) ^ a * (∑ i ∈ s, w i * x i ^ q) ^ (1 - a)) :=
        log_le_log (hpos _) (lyapunov_inequality_of_pos s hw hx p q ha (by linarith))
    _ = a * log (∑ i ∈ s, w i * x i ^ p) + (1 - a) * log (∑ i ∈ s, w i * x i ^ q) := by
        rw [log_mul (rpow_pos_of_pos (hpos p) a).ne' (rpow_pos_of_pos (hpos q) _).ne',
          log_rpow (hpos p), log_rpow (hpos q)]

end TauCeti
