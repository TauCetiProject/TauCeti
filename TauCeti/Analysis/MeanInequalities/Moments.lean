/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MeanInequalities

/-!
# Log-convexity of finite weighted moments

For nonnegative weights and entries positive at every positive weight, the weighted moment
`∑ i ∈ s, w i * x i ^ r` is log-convex as a function of the arbitrary real exponent `r`.
The logarithm of this moment is convex on the whole real line. Zero weights are ignored, and
the empty or all-zero-weight sum gives the constant function `Real.log 0 = 0`.

Mathlib's `Real.lyapunov_inequality_of_nonneg` supplies the moment interpolation inequality
for nonnegative exponents. Shifting both exponents by their minimum and absorbing that power
into the weights gives the version for arbitrary real exponents proved here.

## Main results

* `Real.lyapunov_inequality_of_pos`: interpolation of finite weighted moments at arbitrary
  real exponents, with positive entries on the positive-weight support.
* `TauCeti.convexOn_log_sum_mul_rpow`: convexity of the logarithm of a finite weighted moment.

## References

Hardy, Littlewood and Pólya, *Inequalities*, Theorem 17, p. 27.
-/

public section

open Finset

/-- **Lyapunov's inequality for arbitrary real exponents.** For nonnegative weights, entries
need only be positive at positive weights. No normalization or positive total weight is required. -/
theorem Real.lyapunov_inequality_of_pos {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    {p q θ : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 < w i → 0 < x i)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ∑ i ∈ s, w i * x i ^ (θ * p + (1 - θ) * q) ≤
      (∑ i ∈ s, w i * x i ^ p) ^ θ * (∑ i ∈ s, w i * x i ^ q) ^ (1 - θ) := by
  classical
  let y : ι → ℝ := fun i ↦ if 0 < w i then x i else 1
  have hy (i : ι) (hi : i ∈ s) : 0 < y i := by
    dsimp only [y]
    split_ifs with hwi
    · exact hx i hi hwi
    · exact zero_lt_one
  have hsum (r : ℝ) : (∑ i ∈ s, w i * y i ^ r) = ∑ i ∈ s, w i * x i ^ r := by
    apply sum_congr rfl
    intro i hi
    by_cases hwi : 0 < w i
    · simp [y, hwi]
    · have hz : w i = 0 := le_antisymm (le_of_not_gt hwi) (hw i hi)
      simp [hz]
  let c := min p q
  have hshift (r : ℝ) :
      (∑ i ∈ s, (w i * y i ^ c) * y i ^ (r - c)) = ∑ i ∈ s, w i * y i ^ r := by
    apply sum_congr rfl
    intro i hi
    rw [mul_assoc, ← Real.rpow_add (hy i hi), add_sub_cancel]
  have h := Real.lyapunov_inequality_of_nonneg (s := s) (f := y)
    (w := fun i ↦ w i * y i ^ c)
    (fun i hi ↦ mul_nonneg (hw i hi) (Real.rpow_pos_of_pos (hy i hi) c).le)
    (fun i hi ↦ (hy i hi).le) (sub_nonneg.mpr (min_le_left p q))
    (sub_nonneg.mpr (min_le_right p q)) hθ₀ hθ₁
  have hexp : θ * (p - c) + (1 - θ) * (q - c) = (θ * p + (1 - θ) * q) - c := by ring
  rw [hexp, hshift, hshift, hshift, hsum, hsum, hsum] at h
  exact h

/-- The logarithm of a finite weighted moment is convex in its real exponent. Weights are
nonnegative and entries need only be positive at positive weights. The all-zero-weight case
is included, since its totalized logarithm is constant. -/
theorem TauCeti.convexOn_log_sum_mul_rpow {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 < w i → 0 < x i) :
    ConvexOn ℝ Set.univ (fun r : ℝ ↦ Real.log (∑ i ∈ s, w i * x i ^ r)) := by
  by_cases hz : ∀ i ∈ s, w i = 0
  · have hs (r : ℝ) : (∑ i ∈ s, w i * x i ^ r) = 0 :=
      sum_eq_zero fun i hi ↦ by rw [hz i hi, zero_mul]
    simpa only [hs, Real.log_zero] using
      (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set ℝ)))
  push Not at hz
  obtain ⟨i, hi, hwi⟩ := hz
  have hwi' : 0 < w i := lt_of_le_of_ne (hw i hi) (Ne.symm hwi)
  have hpos (r : ℝ) : 0 < ∑ j ∈ s, w j * x j ^ r := by
    have hn (j : ι) (hj : j ∈ s) : 0 ≤ w j * x j ^ r := by
      rcases (hw j hj).eq_or_lt with h | h
      · simp [← h]
      · exact (mul_pos h (Real.rpow_pos_of_pos (hx j hj h) r)).le
    exact (mul_pos hwi' (Real.rpow_pos_of_pos (hx i hi hwi') r)).trans_le (single_le_sum hn hi)
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  have h := Real.lyapunov_inequality_of_pos s hw hx ha (by linarith : a ≤ 1)
    (p := p) (q := q)
  have hlog := Real.log_le_log (hpos _) h
  rw [Real.log_mul (Real.rpow_pos_of_pos (hpos p) a).ne'
    (Real.rpow_pos_of_pos (hpos q) (1 - a)).ne', Real.log_rpow (hpos p),
    Real.log_rpow (hpos q)] at hlog
  simpa only [hb', smul_eq_mul] using hlog
