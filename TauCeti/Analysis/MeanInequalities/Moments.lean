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
for nonnegative exponents. The version here bounds every intermediate moment by its two
endpoint moments even when the exponent interval crosses zero.

## Main results

* `Finset.lyapunov_inequality_of_pos`: interpolation of finite weighted moments at arbitrary
  real exponents, with positive entries on the positive-weight support.
* `Finset.convexOn_log_sum_mul_rpow`: convexity of the logarithm of a finite weighted moment.

## References

Hardy, Littlewood and Pólya, *Inequalities*, Theorem 17, p. 27.
-/

public section

open Finset

/-- **Lyapunov's inequality for arbitrary real exponents.** For nonnegative weights, entries
need only be positive at positive weights. No normalization or positive total weight is required. -/
theorem Finset.lyapunov_inequality_of_pos {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    {p q θ : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 < w i → 0 < x i)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ∑ i ∈ s, w i * x i ^ (θ * p + (1 - θ) * q) ≤
      (∑ i ∈ s, w i * x i ^ p) ^ θ * (∑ i ∈ s, w i * x i ^ q) ^ (1 - θ) := by
  classical
  let t := s.filter (fun i ↦ 0 < w i)
  have ht (i : ι) (hi : i ∈ t) : 0 < w i := (mem_filter.mp hi).2
  have hx' (i : ι) (hi : i ∈ t) : 0 < x i := hx i (mem_filter.mp hi).1 (ht i hi)
  have hsum (r : ℝ) : (∑ i ∈ t, w i * x i ^ r) = ∑ i ∈ s, w i * x i ^ r :=
    sum_filter_of_ne fun i hi h ↦
      lt_of_le_of_ne (hw i hi) (Ne.symm (left_ne_zero_of_mul h))
  let c := min p q
  have hp : 0 ≤ p - c := sub_nonneg.mpr (min_le_left p q)
  have hq : 0 ≤ q - c := sub_nonneg.mpr (min_le_right p q)
  have hshift (r : ℝ) :
      (∑ i ∈ t, (w i * x i ^ c) * x i ^ (r - c)) = ∑ i ∈ t, w i * x i ^ r := by
    apply sum_congr rfl
    intro i hi
    rw [mul_assoc, ← Real.rpow_add (hx' i hi), add_sub_cancel]
  have h := Real.lyapunov_inequality_of_nonneg (s := t) (f := x)
    (w := fun i ↦ w i * x i ^ c)
    (fun i hi ↦ (mul_pos (ht i hi) (Real.rpow_pos_of_pos (hx' i hi) c)).le)
    (fun i hi ↦ (hx' i hi).le) hp hq hθ₀ hθ₁
  have hexp : θ * (p - c) + (1 - θ) * (q - c) = (θ * p + (1 - θ) * q) - c := by ring
  simpa only [hexp, hshift, hsum] using h

/-- The logarithm of a finite weighted moment is convex in its real exponent. Weights are
nonnegative and entries need only be positive at positive weights. The all-zero-weight case
is included, since its totalized logarithm is constant. -/
theorem Finset.convexOn_log_sum_mul_rpow {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 < w i → 0 < x i) :
    ConvexOn ℝ Set.univ (fun r : ℝ ↦ Real.log (∑ i ∈ s, w i * x i ^ r)) := by
  classical
  let t := s.filter (fun i ↦ 0 < w i)
  have ht (i : ι) (hi : i ∈ t) : 0 < w i := (mem_filter.mp hi).2
  have hx' (i : ι) (hi : i ∈ t) : 0 < x i := hx i (mem_filter.mp hi).1 (ht i hi)
  have hsum (r : ℝ) : (∑ i ∈ t, w i * x i ^ r) = ∑ i ∈ s, w i * x i ^ r :=
    sum_filter_of_ne fun i hi h ↦
      lt_of_le_of_ne (hw i hi) (Ne.symm (left_ne_zero_of_mul h))
  simp_rw [← hsum]
  rcases t.eq_empty_or_nonempty with he | hne
  · simpa only [he, sum_empty, Real.log_zero] using
      (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set ℝ)))
  have hpos (r : ℝ) : 0 < ∑ i ∈ t, w i * x i ^ r :=
    sum_pos (fun i hi ↦ mul_pos (ht i hi) (Real.rpow_pos_of_pos (hx' i hi) r)) hne
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  have h := t.lyapunov_inequality_of_pos (fun i hi ↦ (ht i hi).le)
    (fun i hi _ ↦ hx' i hi) ha (by linarith : a ≤ 1) (p := p) (q := q)
  have hlog := Real.log_le_log (hpos _) h
  rw [Real.log_mul (Real.rpow_pos_of_pos (hpos p) a).ne'
    (Real.rpow_pos_of_pos (hpos q) (1 - a)).ne', Real.log_rpow (hpos p),
    Real.log_rpow (hpos q)] at hlog
  simpa only [hb', smul_eq_mul] using hlog
