/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.JensenFormula
public import TauCeti.Analysis.Meromorphic.Counting.Basic

/-!
# Jensen's bound for zero counts

Let `f` be analytic on `closedBall c R` and bounded by `M ≥ 1` on `sphere c R`, and let
`0 < r < R`. Jensen's formula bounds the number of zeros of `f` in `closedBall c r`, counted with
multiplicity:

* by `log (M / ‖f c‖) / log (R / r)` when `f c ≠ 0`, and by `log A / log (R / r)` when
  `‖f‖ ≤ A ‖f c‖` on the sphere with `A ≥ 1`;
* by `m + (log (M / ‖a‖) - m log R) / log (R / r)` when `f` has finite order `m` at `c` with
  trailing coefficient `a = meromorphicTrailingCoeffAt f c`.

Here both are stated for `TauCeti.zeroCount f U S`, for any region `S ⊆ closedBall c r` and any
domain `U`: the count with respect to `U` never exceeds the count with respect to the disc
(`AnalyticOnNhd.zeroCount_le_finsum_divisor`). Only upper bounds transfer from discs to smaller
regions such as the rectangles that lie in the disc through their corners. These local counts
bound the number of zeros of an entire function of finite order, and of a completed L-function in
a disc of bounded radius.

## Main results

* `AnalyticOnNhd.zeroCount_le` — Jensen's bound when `f c ≠ 0`.
* `AnalyticOnNhd.zeroCount_le_of_forall_norm_le_mul` — Jensen's bound when `‖f‖ ≤ A ‖f c‖` on
  the sphere, for some `A ≥ 1`; only the ratio to the central value enters.
* `AnalyticOnNhd.zeroCount_le_analyticOrderNatAt_add` — Jensen's bound in terms of the order and
  the trailing coefficient of `f` at the centre.
* `Differentiable.exists_zeroCount_le_of_exp_bound` — for an entire function of exponential
  type, the number of zeros in a closed disc about a fixed centre, counted with multiplicity, is
  bounded by an affine function of the radius.
* `Differentiable.exists_ncard_zeros_le_of_exp_bound` — the same bound for the number of distinct
  zeros in a closed disc about a fixed centre, for such a function that is not identically zero.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, §11.
* E. C. Titchmarsh, *The Theory of Functions*, 2nd ed., §3.61.
-/

public section

open Metric MeromorphicOn Real

variable {c : ℂ} {r R M : ℝ} {f : ℂ → ℂ} {S : Set ℂ}

/-- **Jensen's bound for a zero count.** Let `f` be analytic on `closedBall c R`, bounded by
`M ≥ 1` on `sphere c R` and nonzero at `c`. For `0 < r < R`, the number of zeros of `f` in any
`S ⊆ closedBall c r`, counted with multiplicity with respect to any domain `U`, is at most
`log (M / ‖f c‖) / log (R / r)`. This is Mathlib's `AnalyticOnNhd.sum_divisor_le`. -/
theorem AnalyticOnNhd.zeroCount_le (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hfc : f c ≠ 0)
    (hbound : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) (U : Set ℂ) (hS : S ⊆ closedBall c r) :
    (TauCeti.zeroCount f U S : ℝ) ≤ log (M / ‖f c‖) / log (R / r) := by
  have hR : 0 < R := hr.trans hrR
  have hle := (hf.mono (closedBall_subset_closedBall hrR.le)).zeroCount_le_finsum_divisor
    (isCompact_closedBall c r) U hS
  have hjensen := AnalyticOnNhd.sum_divisor_le (c := c) (r := r) (R := R) (abs_pos.2 hr.ne')
    (by rwa [abs_of_pos hr, abs_of_pos hR]) hM (by rwa [abs_of_pos hR]) hfc
    (by rwa [abs_of_pos hR])
  rw [abs_of_pos hr] at hjensen
  exact (Int.cast_le.2 hle).trans hjensen

/-- **Jensen's bound for a zero count, ratio form.** Let `f` be analytic on `closedBall c R`,
nonzero at `c`, and satisfy `‖f z‖ ≤ A ‖f c‖` on `sphere c R` for some `A ≥ 1`. For `0 < r < R`,
the number of zeros of `f` in any `S ⊆ closedBall c r`, counted with multiplicity with respect to
any domain `U`, is at most `log A / log (R / r)`. Unlike `AnalyticOnNhd.zeroCount_le`, no lower
bound on the sphere bound itself is needed: `f` is first divided by `f c`, which leaves its
divisor unchanged. -/
theorem AnalyticOnNhd.zeroCount_le_of_forall_norm_le_mul (hr : 0 < r) (hrR : r < R) {A : ℝ}
    (hA : 1 ≤ A) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hfc : f c ≠ 0)
    (hbound : ∀ z ∈ sphere c R, ‖f z‖ ≤ A * ‖f c‖) (U : Set ℂ) (hS : S ⊆ closedBall c r) :
    (TauCeti.zeroCount f U S : ℝ) ≤ log A / log (R / r) := by
  have hc : (f c)⁻¹ ≠ 0 := inv_ne_zero hfc
  have hg : AnalyticOnNhd ℂ ((f c)⁻¹ • f) (closedBall c R) := fun z hz ↦ (hf z hz).const_smul
  have hgc : ((f c)⁻¹ • f) c = 1 := by simp [hfc]
  have key := hg.zeroCount_le hr hrR hA (by simp [hgc]) (fun z hz ↦ ?_) U hS
  · rwa [TauCeti.zeroCount_const_smul hc, hgc, norm_one, div_one] at key
  · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 hfc)]
    linarith [hbound z hz]

/-- **Jensen's bound for a zero count, trailing-coefficient form.** Let `f` be analytic on
`closedBall c R`, bounded by `M ≥ 1` on `sphere c R`, and of finite order `m` at `c` with
trailing coefficient `a`. For `0 < r < R`, the number of zeros of `f` in any
`S ⊆ closedBall c r`, counted with multiplicity with respect to any domain `U`, is at most
`m + (log (M / ‖a‖) - m log R) / log (R / r)`. -/
theorem AnalyticOnNhd.zeroCount_le_analyticOrderNatAt_add (hr : 0 < r) (hrR : r < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hfc : analyticOrderAt f c ≠ ⊤)
    (hbound : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) (U : Set ℂ) (hS : S ⊆ closedBall c r) :
    (TauCeti.zeroCount f U S : ℝ) ≤
      analyticOrderNatAt f c + (log (M / ‖meromorphicTrailingCoeffAt f c‖) -
        analyticOrderNatAt f c * log R) / log (R / r) :=
  (Int.cast_le.2 <| (hf.mono (closedBall_subset_closedBall hrR.le)).zeroCount_le_finsum_divisor
    (isCompact_closedBall c r) U hS).trans
      (hf.sum_divisor_le_analyticOrderNatAt_add hr hrR hM hfc hbound)

open Set in
/-- For an entire function `f` of exponential type and any centre `c`, an affine function of the
radius bounds `TauCeti.zeroCount f univ`, the number of zeros counted with multiplicity, on the
closed discs of positive radius about `c`. For `f = 0` this count is zero by convention. -/
theorem Differentiable.exists_zeroCount_le_of_exp_bound (hf : Differentiable ℂ f) (c : ℂ)
    {A C : ℝ} (hb : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖)) :
    ∃ B K : ℝ, ∀ R : ℝ, 0 < R →
      (TauCeti.zeroCount f univ (closedBall c R) : ℝ) ≤ B + K * R := by
  rcases eq_or_ne f 0 with rfl | hne
  · exact ⟨0, 0, fun R _ ↦ by simp [Pi.zero_def]⟩
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
  rw [Pi.zero_apply] at ha
  let M := max 1 C
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨(Real.log M + |A| * (‖a‖ + 2 * dist c a) - Real.log ‖f a‖) / Real.log 2,
    2 * |A| / Real.log 2, fun R hR ↦ ?_⟩
  -- Jensen's bound is applied about `a`, on a disc containing the one about `c`.
  have hr : 0 < R + dist c a := by positivity
  have hbound : ∀ z ∈ sphere a (2 * (R + dist c a)),
      ‖f z‖ ≤ M * Real.exp (|A| * (‖a‖ + 2 * (R + dist c a))) := by
    intro z hz
    have hz' := norm_le_norm_add_const_of_dist_le (mem_sphere.mp hz).le
    refine (hb z).trans (mul_le_mul (le_max_right _ _) (exp_le_exp.mpr ?_)
      (exp_pos _).le (zero_le_one.trans hM))
    exact mul_le_mul (le_abs_self _) hz' (norm_nonneg _) (abs_nonneg _)
  have hj := ((hf.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)).zeroCount_le
    hr (lt_two_mul_self hr) (one_le_mul_of_one_le_of_one_le hM (one_le_exp (by positivity))) ha
    hbound univ (closedBall_subset_closedBall' le_rfl)
  rw [mul_div_cancel_right₀ _ hr.ne', log_div (by positivity) (norm_ne_zero_iff.mpr ha),
    log_mul (by positivity) (exp_pos _).ne', log_exp] at hj
  refine hj.trans_eq ?_
  ring

open Set in
/-- For a nonzero entire function of exponential type and any centre `c`, each closed disc of
positive radius centred at `c` contains finitely many distinct zeros. An affine function of the
radius bounds their number. -/
theorem Differentiable.exists_ncard_zeros_le_of_exp_bound (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (c : ℂ) {A C : ℝ} (hb : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖)) :
    ∃ B K : ℝ, ∀ R : ℝ, 0 < R → {z ∈ closedBall c R | f z = 0}.Finite ∧
      ({z ∈ closedBall c R | f z = 0}.ncard : ℝ) ≤ B + K * R := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
  rw [Pi.zero_apply] at ha
  obtain ⟨B, K, hBK⟩ := hf.exists_zeroCount_le_of_exp_bound c hb
  refine ⟨B, K, fun R hR ↦ ?_⟩
  obtain ⟨hfin, hle⟩ := (hf.differentiableOn.analyticOnNhd isOpen_univ).ncard_zeros_le_zeroCount
    isPreconnected_univ ⟨a, mem_univ _, ha⟩ (isCompact_closedBall c R) (subset_univ _)
  exact ⟨hfin, (Nat.cast_le.mpr hle).trans (hBK R hR)⟩
