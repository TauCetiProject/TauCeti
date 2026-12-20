/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Golitschek's estimate for approximation by powers

For `q ≥ 0` and finitely many distinct exponents `λₖ`, some linear combination of the powers
`x^λₖ` approximates `x^q` uniformly on `[0, 1]` within `∏ₖ |1 - q/λₖ|`. The estimate is of interest
for positive exponents: a nonpositive exponent contributes a factor at least `1` (with the
convention `q / 0 = 0`). When `λₖ → ∞` and `∑ₖ 1/λₖ = ∞` the product tends to `0`, which gives the
density of the span of `1` and the `x^λₖ` in `C[0, 1]` for such sequences of exponents, one half of
the Müntz-Szász theorem.

## Main statements

* `TauCeti.exists_abs_rpow_sub_sum_le_prod`: Golitschek's estimate.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer, 1993,
  Chapter 11, (5.3), p. 345.
* P. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, 1995, §4.2, E.1 a], p. 175.
-/

public section

open Set Finset

namespace TauCeti

/-- For `x > 0` and `p ≠ μ`, `x^μ ∫ₓ¹ t^p t^(-1-μ) dt = (x^μ - x^p)/(p - μ)`. -/
private theorem rpow_mul_integral_rpow_mul_rpow {x p μ : ℝ} (hx : 0 < x) (hpμ : p ≠ μ) :
    x ^ μ * ∫ t in x..1, t ^ p * t ^ (-1 - μ) = (x ^ μ - x ^ p) / (p - μ) := by
  have h0 : (0 : ℝ) ∉ uIcc x 1 := notMem_uIcc_of_lt hx one_pos
  have hcongr : ∫ t in x..1, t ^ p * t ^ (-1 - μ) = ∫ t in x..1, t ^ (p - μ - 1) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      have ht0 : 0 < t := (lt_min hx one_pos).trans_le ht.1
      simp only [← Real.rpow_add ht0]
      ring_nf
  have hp : p - μ ≠ 0 := sub_ne_zero.2 hpμ
  rw [hcongr, integral_rpow (Or.inr ⟨fun h ↦ hp (by linarith), h0⟩), sub_add_cancel,
    Real.one_rpow, ← mul_div_assoc, mul_sub, mul_one, ← Real.rpow_add hx, add_sub_cancel]

/-- If `|Q| ≤ M` on `(0, 1]`, then `|x^μ ∫ₓ¹ Q(t) t^(-1-μ) dt| ≤ M/μ` for `0 < x ≤ 1` and
`μ > 0`. -/
private theorem abs_rpow_mul_integral_le {Q : ℝ → ℝ} {M μ x : ℝ}
    (hQ : ∀ t ∈ Ioc (0 : ℝ) 1, |Q t| ≤ M) (hμ : 0 < μ) (hx : x ∈ Ioc (0 : ℝ) 1) :
    |x ^ μ * ∫ t in x..1, Q t * t ^ (-1 - μ)| ≤ M / μ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hQ 1 (right_mem_Ioc.2 one_pos))
  have h0 : (0 : ℝ) ∉ uIcc x 1 := notMem_uIcc_of_lt hx.1 one_pos
  have hint : ∫ t in x..1, M * t ^ (-1 - μ) = M * ((x ^ (-μ) - 1) / μ) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, h0⟩),
      show -1 - μ + 1 = -μ by ring, Real.one_rpow, div_neg, ← neg_div, neg_sub]
  have hbound : |∫ t in x..1, Q t * t ^ (-1 - μ)| ≤ M * ((x ^ (-μ) - 1) / μ) := by
    rw [← hint, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hx.2 (.of_forall fun t ht ↦ ?_)
      ((intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul M)
    have ht0 : 0 < t := hx.1.trans ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    gcongr
    exact hQ t ⟨ht0, ht.2⟩
  have hxμ : 0 < x ^ μ := Real.rpow_pos_of_pos hx.1 μ
  rw [abs_mul, abs_of_pos hxμ]
  calc x ^ μ * |∫ t in x..1, Q t * t ^ (-1 - μ)|
      ≤ x ^ μ * (M * ((x ^ (-μ) - 1) / μ)) := by gcongr
    _ = M * (1 - x ^ μ) / μ := by
        rw [Real.rpow_neg hx.1.le]
        field_simp
    _ ≤ M / μ := by
        gcongr
        exact mul_le_of_le_one_right hM (by linarith)

/-- For distinct exponents, `x^μ ∫ₓ¹ Q(t) t^(-1-μ) dt` with `Q(t) = t^q - ∑ₖ cₖ t^λₖ` is a linear
combination of `x^q`, `x^μ` and the `x^λₖ`. -/
private theorem rpow_mul_integral_rpow_sub_sum {ι : Type*} {q μ x : ℝ} {lam : ι → ℝ}
    {s : Finset ι} (c : ι → ℝ) (hx : 0 < x) (hq : q ≠ μ) (hs : ∀ k ∈ s, lam k ≠ μ) :
    x ^ μ * ∫ t in x..1, (t ^ q - ∑ k ∈ s, c k * t ^ lam k) * t ^ (-1 - μ) =
      (x ^ μ - x ^ q) / (q - μ) - ∑ k ∈ s, c k * ((x ^ μ - x ^ lam k) / (lam k - μ)) := by
  have hint (p : ℝ) :
      IntervalIntegrable (fun t ↦ t ^ p * t ^ (-1 - μ)) MeasureTheory.volume x 1 := by
    have h0 (t : ℝ) (ht : t ∈ uIcc x 1) : t ≠ 0 :=
      ((lt_min hx one_pos).trans_le ht.1).ne'
    exact (ContinuousOn.mul (fun t ht ↦ (Real.continuousAt_rpow_const t _ (.inl (h0 t ht)))
      |>.continuousWithinAt) fun t ht ↦ (Real.continuousAt_rpow_const t _ (.inl (h0 t ht)))
      |>.continuousWithinAt).intervalIntegrable
  have hintsum : IntervalIntegrable (fun t ↦ ∑ k ∈ s, c k * (t ^ lam k * t ^ (-1 - μ)))
      MeasureTheory.volume x 1 := by
    simpa only [Finset.sum_fn] using
      IntervalIntegrable.sum s fun k _ ↦ (hint (lam k)).const_mul (c k)
  simp only [sub_mul, Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_sub (hint q) hintsum,
    intervalIntegral.integral_finsetSum fun k _ ↦ (hint (lam k)).const_mul (c k), mul_sub,
    rpow_mul_integral_rpow_mul_rpow hx hq, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [intervalIntegral.integral_const_mul, mul_left_comm,
    rpow_mul_integral_rpow_mul_rpow hx (hs k hk)]

/-- One step of Golitschek's construction: for `μ` different from all `λₖ`, multiplying
`x^μ ∫ₓ¹ Q(t) t^(-1-μ) dt` by `μ - q` turns the error `Q(t) = t^q - ∑ₖ cₖ t^λₖ` into an error for
the exponents `λₖ` and `μ`. -/
private theorem sub_mul_rpow_mul_integral_rpow_sub_sum {ι : Type*} {q μ x : ℝ} {lam : ι → ℝ}
    {s : Finset ι} (c : ι → ℝ) (hx : 0 < x) (hs : ∀ k ∈ s, lam k ≠ μ) :
    (μ - q) * (x ^ μ * ∫ t in x..1, (t ^ q - ∑ k ∈ s, c k * t ^ lam k) * t ^ (-1 - μ)) =
      x ^ q - ((1 - ∑ k ∈ s, c k * ((μ - q) / (μ - lam k))) * x ^ μ +
        ∑ k ∈ s, c k * ((μ - q) / (μ - lam k)) * x ^ lam k) := by
  rcases eq_or_ne q μ with rfl | hq
  · simp
  have hterm : ∑ k ∈ s, (μ - q) * (c k * ((x ^ μ - x ^ lam k) / (lam k - μ))) =
      ∑ k ∈ s, (c k * ((μ - q) / (μ - lam k)) * x ^ lam k -
        c k * ((μ - q) / (μ - lam k)) * x ^ μ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have : lam k - μ ≠ 0 := sub_ne_zero.2 (hs k hk)
    have : μ - lam k ≠ 0 := sub_ne_zero.2 (hs k hk).symm
    field_simp
    ring
  have hq' : (μ - q) * ((x ^ μ - x ^ q) / (q - μ)) = x ^ q - x ^ μ := by
    have : q - μ ≠ 0 := sub_ne_zero.2 hq
    field_simp
    ring
  rw [rpow_mul_integral_rpow_sub_sum c hx hq hs, mul_sub, hq', Finset.mul_sum, hterm,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Golitschek's estimate on `(0, 1]`, by a combination of the powers with positive exponents
among the `x^λₖ`. -/
private theorem exists_forall_mem_Ioc_abs_rpow_sub_sum_le_prod {ι : Type*} {q : ℝ} (hq : 0 ≤ q)
    {lam : ι → ℝ} (s : Finset ι) (hinj : InjOn lam s) :
    ∃ c : ι → ℝ, (∀ k, lam k ≤ 0 → c k = 0) ∧ ∀ x ∈ Ioc (0 : ℝ) 1,
      |x ^ q - ∑ k ∈ s, c k * x ^ lam k| ≤ ∏ k ∈ s, |1 - q / lam k| := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun _ _ ↦ rfl, fun x hx ↦ ?_⟩
    simpa [abs_of_nonneg (Real.rpow_nonneg hx.1.le q)] using Real.rpow_le_one hx.1.le hx.2 hq
  | insert a s ha ih =>
    obtain ⟨c, hc₀, hc⟩ := ih (hinj.mono (by simp))
    rcases le_or_gt (lam a) 0 with hμ | hμ
    · -- the new power is not used, and its factor is at least `1`
      refine ⟨c, hc₀, fun x hx ↦ ?_⟩
      have hfactor : 1 ≤ |1 - q / lam a| :=
        ((le_sub_self_iff 1).2 (div_nonpos_of_nonneg_of_nonpos hq hμ)).trans (le_abs_self _)
      rw [Finset.sum_insert ha, hc₀ a hμ, zero_mul, zero_add, Finset.prod_insert ha]
      exact (hc x hx).trans (le_mul_of_one_le_left (by positivity) hfactor)
    have hs (k : ι) (hk : k ∈ s) : lam k ≠ lam a := fun h ↦
      ha (hinj (by simp [hk]) (by simp) h ▸ hk)
    -- The new error is `(μ - q) x^μ ∫ₓ¹ Q(t) t^(-1-μ) dt`, with `μ = lam a` and `Q` the old error.
    set r : ι → ℝ := fun k ↦ c k * ((lam a - q) / (lam a - lam k))
    refine ⟨Function.update r a (1 - ∑ k ∈ s, r k), fun k hk ↦ ?_, fun x hx ↦ ?_⟩
    · rw [Function.update_of_ne (by rintro rfl; exact hk.not_gt hμ)]
      simp [r, hc₀ k hk]
    have hsum : ∑ k ∈ insert a s, Function.update r a (1 - ∑ k ∈ s, r k) k * x ^ lam k =
        (1 - ∑ k ∈ s, r k) * x ^ lam a + ∑ k ∈ s, r k * x ^ lam k := by
      rw [Finset.sum_insert ha, Function.update_self]
      refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hk ha)]
    rw [hsum, ← sub_mul_rpow_mul_integral_rpow_sub_sum c hx.1 hs, abs_mul, Finset.prod_insert ha]
    calc |lam a - q| * |x ^ lam a *
            ∫ t in x..1, (t ^ q - ∑ k ∈ s, c k * t ^ lam k) * t ^ (-1 - lam a)|
        ≤ |lam a - q| * ((∏ k ∈ s, |1 - q / lam k|) / lam a) := by
          gcongr
          exact abs_rpow_mul_integral_le hc hμ hx
      _ = |1 - q / lam a| * ∏ k ∈ s, |1 - q / lam k| := by
          rw [one_sub_div hμ.ne', abs_div, abs_of_pos hμ]
          ring

/-- **Golitschek's estimate**: for `q ≥ 0` and distinct exponents `λₖ`, some linear combination of
the powers `x^λₖ` is within `∏ₖ |1 - q/λₖ|` of `x^q`, uniformly on `[0, 1]`. A factor with
`λₖ = 0` is `1`, by the convention `q / 0 = 0`. -/
theorem exists_abs_rpow_sub_sum_le_prod {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 ≤ q) {lam : ι → ℝ}
    (hinj : Function.Injective lam) :
    ∃ c : ι → ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
      |x ^ q - ∑ k, c k * x ^ lam k| ≤ ∏ k, |1 - q / lam k| := by
  obtain ⟨c, hc₀, hc⟩ :=
    exists_forall_mem_Ioc_abs_rpow_sub_sum_le_prod hq Finset.univ hinj.injOn
  refine ⟨c, fun x hx ↦ ?_⟩
  rcases hx.1.eq_or_lt with rfl | hx0
  · -- at `x = 0` the powers with positive exponents vanish, and `0^q` is `0`, or `1` when `q = 0`
    have hzero (k : ι) : c k * 0 ^ lam k = 0 := by
      rcases le_or_gt (lam k) 0 with hk | hk
      · rw [hc₀ k hk, zero_mul]
      · rw [Real.zero_rpow hk.ne', mul_zero]
    rw [Finset.sum_eq_zero fun k _ ↦ hzero k, sub_zero]
    rcases hq.eq_or_lt with rfl | hq0
    · simp
    · rw [Real.zero_rpow hq0.ne', abs_zero]
      positivity
  · exact hc x ⟨hx0, hx.2⟩

end TauCeti
