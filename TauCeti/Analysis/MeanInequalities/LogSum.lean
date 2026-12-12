/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# The log-sum inequality

For a finset `s`, nonnegative reals `a i` and positive reals `b i` on `s`, the **log-sum
inequality** is

`(∑ i ∈ s, a i) * log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) ≤ ∑ i ∈ s, a i * log (a i / b i)`,

with equality exactly when `a` is proportional to `b` on `s`. A zero `a i` contributes
`0 * log 0 = 0` to the right side, which is the intended value. For the empty finset both sides
are `0` and the proportionality condition holds.

For the finite measures `μ` and `ν` with masses `a` and `b` on `s`, the Kullback-Leibler
divergence `InformationTheory.klDiv μ ν` is `∑ i ∈ s, a i * log (a i / b i) + ∑ b - ∑ a`, so
adding `∑ b - ∑ a` to both sides of the log-sum inequality gives the real form
`InformationTheory.mul_log_le_toReal_klDiv` of Mathlib's `InformationTheory.mul_log_le_klDiv`.
When `∑ a = ∑ b` the log-sum inequality is the Gibbs inequality.

## Main results

* `TauCeti.sum_mul_log_div_le`: the log-sum inequality.
* `TauCeti.sum_mul_log_div_le_of_nonneg`: the log-sum inequality allowing zero denominators
  when the corresponding numerators also vanish.
* `TauCeti.neg_sum_mul_log_eq_neg_sum_mul_log_add_sum_mul_log_div` decomposes cross entropy
  into entropy and relative entropy.
* `TauCeti.neg_sum_mul_log_le_neg_sum_mul_log` gives Gibbs' inequality for nonnegative weights
  when the report has at most the total mass of the truth and contains its support.
* `TauCeti.sum_mul_log_div_eq_iff`: equality holds if and only if `a i = c * b i` on `s` for
  some real `c`.
* `TauCeti.neg_log_sum_le_sum_mul_log_div`, `TauCeti.sum_mul_log_div_eq_neg_log_sum_iff`: for
  positive weights `w` and a point `y` of the probability simplex,
  `-log (∑ a, w a) ≤ ∑ a, y a * log (y a / w a)`, with equality exactly at the normalized weights
  `TauCeti.normalizeWeights w`. This is the variational characterization of the Gibbs
  distribution `w / ∑ w`.
* `TauCeti.sum_mul_le_log_sum_mul_exp`, `TauCeti.log_sum_mul_exp_le_sum_normalizeWeights_mul`:
  for a point `p` of the probability simplex and a function `x`, the `p`-mean of `x` is at most
  `log (∑ i, p i * exp (x i))` (Jensen's inequality for `exp`), and this logarithm is at most the
  mean of `x` under the Gibbs distribution `normalizeWeights fun i ↦ p i * exp (x i)`.

The proofs of the log-sum inequality are Jensen's inequality for the strictly convex function
`x ↦ x * log x` (`Real.strictConvexOn_mul_log`) with weights `b i / ∑ b` at the points
`a i / b i`, and its equality case `StrictConvexOn.eq_of_le_map_sum`. The bound by the Gibbs
mean is the log-sum inequality for the Gibbs distribution against `p`.

## References

* T. M. Cover, J. A. Thomas, *Elements of Information Theory*, Theorem 2.7.1.
-/

public section

open Finset Real

namespace TauCeti

variable {κ : Type*} {s : Finset κ} {a b : κ → ℝ}

/- The two sides of the log-sum inequality are `∑ b` times the two sides of Jensen's inequality
for `x ↦ x * log x` with weights `b i / ∑ b` at the points `a i / b i`. -/
private theorem sum_mul_log_div_eq_mul_jensen (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i) * log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) =
        (∑ i ∈ s, b i) * ((∑ i ∈ s, (b i / ∑ j ∈ s, b j) • (a i / b i)) *
          log (∑ i ∈ s, (b i / ∑ j ∈ s, b j) • (a i / b i))) ∧
      ∑ i ∈ s, a i * log (a i / b i) =
        (∑ i ∈ s, b i) * ∑ i ∈ s, (b i / ∑ j ∈ s, b j) • (a i / b i * log (a i / b i)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hB : 0 < ∑ i ∈ s, b i := sum_pos hb hs
  have hmean : ∑ i ∈ s, (b i / ∑ j ∈ s, b j) • (a i / b i) = (∑ i ∈ s, a i) / ∑ i ∈ s, b i := by
    rw [sum_div]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [smul_eq_mul]
    field_simp [(hb i hi).ne']
  refine ⟨by rw [hmean]; field_simp, ?_⟩
  rw [mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [smul_eq_mul]
  field_simp [(hb i hi).ne']

/-- The **log-sum inequality**: for `a ≥ 0` and `b > 0` on a finset `s`,
`(∑ a) * log ((∑ a) / ∑ b) ≤ ∑ a i * log (a i / b i)`. -/
theorem sum_mul_log_div_le (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i) * log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) ≤
      ∑ i ∈ s, a i * log (a i / b i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hB : 0 < ∑ i ∈ s, b i := sum_pos hb hs
  obtain ⟨h₁, h₂⟩ := sum_mul_log_div_eq_mul_jensen (a := a) hb
  rw [h₁, h₂]
  gcongr
  exact convexOn_mul_log.map_sum_le (fun i hi ↦ div_nonneg (hb i hi).le hB.le)
    (by rw [← sum_div, div_self hB.ne'])
    fun i hi ↦ Set.mem_Ici.2 (div_nonneg (ha i hi) (hb i hi).le)

/-- The log-sum inequality for nonnegative `a` and `b`, where `a` vanishes
on the zero set of `b` in `s`. -/
theorem sum_mul_log_div_le_of_nonneg (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hzero : ∀ i ∈ s, b i = 0 → a i = 0) :
    (∑ i ∈ s, a i) * log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) ≤
      ∑ i ∈ s, a i * log (a i / b i) := by
  classical
  have hsum (f : κ → ℝ) (hf : ∀ i ∈ s, b i = 0 → f i = 0) :
      ∑ i ∈ s.filter (fun i ↦ 0 < b i), f i = ∑ i ∈ s, f i := by
    refine sum_subset (filter_subset _ _) fun i hi hnot ↦ hf i hi ?_
    have hn : ¬ 0 < b i := fun hp ↦ hnot (mem_filter.mpr ⟨hi, hp⟩)
    exact le_antisymm (le_of_not_gt hn) (hb i hi)
  have h := sum_mul_log_div_le (s := s.filter (fun i ↦ 0 < b i)) (a := a) (b := b)
    (fun i hi ↦ ha i (mem_filter.mp hi).1) (fun i hi ↦ (mem_filter.mp hi).2)
  rw [hsum a hzero, hsum b (fun _ _ h ↦ h),
    hsum _ (fun i hi hz ↦ by simp only [hzero i hi hz, zero_mul])] at h
  exact h

section

variable {ι : Type*} [Fintype ι] {p q : ι → ℝ}

/-- Cross entropy equals entropy plus the finite relative-entropy sum whenever the report is
nonzero on the support of the weights. The identity does not require normalization. -/
theorem neg_sum_mul_log_eq_neg_sum_mul_log_add_sum_mul_log_div
    (hsupp : ∀ i, q i = 0 → p i = 0) :
    -(∑ i, p i * log (q i)) =
      -(∑ i, p i * log (p i)) + ∑ i, p i * log (p i / q i) := by
  simp_rw [mul_log_div_of_zero_imp _ _ (hsupp _), sum_sub_distrib]
  abel

/-- Reporting the true nonnegative weights minimizes logarithmic loss among nonnegative reports
of at most the same total mass that are positive on the support of the truth. -/
theorem neg_sum_mul_log_le_neg_sum_mul_log (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hmass : ∑ i, q i ≤ ∑ i, p i) (hsupp : ∀ i, q i = 0 → p i = 0) :
    -(∑ i, p i * log (p i)) ≤ -(∑ i, p i * log (q i)) := by
  rw [neg_sum_mul_log_eq_neg_sum_mul_log_add_sum_mul_log_div hsupp, le_add_iff_nonneg_right]
  have h := sum_mul_log_div_le_of_nonneg (s := univ) (fun i _ ↦ hp i) (fun i _ ↦ hq i)
    (fun i _ ↦ hsupp i)
  refine le_trans (mul_nonneg (sum_nonneg fun i _ ↦ hp i) ?_) h
  rcases (sum_nonneg (s := univ) fun i _ ↦ hq i).eq_or_lt with hQ | hQ
  · simp [← hQ]
  · exact log_nonneg ((one_le_div hQ).2 hmass)

end

/-- The equality case of the **log-sum inequality**: for `a ≥ 0` and `b > 0` on a finset `s`,
`(∑ a) * log ((∑ a) / ∑ b) = ∑ a i * log (a i / b i)` if and only if `a = c * b` on `s` for some
real `c`. -/
theorem sum_mul_log_div_eq_iff (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i) * log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) =
        ∑ i ∈ s, a i * log (a i / b i) ↔
      ∃ c : ℝ, ∀ i ∈ s, a i = c * b i := by
  constructor
  · intro h
    rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simp
    have hB : 0 < ∑ i ∈ s, b i := sum_pos hb ⟨j, hj⟩
    obtain ⟨h₁, h₂⟩ := sum_mul_log_div_eq_mul_jensen (a := a) hb
    rw [h₁, h₂] at h
    have hp := strictConvexOn_mul_log.eq_of_le_map_sum
      (fun i hi ↦ div_pos (hb i hi) hB) (by rw [← sum_div, div_self hB.ne'])
      (fun i hi ↦ Set.mem_Ici.2 (div_nonneg (ha i hi) (hb i hi).le))
      (mul_left_cancel₀ hB.ne' h).ge
    refine ⟨a j / b j, fun i hi ↦ ?_⟩
    rw [hp hj hi, div_mul_cancel₀ _ (hb i hi).ne']
  · rintro ⟨c, hc⟩
    have hA : ∑ i ∈ s, a i = c * ∑ i ∈ s, b i := by
      rw [mul_sum]
      exact sum_congr rfl hc
    have hR : ∑ i ∈ s, a i * log (a i / b i) = c * (∑ i ∈ s, b i) * log c := by
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [hc i hi, mul_div_assoc, div_self (hb i hi).ne', mul_one]
    rw [hA, hR]
    rcases eq_or_ne (∑ i ∈ s, b i) 0 with hB | hB
    · simp [hB]
    · rw [mul_div_assoc, div_self hB, mul_one]

/-- **The Gibbs inequality on the simplex.** For positive weights `w` on a finite type and a point
`y` of the probability simplex, `-log (∑ a, w a) ≤ ∑ a, y a * log (y a / w a)`. -/
theorem neg_log_sum_le_sum_mul_log_div [Fintype κ] {w : κ → ℝ} (hw : ∀ a, 0 < w a) {y : κ → ℝ}
    (hy : y ∈ simplex κ) : -log (∑ a, w a) ≤ ∑ a, y a * log (y a / w a) := by
  have h := sum_mul_log_div_le (s := univ) (fun a _ ↦ (mem_simplex_iff.1 hy).1 a) fun a _ ↦ hw a
  rwa [(mem_simplex_iff.1 hy).2, one_mul, one_div, log_inv] at h

/-- The equality case of the Gibbs inequality on the simplex: for positive weights `w` on a finite
type, a point `y` of the probability simplex satisfies
`∑ a, y a * log (y a / w a) = -log (∑ a, w a)` exactly when it is the normalization of `w`. -/
theorem sum_mul_log_div_eq_neg_log_sum_iff [Fintype κ] {w : κ → ℝ} (hw : ∀ a, 0 < w a)
    {y : κ → ℝ} (hy : y ∈ simplex κ) :
    ∑ a, y a * log (y a / w a) = -log (∑ a, w a) ↔ y = normalizeWeights w := by
  have hy' := mem_simplex_iff.1 hy
  have h := sum_mul_log_div_eq_iff (s := univ) (fun a _ ↦ hy'.1 a) fun a _ ↦ hw a
  rw [hy'.2, one_mul, one_div, log_inv, eq_comm] at h
  rw [h]
  constructor
  · rintro ⟨c, hc⟩
    -- `y = c • w` with `∑ a, y a = 1`, so `c ≠ 0` and scaling does not change the normalization.
    have hy_eq : y = fun a ↦ c * w a := funext fun a ↦ hc a (mem_univ a)
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp [hy_eq] at hy'
    rw [← normalizeWeights_const_mul hc0, ← hy_eq]
    funext a
    rw [normalizeWeights_apply, hy'.2, div_one]
  · rintro rfl
    exact ⟨(∑ b, w b)⁻¹, fun a _ ↦ by rw [normalizeWeights_apply, div_eq_inv_mul]⟩

/-- A sum `∑ i, p i * exp (x i)` with nonnegative weights `p` of nonzero total is positive. -/
theorem sum_mul_exp_pos [Fintype κ] {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i ≠ 0)
    (x : κ → ℝ) : 0 < ∑ i, p i * exp (x i) := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hsum
  exact sum_pos' (fun j _ ↦ mul_nonneg (hp j) (exp_pos _).le)
    ⟨i, mem_univ i, mul_pos ((hp i).lt_of_ne' hi) (exp_pos _)⟩

/-- **Jensen's inequality for the exponential**, in logarithmic form: for a point `p` of the
probability simplex, the `p`-mean of `x` is at most `log (∑ i, p i * exp (x i))`. -/
theorem sum_mul_le_log_sum_mul_exp [Fintype κ] {p : κ → ℝ} (hp : p ∈ simplex κ) (x : κ → ℝ) :
    ∑ i, p i * x i ≤ log (∑ i, p i * exp (x i)) := by
  have hp' := mem_simplex_iff.1 hp
  have h := convexOn_exp.map_sum_le (t := univ) (w := p) (p := x) (fun i _ ↦ hp'.1 i) hp'.2
    fun i _ ↦ Set.mem_univ _
  simp only [smul_eq_mul] at h
  exact (le_log_iff_exp_le ((exp_pos _).trans_le h)).2 h

/-- For a point `p` of the probability simplex,
`log (∑ i, p i * exp (x i))` is at most the mean of `x` under the Gibbs distribution
`normalizeWeights fun i ↦ p i * exp (x i)`. -/
theorem log_sum_mul_exp_le_sum_normalizeWeights_mul [Fintype κ] {p : κ → ℝ}
    (hp : p ∈ simplex κ) (x : κ → ℝ) :
    log (∑ i, p i * exp (x i)) ≤ ∑ i, normalizeWeights (fun j ↦ p j * exp (x j)) i * x i := by
  have hp' := mem_simplex_iff.1 hp
  have hZ := sum_mul_exp_pos hp'.1 (by rw [hp'.2]; exact one_ne_zero) x
  set q := normalizeWeights fun j ↦ p j * exp (x j) with hq
  have hq' := mem_simplex_iff.1 <|
    normalizeWeights_mem_simplex (fun j ↦ mul_nonneg (hp'.1 j) (exp_pos _).le) hZ.ne'
  -- The log-sum inequality for `q` against `p`: both have total mass `1`.
  have h := sum_mul_log_div_le_of_nonneg (s := univ) (a := q) (b := p) (fun i _ ↦ hq'.1 i)
    (fun i _ ↦ hp'.1 i) fun i _ hi ↦ by simp [hq, hi]
  rw [hq'.2, hp'.2, div_one, log_one, mul_zero] at h
  -- Termwise, `q i * log (q i / p i) = q i * x i - q i * log Z`; a zero `p i` gives `0 = 0`.
  have hterm (i : κ) :
      q i * log (q i / p i) = q i * x i - q i * log (∑ j, p j * exp (x j)) := by
    rcases eq_or_ne (p i) 0 with hpi | hpi
    · simp [hq, hpi]
    have hdiv : q i / p i = exp (x i) / ∑ j, p j * exp (x j) := by
      rw [hq, normalizeWeights_apply, mul_div_assoc, mul_div_cancel_left₀ _ hpi]
    rw [hdiv, log_div (exp_ne_zero _) hZ.ne', log_exp, mul_sub]
  rw [sum_congr rfl fun i _ ↦ hterm i, sum_sub_distrib, ← sum_mul, hq'.2, one_mul] at h
  linarith

end TauCeti
