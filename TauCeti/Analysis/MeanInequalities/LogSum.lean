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
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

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
* `TauCeti.sum_mul_log_div_eq_iff`: equality holds if and only if `a i = c * b i` on `s` for
  some real `c`.
* `TauCeti.neg_log_sum_le_sum_mul_log_div`, `TauCeti.sum_mul_log_div_eq_neg_log_sum_iff`: for
  positive weights `w` and a point `y` of the probability simplex,
  `-log (∑ a, w a) ≤ ∑ a, y a * log (y a / w a)`, with equality exactly at the normalized weights
  `TauCeti.normalizeWeights w`. This is the variational characterization of the Gibbs
  distribution `w / ∑ w`.

The proofs are Jensen's inequality for the strictly convex function `x ↦ x * log x`
(`Real.strictConvexOn_mul_log`) with weights `b i / ∑ b` at the points `a i / b i`, and its
equality case `StrictConvexOn.eq_of_le_map_sum`.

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

end TauCeti
