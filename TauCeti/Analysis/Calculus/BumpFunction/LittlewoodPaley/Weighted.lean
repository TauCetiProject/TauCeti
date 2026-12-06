/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley
import Mathlib.Algebra.Order.Chebyshev

/-!
# Power-weighted sums of squares of Littlewood–Paley cutoffs

Let `φ` be a bump function on a real normed space, with Littlewood–Paley cutoffs
`ψⱼ = φ (2^{-j} ·) - φ (2^{1-j} ·)`, `j ∈ ℤ` (`ContDiffBump.littlewoodPaley`). The cutoff `ψⱼ` is
supported where `‖ξ‖ ≈ 2^j`, so on its support every real power `(2^j)^s` is comparable to
`‖ξ‖^s`, with constants depending only on `φ` and `s`
(`ContDiffBump.exists_rpow_le_mul_rpow_and_rpow_le_mul_rpow_of_littlewoodPaley_ne_zero`).
Since at most boundedly many cutoffs are nonzero at a point, and they sum to `1` away from the
origin, the power-weighted sum of squares is comparable to the power itself:

`c ‖ξ‖^{2s} ≤ ∑ⱼ ((2^j)^s ψⱼ ξ)² ≤ C ‖ξ‖^{2s}`

for every `ξ ≠ 0` (`ContDiffBump.exists_tsum_rpow_mul_littlewoodPaley_sq_le`,
`ContDiffBump.exists_rpow_sq_le_mul_tsum_rpow_mul_littlewoodPaley_sq`), the sum having only finitely
many nonzero terms (`ContDiffBump.summable_rpow_mul_littlewoodPaley_sq`). At `s = 0` this says that
the sum of squares `∑ⱼ ψⱼ ξ ²` is bounded above and away from `0` off the origin.

On the Fourier side this is the pointwise statement behind the equivalence of the
Littlewood–Paley form `(∑ⱼ 2^{2js} ‖Pⱼ f‖₂²)^{1/2}` of the homogeneous Sobolev norm with the
Fourier-side seminorm `‖ ‖2πξ‖ˢ 𝓕 f ‖₂`
(`TauCeti.Analysis.Fourier.LittlewoodPaley.HomogeneousSobolev`).

## References

* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Section 2.4 (homogeneous Besov spaces, `\dot B^s_{2,2} = \dot H^s`).
-/

public section

open Metric

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  (φ : ContDiffBump (0 : E))

/-- **The scale of a cutoff.** There is `C`, depending only on `φ` and `s`, such that
`(2^j)^s ≤ C ‖ξ‖^s` and `‖ξ‖^s ≤ C (2^j)^s` wherever `ψⱼ ξ ≠ 0`: the cutoff `ψⱼ` is supported in
the annulus `2^{j-1} φ.rIn ≤ ‖ξ‖ ≤ 2^j φ.rOut`. -/
theorem exists_rpow_le_mul_rpow_and_rpow_le_mul_rpow_of_littlewoodPaley_ne_zero (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℤ) (ξ : E), φ.littlewoodPaley j ξ ≠ 0 →
      ((2 : ℝ) ^ j) ^ s ≤ C * ‖ξ‖ ^ s ∧ ‖ξ‖ ^ s ≤ C * ((2 : ℝ) ^ j) ^ s := by
  have hA0 : 0 ≤ φ.rOut⁻¹ ^ s + (2 / φ.rIn) ^ s :=
    add_nonneg (Real.rpow_nonneg (inv_pos.2 φ.rOut_pos).le s)
      (Real.rpow_nonneg (div_pos two_pos φ.rIn_pos).le s)
  have hB0 : 0 ≤ (φ.rIn / 2) ^ s + φ.rOut ^ s :=
    add_nonneg (Real.rpow_nonneg (div_pos φ.rIn_pos two_pos).le s)
      (Real.rpow_nonneg φ.rOut_pos.le s)
  refine ⟨(φ.rOut⁻¹ ^ s + (2 / φ.rIn) ^ s) + ((φ.rIn / 2) ^ s + φ.rOut ^ s),
    add_nonneg hA0 hB0, fun j ξ hψ ↦ ?_⟩
  have h2j : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  -- On the support of `ψⱼ`, `2^{j-1} φ.rIn < ‖ξ‖ < 2^j φ.rOut`.
  have hlo : 2 ^ (j - 1) * φ.rIn < ‖ξ‖ :=
    not_le.1 fun h ↦ hψ (φ.littlewoodPaley_eq_zero_of_norm_le h)
  have hhi : ‖ξ‖ < 2 ^ j * φ.rOut :=
    not_le.1 fun h ↦ hψ (φ.littlewoodPaley_eq_zero_of_le_norm h)
  have hξ : 0 < ‖ξ‖ := (mul_pos (zpow_pos two_pos _) φ.rIn_pos).trans hlo
  rw [zpow_sub_one₀ two_ne_zero] at hlo
  have hx₁ : φ.rOut⁻¹ ≤ 2 ^ j / ‖ξ‖ := by
    rw [le_div_iff₀ hξ, inv_mul_le_iff₀ φ.rOut_pos, mul_comm]
    exact hhi.le
  have hx₂ : 2 ^ j / ‖ξ‖ ≤ 2 / φ.rIn := by
    rw [div_le_div_iff₀ hξ φ.rIn_pos]
    linarith
  have hy₁ : φ.rIn / 2 ≤ ‖ξ‖ / 2 ^ j := by
    rw [div_le_div_iff₀ two_pos h2j]
    linarith
  have hy₂ : ‖ξ‖ / 2 ^ j ≤ φ.rOut := by
    rw [div_le_iff₀ h2j, mul_comm]
    exact hhi.le
  -- A power of a number between two positive bounds is at most the sum of the powers of the
  -- bounds, whatever the sign of `s`.
  have key {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) : x ^ s ≤ a ^ s + b ^ s := by
    rcases le_total 0 s with hs | hs
    · exact (Real.rpow_le_rpow (ha.le.trans hax) hxb hs).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg ha.le s))
    · exact (Real.rpow_le_rpow_of_nonpos ha hax hs).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (ha.le.trans (hax.trans hxb)) s))
  have hA := key (inv_pos.2 φ.rOut_pos) hx₁ hx₂
  have hB := key (div_pos φ.rIn_pos two_pos) hy₁ hy₂
  have hξs := Real.rpow_nonneg hξ.le s
  have h2js := Real.rpow_nonneg h2j.le s
  constructor
  · calc ((2 : ℝ) ^ j) ^ s = (2 ^ j / ‖ξ‖) ^ s * ‖ξ‖ ^ s := by
          rw [← Real.mul_rpow (div_nonneg h2j.le hξ.le) hξ.le, div_mul_cancel₀ _ hξ.ne']
      _ ≤ (φ.rOut⁻¹ ^ s + (2 / φ.rIn) ^ s) * ‖ξ‖ ^ s := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB0) hξs
  · calc ‖ξ‖ ^ s = (‖ξ‖ / 2 ^ j) ^ s * ((2 : ℝ) ^ j) ^ s := by
          rw [← Real.mul_rpow (div_nonneg hξ.le h2j.le) h2j.le, div_mul_cancel₀ _ h2j.ne']
      _ ≤ ((φ.rIn / 2) ^ s + φ.rOut ^ s) * ((2 : ℝ) ^ j) ^ s := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA0) h2js

/-- At a point `ξ`, only the cutoffs indexed by a finite set of integers can be nonzero, and, after
discarding the others, that set is one on which every cutoff is nonzero. -/
private theorem exists_finset_littlewoodPaley_eq_zero (ξ : E) :
    ∃ t : Finset ℤ, (∀ j ∉ t, φ.littlewoodPaley j ξ = 0) ∧ ∀ j ∈ t, φ.littlewoodPaley j ξ ≠ 0 := by
  obtain ⟨t, ht⟩ : ∃ t : Finset ℤ, ∀ j ∉ t, φ.littlewoodPaley j ξ = 0 := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · exact ⟨∅, fun j _ ↦ φ.littlewoodPaley_apply_zero j⟩
    · exact (φ.exists_finset_eventually_littlewoodPaley_eq_zero hξ).imp fun _ h ↦ h.self_of_nhds
  refine ⟨t.filter fun j ↦ φ.littlewoodPaley j ξ ≠ 0, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hjt : j ∈ t
    · by_contra h
      exact hj (Finset.mem_filter.2 ⟨hjt, h⟩)
    · exact ht j hjt
  · exact (Finset.mem_filter.1 hj).2

/-- At every point only finitely many of the weighted squares `((2^j)^s ψⱼ ξ)²` are nonzero, so
they are summable. -/
theorem summable_rpow_mul_littlewoodPaley_sq (s : ℝ) (ξ : E) :
    Summable fun j : ℤ ↦ (((2 : ℝ) ^ j) ^ s * φ.littlewoodPaley j ξ) ^ 2 := by
  obtain ⟨t, ht, -⟩ := φ.exists_finset_littlewoodPaley_eq_zero ξ
  exact summable_of_ne_finset_zero fun j hj ↦ by rw [ht j hj, mul_zero, sq, zero_mul]

/-- **Upper bound for the power-weighted sum of squares.** There is `C`, depending only on `φ` and
`s`, such that `∑ⱼ ((2^j)^s ψⱼ ξ)² ≤ C (‖ξ‖^s)²` for every `ξ`. -/
theorem exists_tsum_rpow_mul_littlewoodPaley_sq_le (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : E,
      ∑' j : ℤ, (((2 : ℝ) ^ j) ^ s * φ.littlewoodPaley j ξ) ^ 2 ≤ C * (‖ξ‖ ^ s) ^ 2 := by
  obtain ⟨A, -, hA⟩ :=
    φ.exists_rpow_le_mul_rpow_and_rpow_le_mul_rpow_of_littlewoodPaley_ne_zero s
  obtain ⟨L, hL⟩ := φ.exists_sum_sq_littlewoodPaley_le
  refine ⟨A ^ 2 * L, by positivity, fun ξ ↦ ?_⟩
  obtain ⟨t, ht, -⟩ := φ.exists_finset_littlewoodPaley_eq_zero ξ
  rw [tsum_eq_sum fun j hj ↦ by rw [ht j hj, mul_zero, sq, zero_mul]]
  -- Each nonzero term is at most `A² (‖ξ‖^s)² ψⱼ ξ ²`, and the squares `ψⱼ ξ ²` sum to at most `L`.
  calc ∑ j ∈ t, (((2 : ℝ) ^ j) ^ s * φ.littlewoodPaley j ξ) ^ 2
      ≤ ∑ j ∈ t, A ^ 2 * (‖ξ‖ ^ s) ^ 2 * φ.littlewoodPaley j ξ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rcases eq_or_ne (φ.littlewoodPaley j ξ) 0 with h | h
        · rw [h]
          simp
        rw [mul_pow, ← mul_pow A]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (Real.rpow_nonneg (zpow_pos two_pos j).le s) (hA j ξ h).1 2) (sq_nonneg _)
    _ = A ^ 2 * (‖ξ‖ ^ s) ^ 2 * ∑ j ∈ t, φ.littlewoodPaley j ξ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ A ^ 2 * (‖ξ‖ ^ s) ^ 2 * L := by gcongr; exact hL t ξ
    _ = A ^ 2 * L * (‖ξ‖ ^ s) ^ 2 := by ring

/-- **Lower bound for the power-weighted sum of squares.** There is `C`, depending only on `φ` and
`s`, such that `(‖ξ‖^s)² ≤ C ∑ⱼ ((2^j)^s ψⱼ ξ)²` for every `ξ ≠ 0`. The cutoffs sum to `1` there,
and at most boundedly many of them are nonzero. -/
theorem exists_rpow_sq_le_mul_tsum_rpow_mul_littlewoodPaley_sq (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : E, ξ ≠ 0 →
      (‖ξ‖ ^ s) ^ 2 ≤ C * ∑' j : ℤ, (((2 : ℝ) ^ j) ^ s * φ.littlewoodPaley j ξ) ^ 2 := by
  obtain ⟨B, -, hB⟩ :=
    φ.exists_rpow_le_mul_rpow_and_rpow_le_mul_rpow_of_littlewoodPaley_ne_zero s
  obtain ⟨N, hN⟩ := φ.exists_card_filter_littlewoodPaley_ne_zero_le
  refine ⟨B ^ 2 * N, by positivity, fun ξ hξ ↦ ?_⟩
  obtain ⟨t, ht, ht'⟩ := φ.exists_finset_littlewoodPaley_eq_zero ξ
  rw [tsum_eq_sum fun j hj ↦ by rw [ht j hj, mul_zero, sq, zero_mul]]
  have hcard : t.card ≤ N := by
    have h := hN t ξ
    rwa [Finset.filter_true_of_mem ht'] at h
  have hsum : ∑ j ∈ t, φ.littlewoodPaley j ξ = 1 :=
    (hasSum_sum_of_ne_finset_zero ht).unique (φ.hasSum_littlewoodPaley hξ)
  -- `‖ξ‖^s = ∑ⱼ ψⱼ ξ ‖ξ‖^s`, each term is at most `B |(2^j)^s ψⱼ ξ|`, and there are at most `N`
  -- terms.
  have hle : ‖ξ‖ ^ s ≤ ∑ j ∈ t, B * |((2 : ℝ) ^ j) ^ s * φ.littlewoodPaley j ξ| :=
    calc ‖ξ‖ ^ s = ∑ j ∈ t, φ.littlewoodPaley j ξ * ‖ξ‖ ^ s := by
          rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ j ∈ t, |φ.littlewoodPaley j ξ| * ‖ξ‖ ^ s :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (le_abs_self _)
            (Real.rpow_nonneg (norm_nonneg ξ) s)
      _ ≤ ∑ j ∈ t, |φ.littlewoodPaley j ξ| * (B * ((2 : ℝ) ^ j) ^ s) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hB j ξ (ht' j hj)).2
            (abs_nonneg _)
      _ = ∑ j ∈ t, B * |((2 : ℝ) ^ j) ^ s * φ.littlewoodPaley j ξ| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (zpow_pos two_pos j).le s)]
          ring
  calc (‖ξ‖ ^ s) ^ 2
      ≤ (∑ j ∈ t, B * |((2 : ℝ) ^ j) ^ s * φ.littlewoodPaley j ξ|) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg ξ) s) hle 2
    _ = B ^ 2 * (∑ j ∈ t, |((2 : ℝ) ^ j) ^ s * φ.littlewoodPaley j ξ|) ^ 2 := by
        rw [← Finset.mul_sum, mul_pow]
    _ ≤ B ^ 2 * (t.card * ∑ j ∈ t, |((2 : ℝ) ^ j) ^ s * φ.littlewoodPaley j ξ| ^ 2) := by
        gcongr
        exact sq_sum_le_card_mul_sum_sq
    _ ≤ B ^ 2 * N * ∑ j ∈ t, (((2 : ℝ) ^ j) ^ s * φ.littlewoodPaley j ξ) ^ 2 := by
        simp only [sq_abs, mul_assoc]
        gcongr

end ContDiffBump
