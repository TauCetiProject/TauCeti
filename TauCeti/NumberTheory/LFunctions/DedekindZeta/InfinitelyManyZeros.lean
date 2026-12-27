/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Growth
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Nonvanishing
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Factorization
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Nontrivial zeros of the Dedekind zeta function at arbitrarily large heights

For every number field the completed Dedekind zeta function has infinitely many
zeros in the open critical strip. In fact, there are zeros above any given height
in the closed right half of the strip. No zero-counting asymptotic is needed.

As for the Riemann zeta function, Hadamard factorization would give at most
exponential growth if the entire function obtained by cancelling the two poles
had only finitely many zeros. The real and complex archimedean factors each
supply at least a factorial up to a geometric factor at positive even integers.
The ideal of norm one supplies a lower bound for the Dirichlet series.
-/

public section

open Complex NumberField NumberField.InfinitePlace Set
open scoped Nat

namespace TauCeti.LFunctions

variable (K : Type*) [Field K] [NumberField K]

/-- The entire function obtained from `Λ_K` by cancelling its poles has
at least factorial growth up to a geometric factor at positive even integers. -/
theorem factorial_div_pow_le_norm_toMeromorphicNFOn_mul_completedDedekindZeta (n : ℕ) :
    (n ! : ℝ) / (Real.pi ^ nrRealPlaces K * ((2 * Real.pi) ^ 2) ^ nrComplexPlaces K) ^
      (n + 1) ≤ ‖toMeromorphicNFOn (fun s : ℂ ↦ s * (s - 1) * completedDedekindZeta K s)
        univ (2 * n + 2)‖ := by
  have hs : (1 : ℝ) < 2 * n + 2 := by linarith [n.cast_nonneg (α := ℝ)]
  have hs0 : (2 * n + 2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 2 ≠ 0)
  have hs1 : (2 * n + 2 : ℂ) ≠ 1 := by exact_mod_cast (by omega : 2 * n + 2 ≠ 1)
  have hpoly : 1 ≤ ‖(2 * n + 2 : ℂ) * (2 * n + 2 - 1)‖ := by
    rw [norm_mul]
    apply one_le_mul_of_one_le_of_one_le
    · exact le_trans (by simpa using hs.le) (re_le_norm _)
    · apply le_trans _ (re_le_norm _)
      simp only [sub_re, add_re, mul_re, re_ofNat, natCast_re, im_ofNat, zero_mul,
        sub_zero, one_re]
      linarith [n.cast_nonneg (α := ℝ)]
  have hζ : 1 ≤ ‖dedekindZeta K (2 * n + 2)‖ := by
    have h := sum_absNorm_rpow_neg_le_dedekindZeta_re (K := K) hs {⊤}
    simpa using h.trans (re_le_norm _)
  have hd : 1 ≤ ‖((|discr K| : ℤ) : ℂ) ^ ((2 * n + 2 : ℂ) / 2)‖ := by
    rw [show (2 * n + 2 : ℂ) / 2 = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
      cpow_natCast, norm_pow, norm_intCast]
    apply one_le_pow₀
    rw [Int.cast_abs, abs_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |discr K| from abs_discr_pos K)
  rw [toMeromorphicNFOn_mul_completedDedekindZeta_eq K hs0 hs1,
    completedDedekindZeta_eq_mul_dedekindZeta K (by simpa using hs), norm_mul,
    norm_mul _ (dedekindZeta K _), mul_assoc _ (Gammaℝ _ ^ _), norm_mul _ (_ * _),
    norm_mul (Gammaℝ _ ^ _), norm_pow, norm_pow]
  have hfac : (n ! : ℝ) ≤ (n ! : ℝ) ^ (nrRealPlaces K + nrComplexPlaces K) :=
    le_self_pow₀ (by exact_mod_cast Nat.factorial_pos n)
      (nrRealPlaces_add_nrComplexPlaces_pos K).ne'
  refine (div_le_div_of_nonneg_right hfac (by positivity)).trans
    ((factorial_pow_div_pow_le_norm_Gammaℝ_mul_Gammaℂ _ _ n).trans ?_)
  exact le_trans (le_mul_of_one_le_left (by positivity) hd)
    ((le_mul_of_one_le_right (by positivity) hζ).trans
      (le_mul_of_one_le_left (by positivity) hpoly))

/-- The functional equation holds for the entire function obtained by
cancelling the poles, including at the two repaired points. -/
@[simp]
theorem toMeromorphicNFOn_mul_completedDedekindZeta_one_sub (s : ℂ) :
    toMeromorphicNFOn (fun z : ℂ ↦ z * (z - 1) * completedDedekindZeta K z) univ (1 - s) =
      toMeromorphicNFOn (fun z : ℂ ↦ z * (z - 1) * completedDedekindZeta K z) univ s := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rcases eq_or_ne s 1 with rfl | hs1
  · simp
  rw [toMeromorphicNFOn_mul_completedDedekindZeta_eq K (sub_ne_zero.mpr hs1.symm)
    (by simpa using hs0), toMeromorphicNFOn_mul_completedDedekindZeta_eq K hs0 hs1,
    completedDedekindZeta_one_sub]
  ring

/-- **The completed Dedekind zeta function has infinitely many nontrivial zeros.**
At every one of these zeros the continued Dedekind zeta function also vanishes. -/
theorem infinite_setOf_completedDedekindZeta_eq_zero :
    {s : ℂ | s.re ∈ Ioo (0 : ℝ) 1 ∧ completedDedekindZeta K s = 0}.Infinite := by
  have ho := orderLE_toMeromorphicNFOn_mul_completedDedekindZeta K
  refine (ho.infinite_setOf_eq_zero_of_factorial_le
    (K := Real.pi ^ nrRealPlaces K * ((2 * Real.pi) ^ 2) ^ nrComplexPlaces K)
    (by norm_num) (differentiable_toMeromorphicNFOn_mul_completedDedekindZeta K) ?_).mono ?_
  · intro n _
    rw [mul_comm, ← div_le_iff₀ (by positivity)]
    exact factorial_div_pow_le_norm_toMeromorphicNFOn_mul_completedDedekindZeta K n
  intro s hs
  have hu := re_lt_one_of_toMeromorphicNFOn_mul_completedDedekindZeta_eq_zero K hs
  have hl : 0 < s.re := by
    have h : (1 - s).re < 1 :=
      re_lt_one_of_toMeromorphicNFOn_mul_completedDedekindZeta_eq_zero K (by
        rw [toMeromorphicNFOn_mul_completedDedekindZeta_one_sub]
        exact hs)
    simpa using h
  have hs0 := ne_zero_of_re_pos hl
  have hs1 : s ≠ 1 := by rintro rfl; simp at hu
  change toMeromorphicNFOn _ _ s = 0 at hs
  rw [toMeromorphicNFOn_mul_completedDedekindZeta_eq K hs0 hs1] at hs
  exact ⟨⟨hl, hu⟩, (mul_eq_zero.mp hs).resolve_left (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))⟩

/-- **The Dedekind zeta function has infinitely many nontrivial zeros.** -/
theorem infinite_setOf_dedekindZetaC_eq_zero :
    {s : ℂ | s.re ∈ Ioo (0 : ℝ) 1 ∧ dedekindZetaC K s = 0}.Infinite := by
  apply (infinite_setOf_completedDedekindZeta_eq_zero K).mono
  intro s hs
  refine ⟨hs.1, ?_⟩
  have hs1 : s ≠ 1 := by rintro rfl; simpa using hs.1.2
  rw [dedekindZetaC_eq_mul_completedDedekindZeta K (ne_zero_of_re_pos hs.1.1) hs1,
    hs.2, mul_zero]

open scoped ComplexConjugate in
/-- **The Dedekind zeta function has nontrivial zeros at arbitrarily large heights,**
even when restricted to the right half of the critical strip. The critical line
is included. -/
theorem exists_dedekindZetaC_eq_zero_of_lt_im (T : ℝ) :
    ∃ s : ℂ, s.re ∈ Ico (1 / 2 : ℝ) 1 ∧ T < s.im ∧ dedekindZetaC K s = 0 := by
  obtain ⟨s, hs, hz, ht⟩ : ∃ s : ℂ, s.re ∈ Ioo (0 : ℝ) 1 ∧
      completedDedekindZeta K s = 0 ∧ T < |s.im| := by
    by_contra! h
    apply infinite_setOf_completedDedekindZeta_eq_zero K
    have hfin := MeromorphicOn.divisor_finite_inter_support (f := dedekindZetaC K)
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).reProdIm
        (isCompact_Icc (a := -T) (b := T))).isBounded (subset_univ _)
    refine hfin.subset fun s hs ↦ ?_
    have hs1 : s ≠ 1 := by rintro rfl; simpa using hs.1.2
    refine ⟨mem_reProdIm.mpr ⟨Ioo_subset_Icc_self hs.1, abs_le.mp (h s hs.1 hs.2)⟩, ?_⟩
    apply ne_of_gt
    rw [MeromorphicOn.zero_lt_divisor_iff_of_analyticAt
      (meromorphicOn_univ.mpr (meromorphic_dedekindZetaC K)) (analyticAt_dedekindZetaC K hs1)
      (mem_univ s) (meromorphicOrderAt_dedekindZetaC_ne_top K s),
      dedekindZetaC_eq_mul_completedDedekindZeta K (ne_zero_of_re_pos hs.1.1) hs1, hs.2,
      mul_zero]
  obtain ⟨w, hw, hwz, hwt⟩ : ∃ w : ℂ, w.re ∈ Ico (1 / 2 : ℝ) 1 ∧
      completedDedekindZeta K w = 0 ∧ T < |w.im| := by
    rcases le_total (1 / 2) s.re with h | h
    · exact ⟨s, ⟨h, hs.2⟩, hz, ht⟩
    · refine ⟨1 - s, ⟨?_, ?_⟩, by rwa [completedDedekindZeta_one_sub], by simpa using ht⟩
      · simp only [sub_re, one_re]
        linarith
      · simpa using hs.1
  have hw0 := ne_zero_of_re_pos (lt_of_lt_of_le (by norm_num) hw.1)
  have hw1 : w ≠ 1 := by rintro rfl; simpa using hw.2
  have he : dedekindZetaC K w = 0 := by
    rw [dedekindZetaC_eq_mul_completedDedekindZeta K hw0 hw1, hwz, mul_zero]
  rcases lt_abs.mp hwt with h | h
  · exact ⟨w, hw, h, he⟩
  · exact ⟨conj w, by simpa using hw, by simpa using h, by simp [he]⟩

end TauCeti.LFunctions
