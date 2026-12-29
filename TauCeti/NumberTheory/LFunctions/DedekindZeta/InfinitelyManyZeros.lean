/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed
import TauCeti.NumberTheory.LFunctions.Data.DedekindZeta
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Basic
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Growth
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Nonvanishing
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Factorization
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Nontrivial zeros of the Dedekind zeta function at arbitrarily large heights

For every number field both the completed and the continued Dedekind zeta functions
have infinitely many zeros in the open critical strip. The continued function
`dedekindZetaC` has zeros above any given height in the right half of that strip,
including the critical line. No zero-counting asymptotic is needed.

Hadamard factorization would give at most
exponential growth if the entire function obtained by cancelling the two poles
had only finitely many zeros. The real and complex archimedean factors each
supply at least a factorial up to a geometric factor at positive even integers.
The ideal of norm one supplies a lower bound for the Dirichlet series.
-/

public section

open Complex NumberField NumberField.InfinitePlace Set

namespace TauCeti.LFunctions

variable (K : Type*) [Field K] [NumberField K]

-- Identify the generic entire completion, so its zero-location theorem applies directly.
private theorem dedekindZetaData_entireCompletion :
    (dedekindZetaData K).entireCompletion =
      toMeromorphicNFOn (fun s : ℂ ↦ s * (s - 1) * completedDedekindZeta K s) univ := by
  simp [AnalyticLFunctionData.entireCompletion_def, AnalyticLFunctionData.polarPolynomial_def,
    Finsupp.prod_add_index', pow_add]

/-- **The completed Dedekind zeta function has infinitely many nontrivial zeros.** -/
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
  rw [Set.mem_ofPred_eq] at hs
  have hstrip := (dedekindZetaData_hasFunctionalEquation K).re_mem_Ioo_of_entireCompletion_eq_zero
    (dedekindZetaData_hasMeromorphicContinuation K)
    (fun z hz ↦ by
      rw [dedekindZetaData_entireCompletion]
      exact toMeromorphicNFOn_mul_completedDedekindZeta_ne_zero_of_one_le_re K hz)
    (ρ := s) (by rwa [dedekindZetaData_entireCompletion])
  have hs0 := ne_zero_of_re_pos hstrip.1
  have hs1 : s ≠ 1 := by rintro rfl; simpa using hstrip.2
  rw [toMeromorphicNFOn_mul_completedDedekindZeta_eq K hs0 hs1] at hs
  exact ⟨hstrip, (mul_eq_zero.mp hs).resolve_left (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))⟩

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
theorem exists_lt_im_and_dedekindZetaC_eq_zero (T : ℝ) :
    ∃ s : ℂ, s.re ∈ Ico (1 / 2 : ℝ) 1 ∧ T < s.im ∧ dedekindZetaC K s = 0 := by
  obtain ⟨s, hs, hz, ht⟩ : ∃ s : ℂ, s.re ∈ Ioo (0 : ℝ) 1 ∧
      completedDedekindZeta K s = 0 ∧ T < |s.im| := by
    by_contra! h
    apply infinite_setOf_completedDedekindZeta_eq_zero K
    have horder :=
      (meromorphic_completedDedekindZeta K).exists_meromorphicOrderAt_ne_top_iff_forall.mp
        ⟨1, by simp [meromorphicOrderAt_completedDedekindZeta_one]⟩
    have hfin := MeromorphicOn.divisor_finite_inter_support (f := completedDedekindZeta K)
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).reProdIm
        (isCompact_Icc (a := -T) (b := T))).isBounded (subset_univ _)
    rw [← (meromorphicNFOn_completedDedekindZeta K).zero_set_eq_divisor_support
      (fun z ↦ horder z), univ_inter] at hfin
    exact hfin.subset fun s hs ↦
      ⟨mem_reProdIm.mpr ⟨Ioo_subset_Icc_self hs.1, abs_le.mp (h s hs.1 hs.2)⟩, hs.2⟩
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
