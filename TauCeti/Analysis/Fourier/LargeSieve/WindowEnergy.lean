/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LargeSieve.Basic
public import TauCeti.MeasureTheory.Integral.SlidingWindow

/-!
# Energy of short sums in the logarithmic coordinate

A window of radius `r` in the frequencies `log n / (2π)` cuts out an integer interval of
length at most `⌈N (1 - exp (-4πr))⌉` among positive integers `n ≤ N`. Each coefficient
occurs in windows for a set of centres of measure `2r`. Together these facts let one
integrate the additive large sieve for these short sums without using the full interval
length `N` in the sieve constant. This is the short-sum energy estimate used with the
Fourier smoothing in Gallagher's hybrid large sieve (P. X. Gallagher, *A large sieve
density estimate near σ = 1*, Invent. Math. 11 (1970), 329–339).
-/

public section

open MeasureTheory

namespace Finset

/-- The additive large sieve for a coefficient set contained in an interval of `H`
consecutive integers. Only coefficients on that set contribute to the energy. -/
theorem sum_norm_sum_fourierChar_sq_le_of_subset_Ico {ι : Type*} (P : Finset ι)
    {S : Finset ℤ} {M : ℤ} {H : ℕ} (hS : S ⊆ Ico M (M + H))
    (a : ℤ → ℂ) (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → δ ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖) :
    ∑ i ∈ P, ‖∑ n ∈ S, a n * (Real.fourierChar ((n : ℝ) * x i) : ℂ)‖ ^ 2 ≤
      ((H : ℝ) + 2 / δ) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  let b (n : ℤ) := if n ∈ S then a n else 0
  have hsum (i : ι) : (∑ n ∈ S, a n * (Real.fourierChar ((n : ℝ) * x i) : ℂ)) =
      ∑ n ∈ Ico M (M + H), b n * (Real.fourierChar ((n : ℝ) * x i) : ℂ) := by
    rw [← sum_subset hS (f := fun n ↦ b n * (Real.fourierChar ((n : ℝ) * x i) : ℂ))]
    · exact sum_congr rfl fun n hn ↦ by simp [b, hn]
    · intro n _ hn
      simp [b, hn]
  have henergy : (∑ n ∈ S, ‖a n‖ ^ 2) = ∑ n ∈ Ico M (M + H), ‖b n‖ ^ 2 := by
    rw [← sum_subset hS (f := fun n ↦ ‖b n‖ ^ 2)]
    · exact sum_congr rfl fun n hn ↦ by simp [b, hn]
    · intro n _ hn
      simp [b, hn]
  simp_rw [hsum, henergy]
  exact P.sum_norm_sum_Ico_fourierChar_sq_le M H b x hδ hsep

private theorem exists_window_subset_Ico (S : Finset ℕ) {N : ℕ}
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ N) (y r : ℝ) :
    let A := S.filter fun n : ℕ ↦ Real.log n / (2 * Real.pi) ∈ Set.Ico (y - r) (y + r)
    let H := ⌈N * (1 - Real.exp (- (4 * Real.pi * r)))⌉₊
    ∃ M : ℤ, A.map Nat.castEmbedding ⊆ Ico M (M + H) := by
  classical
  intro A H
  by_cases hn : A.Nonempty
  · let m := A.min' hn
    have hm : m ∈ A := A.min'_mem hn
    refine ⟨(m : ℤ), fun k hk ↦ ?_⟩
    obtain ⟨n, hn', rfl⟩ := mem_map.mp hk
    simp only [Nat.castEmbedding_apply, mem_Ico]
    have hmn : m ≤ n := A.min'_le n hn'
    refine ⟨by exact_mod_cast hmn, ?_⟩
    obtain ⟨hnS, _, hnright⟩ := mem_filter.mp hn'
    obtain ⟨hmS, hmleft, hmright⟩ := mem_filter.mp hm
    have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hexp : Real.exp (- (4 * Real.pi * r)) * n < m := by
      calc
        _ = Real.exp (-(4 * Real.pi * r) + Real.log n) := by
          rw [Real.exp_add, Real.exp_log (Nat.cast_pos.mpr (hS n hnS).1)]
        _ < Real.exp (Real.log m) := by
          apply Real.exp_lt_exp.mpr
          have hlo := (le_div_iff₀ hpos).mp hmleft
          have hhi := (div_lt_iff₀ hpos).mp hnright
          linarith only [hlo, hhi]
        _ = m := Real.exp_log (Nat.cast_pos.mpr (hS m hmS).1)
    have hexp' : 0 ≤ 1 - Real.exp (- (4 * Real.pi * r)) := by
      have hr : 0 ≤ r := by linarith only [hmleft, hmright]
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    have hlt : ((n - m : ℕ) : ℝ) < N * (1 - Real.exp (- (4 * Real.pi * r))) := by
      rw [Nat.cast_sub hmn]
      calc
        _ < n * (1 - Real.exp (- (4 * Real.pi * r))) := by nlinarith only [hexp]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (hS n hnS).2) hexp'
    have hceil : n - m < H := Nat.lt_ceil.mpr hlt
    omega
  · rw [not_nonempty_iff_eq_empty.mp hn, map_empty]
    exact ⟨0, empty_subset _⟩

/-- Integrated additive energy of short sums over positive integers in a sliding
logarithmic window. The sieve length is the ceiling of `N (1 - exp (-4πr))`, not `N`.
Here `x` is the family of sample phases, and `y` is the moving window centre. -/
theorem integral_sum_norm_sq_multiplicative_short_sums_le {ι : Type*} (P : Finset ι)
    (S : Finset ℕ) {N : ℕ} (hS : ∀ n ∈ S, 0 < n ∧ n ≤ N) (a : ℕ → ℂ) (x : ι → ℝ)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hsep : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → δ ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖) :
    (∫ y : ℝ, ∑ i ∈ P, ‖∑ n ∈ S.filter (fun n : ℕ ↦
      Real.log n / (2 * Real.pi) ∈ Set.Ico (y - r) (y + r)),
        a n * (Real.fourierChar ((n : ℝ) * x i) : ℂ)‖ ^ 2) ≤
      (2 * r * ((⌈N * (1 - Real.exp (- (4 * Real.pi * r)))⌉₊ : ℝ) + 2 / δ)) *
        ∑ n ∈ S, ‖a n‖ ^ 2 := by
  classical
  simpa only [one_mul] using
    P.integral_sum_mul_norm_sum_filter_mem_Ico_sq_le S (fun _ ↦ 1)
      (fun i n ↦ a n * (Real.fourierChar ((n : ℝ) * x i) : ℂ)) (fun n ↦ ‖a n‖ ^ 2)
      (fun n : ℕ ↦ Real.log n / (2 * Real.pi)) hr fun y ↦ by
        simp only [one_mul]
        obtain ⟨M, hM⟩ := exists_window_subset_Ico S hS y r
        simpa only [sum_map, Nat.castEmbedding_apply, Int.toNat_natCast, Int.cast_natCast] using
          P.sum_norm_sum_fourierChar_sq_le_of_subset_Ico hM (fun n ↦ a n.toNat) x hδ hsep

end Finset
