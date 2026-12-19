/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
/-!
# Certificates for integer-indexed complex coefficient families

An exact inclusive prefix, lower support bounds and independently supplied
integrality and whole-error bounds at every later degree give natural-number
coefficients at every degree. Finite grouped remainders construct the whole-error
certificate. No analytic expansion, effective cutoff or error-constant existence
is asserted.
-/
public section
namespace TauCeti



/-- Exact prefix signs and whole-tail domination imply nonnegative real parts at every degree.
Integrality and reality are independent of this implication. -/
theorem coefficient_re_nonneg_of_prefix_and_tail {ι : Type*}
    (c : ι → ℤ → ℂ) (lower cutoff : ι → ℤ) (main error : ι → ℤ → ℝ)
    (hbelow : ∀ i n, n < lower i → c i n = 0)
    (hprefix : ∀ i n, lower i ≤ n → n ≤ cutoff i → 0 ≤ (c i n).re)
    (herror : ∀ i n, cutoff i < n → ‖c i n - (main i n : ℂ)‖ ≤ error i n)
    (hdominance : ∀ i n, cutoff i < n → error i n ≤ main i n) :
    ∀ i n, 0 ≤ (c i n).re := by
  intro i n
  by_cases hl : n < lower i
  · simp [hbelow i n hl]
  by_cases hc : n ≤ cutoff i
  · exact hprefix i n (le_of_not_gt hl) hc
  have htail : cutoff i < n := lt_of_not_ge hc
  have hr := Complex.re_le_norm ((main i n : ℂ) - c i n)
  rw [norm_sub_rev] at hr
  simp only [Complex.sub_re, Complex.ofReal_re] at hr
  linarith [herror i n htail, hdominance i n htail]

/-- Exact prefix, pole and tail data in a single fixed vector Laurent dictionary. -/
structure ComplexCoefficientTailCertificate {ι : Type*} (c : ι → ℤ → ℂ) where
  /-- Componentwise lower integer support bound. -/
  lower : ι → ℤ
  /-- Last index checked by the exact prefix, included in that prefix. -/
  cutoff : ι → ℤ
  /-- The main term after any grouping or cancellation treatment. -/
  main : ι → ℤ → ℝ
  /-- A bound for the entire error, including every ungrouped contribution. -/
  error : ι → ℤ → ℝ
  /-- Every coefficient strictly below its lower support bound vanishes. -/
  below : ∀ i n, n < lower i → c i n = 0
  /-- Exact natural witnesses at every index of the inclusive finite prefix. -/
  finitePrefix : ∀ i n, lower i ≤ n → n ≤ cutoff i → ∃ a : ℕ, c i n = (a : ℂ)
  /-- Integrality is independently certified at every later index. -/
  tailIntegral : ∀ i n, cutoff i < n → ∃ z : ℤ, c i n = (z : ℂ)
  /-- The quantified bound applies to the whole error at every later index. -/
  tailError : ∀ i n, cutoff i < n → ‖c i n - (main i n : ℂ)‖ ≤ error i n
  /-- The grouped main term dominates the certified error at every later index. -/
  tailDominance : ∀ i n, cutoff i < n → error i n ≤ main i n

/-- Finite groups of remainders produce a bound for the whole tail error. -/
def ComplexCoefficientTailCertificate.ofGroupedRemainders {ι κ : Type*}
    (c : ι → ℤ → ℂ) (lower cutoff : ι → ℤ) (main : ι → ℤ → ℝ)
    (groups : ι → ℤ → Finset κ) (remainder : ι → ℤ → κ → ℂ)
    (bound : ι → ℤ → κ → ℝ)
    (hbelow : ∀ i n, n < lower i → c i n = 0)
    (hprefix : ∀ i n, lower i ≤ n → n ≤ cutoff i → ∃ a : ℕ, c i n = (a : ℂ))
    (hintegral : ∀ i n, cutoff i < n → ∃ z : ℤ, c i n = (z : ℂ))
    (hidentity : ∀ i n, cutoff i < n →
      c i n - (main i n : ℂ) = ∑ k ∈ groups i n, remainder i n k)
    (hbound : ∀ i n, cutoff i < n → ∀ k ∈ groups i n,
      ‖remainder i n k‖ ≤ bound i n k)
    (hdominance : ∀ i n, cutoff i < n → ∑ k ∈ groups i n, bound i n k ≤ main i n) :
    ComplexCoefficientTailCertificate c where
  lower := lower
  cutoff := cutoff
  main := main
  error i n := ∑ k ∈ groups i n, bound i n k
  below := hbelow
  finitePrefix := hprefix
  tailIntegral := hintegral
  tailError := by
    intro i n hn
    rw [hidentity i n hn]
    exact (norm_sum_le (groups i n) (remainder i n)).trans (Finset.sum_le_sum (hbound i n hn))
  tailDominance := hdominance

/-- Every component and every integer degree has a natural coefficient witness. -/
theorem ComplexCoefficientTailCertificate.all_natural {ι : Type*} {c : ι → ℤ → ℂ}
    (s : ComplexCoefficientTailCertificate c) : ∀ i n, ∃ a : ℕ, c i n = (a : ℂ) := by
  intro i n
  by_cases hl : n < s.lower i
  · exact ⟨0, by simpa using s.below i n hl⟩
  by_cases hc : n ≤ s.cutoff i
  · exact s.finitePrefix i n (le_of_not_gt hl) hc
  have htail : s.cutoff i < n := lt_of_not_ge hc
  obtain ⟨z, hz⟩ := s.tailIntegral i n htail
  have hr := Complex.re_le_norm ((s.main i n : ℂ) - c i n)
  rw [norm_sub_rev] at hr
  simp only [Complex.sub_re, Complex.ofReal_re] at hr
  have hpos : 0 ≤ (c i n).re := by
    linarith [s.tailError i n htail, s.tailDominance i n htail]
  have hzpos : 0 ≤ z := by
    rw [hz] at hpos
    have hzreal : 0 ≤ (z : ℝ) := by simpa only [Complex.intCast_re] using hpos
    exact_mod_cast hzreal
  refine ⟨z.toNat, ?_⟩
  rw [hz]
  have he : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hzpos
  simpa only [Int.cast_natCast] using congrArg (fun t : ℤ ↦ (t : ℂ)) he.symm

/-- Reality is a conclusion for the entire dictionary, including the cutoff boundary. -/
theorem ComplexCoefficientTailCertificate.all_real {ι : Type*} {c : ι → ℤ → ℂ}
    (s : ComplexCoefficientTailCertificate c) : ∀ i n, (c i n).im = 0 := by
  intro i n
  obtain ⟨a, ha⟩ := s.all_natural i n
  simp [ha]

/-- Nonnegativity is a conclusion for every component and every integer degree. -/
theorem ComplexCoefficientTailCertificate.all_nonnegative {ι : Type*} {c : ι → ℤ → ℂ}
    (s : ComplexCoefficientTailCertificate c) : ∀ i n, 0 ≤ (c i n).re := by
  intro i n
  obtain ⟨a, ha⟩ := s.all_natural i n
  simp [ha]

/-- All-index integrality also includes the pole region and the exact prefix. -/
theorem ComplexCoefficientTailCertificate.all_integral {ι : Type*} {c : ι → ℤ → ℂ}
    (s : ComplexCoefficientTailCertificate c) : ∀ i n, ∃ z : ℤ, c i n = (z : ℂ) := by
  intro i n
  obtain ⟨a, ha⟩ := s.all_natural i n
  exact ⟨(a : ℤ), by simpa using ha⟩

/-- Exact dictionary equality transports certificates without changing their indices. -/
def ComplexCoefficientTailCertificate.transport {ι : Type*} {c d : ι → ℤ → ℂ}
    (s : ComplexCoefficientTailCertificate c) (h : ∀ i n, d i n = c i n) :
    ComplexCoefficientTailCertificate d where
  lower := s.lower
  cutoff := s.cutoff
  main := s.main
  error := s.error
  below := by intro i n hn; rw [h]; exact s.below i n hn
  finitePrefix := by intro i n hl hc; rw [h]; exact s.finitePrefix i n hl hc
  tailIntegral := by intro i n hn; rw [h]; exact s.tailIntegral i n hn
  tailError := by intro i n hn; rw [h]; exact s.tailError i n hn
  tailDominance := s.tailDominance

end TauCeti
