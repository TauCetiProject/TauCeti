/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic
/-!
# All-index certificates for one fixed vector coefficient dictionary

The dictionary belongs to one specified object. Its analytic identification,
expansion, cutoff and whole-tail estimates are supplied independently. This
consumer proves neither their existence nor positivity outside this dictionary.
Prepared by jcguu95@gmail.com, aided by Muse Spark and Codex.
-/
@[expose] public section
namespace TauCeti.VectorCoefficients

/-- A real main term dominates a complex coefficient through a whole-error bound. -/
theorem coefficient_re_nonnegative_of_error (c : ℂ) (M E : ℝ)
    (herror : ‖c - (M : ℂ)‖ ≤ E) (hmain : E ≤ M) : 0 ≤ c.re := by
  have hr := Complex.re_le_norm ((M : ℂ) - c)
  rw [norm_sub_rev] at hr
  simp only [Complex.sub_re, Complex.ofReal_re] at hr
  linarith

/-- An integral complex coefficient with nonnegative real part has a natural witness. -/
theorem coefficient_natural_of_integral_nonnegative (c : ℂ)
    (hint : ∃ z : ℤ, c = (z : ℂ)) (hpos : 0 ≤ c.re) : ∃ a : ℕ, c = (a : ℂ) := by
  obtain ⟨z, rfl⟩ := hint
  have hz : 0 ≤ z := by exact_mod_cast hpos
  refine ⟨z.toNat, ?_⟩
  have he : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
  exact_mod_cast he.symm

/-- A whole-error estimate and independent integrality produce an exact natural witness. -/
theorem coefficient_natural_of_integral_error (c : ℂ) (M E : ℝ)
    (hint : ∃ z : ℤ, c = (z : ℂ))
    (herror : ‖c - (M : ℂ)‖ ≤ E) (hmain : E ≤ M) : ∃ a : ℕ, c = (a : ℂ) :=
  coefficient_natural_of_integral_nonnegative c hint
    (coefficient_re_nonnegative_of_error c M E herror hmain)

/-- Finite grouped remainder bounds include the entire error of the given coefficient. -/
theorem coefficient_error_of_grouped_remainders {κ : Type*} (S : Finset κ)
    (c : ℂ) (M : ℝ) (r : κ → ℂ) (e : κ → ℝ)
    (hidentity : c - (M : ℂ) = ∑ k ∈ S, r k)
    (herror : ∀ k ∈ S, ‖r k‖ ≤ e k) : ‖c - (M : ℂ)‖ ≤ ∑ k ∈ S, e k := by
  rw [hidentity]
  exact (norm_sum_le S r).trans (Finset.sum_le_sum herror)

/-- All retained groups, including cancellation groups, give one exact natural coefficient. -/
theorem coefficient_natural_of_integral_grouped_errors {κ : Type*} (S : Finset κ)
    (c : ℂ) (M : ℝ) (r : κ → ℂ) (e : κ → ℝ)
    (hint : ∃ z : ℤ, c = (z : ℂ))
    (hidentity : c - (M : ℂ) = ∑ k ∈ S, r k)
    (herror : ∀ k ∈ S, ‖r k‖ ≤ e k) (hmain : ∑ k ∈ S, e k ≤ M) :
    ∃ a : ℕ, c = (a : ℂ) :=
  coefficient_natural_of_integral_error c M (∑ k ∈ S, e k) hint
    (coefficient_error_of_grouped_remainders S c M r e hidentity herror) hmain

/-- Exact prefix, pole and tail data in a single fixed vector Laurent dictionary. -/
structure VectorTailCertificate {ι : Type*} (c : ι → ℤ → ℂ) where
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

/-- Every component and every integer degree has a natural coefficient witness. -/
theorem VectorTailCertificate.all_natural {ι : Type*} {c : ι → ℤ → ℂ}
    (s : VectorTailCertificate c) : ∀ i n, ∃ a : ℕ, c i n = (a : ℂ) := by
  intro i n
  by_cases hl : n < s.lower i
  · exact ⟨0, by simpa using s.below i n hl⟩
  by_cases hc : n ≤ s.cutoff i
  · exact s.finitePrefix i n (le_of_not_gt hl) hc
  exact coefficient_natural_of_integral_error (c i n) (s.main i n) (s.error i n)
    (s.tailIntegral i n (lt_of_not_ge hc)) (s.tailError i n (lt_of_not_ge hc))
    (s.tailDominance i n (lt_of_not_ge hc))

/-- Reality is a conclusion for the entire dictionary, including the cutoff boundary. -/
theorem VectorTailCertificate.all_real {ι : Type*} {c : ι → ℤ → ℂ}
    (s : VectorTailCertificate c) : ∀ i n, (c i n).im = 0 := by
  intro i n
  obtain ⟨a, ha⟩ := s.all_natural i n
  simp [ha]

/-- Nonnegativity is a conclusion for every component and every integer degree. -/
theorem VectorTailCertificate.all_nonnegative {ι : Type*} {c : ι → ℤ → ℂ}
    (s : VectorTailCertificate c) : ∀ i n, 0 ≤ (c i n).re := by
  intro i n
  obtain ⟨a, ha⟩ := s.all_natural i n
  simp [ha]

/-- All-index integrality also includes the pole region and the exact prefix. -/
theorem VectorTailCertificate.all_integral {ι : Type*} {c : ι → ℤ → ℂ}
    (s : VectorTailCertificate c) : ∀ i n, ∃ z : ℤ, c i n = (z : ℂ) := by
  intro i n
  obtain ⟨a, ha⟩ := s.all_natural i n
  exact ⟨(a : ℤ), by simpa using ha⟩

/-- A zero grouped main term and zero whole-error bound force exact cancellation. -/
theorem coefficient_eq_zero_of_zero_error (c : ℂ) (h : ‖c - (0 : ℂ)‖ ≤ 0) : c = 0 := by
  simpa using norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg c))

/-- Exact dictionary equality transports certificates without changing their indices. -/
def VectorTailCertificate.transport {ι : Type*} {c d : ι → ℤ → ℂ}
    (s : VectorTailCertificate c) (h : ∀ i n, d i n = c i n) : VectorTailCertificate d where
  lower := s.lower
  cutoff := s.cutoff
  main := s.main
  error := s.error
  below := by intro i n hn; rw [h]; exact s.below i n hn
  finitePrefix := by intro i n hl hc; rw [h]; exact s.finitePrefix i n hl hc
  tailIntegral := by intro i n hn; rw [h]; exact s.tailIntegral i n hn
  tailError := by intro i n hn; rw [h]; exact s.tailError i n hn
  tailDominance := s.tailDominance

/-- A supplier's certificate identifies the coefficients of the SAME independently fixed object. -/
theorem actual_all_natural_of_dictionary_certificate {F ι : Type*}
    (actualCoeff : F → ι → ℤ → ℂ) (f : F) (supplied : ι → ℤ → ℂ)
    (hbinding : ∀ i n, actualCoeff f i n = supplied i n)
    (s : VectorTailCertificate supplied) : ∀ i n, ∃ a : ℕ, actualCoeff f i n = (a : ℂ) :=
  (s.transport hbinding).all_natural

end TauCeti.VectorCoefficients
