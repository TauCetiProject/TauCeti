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

Prefix signs and whole-tail domination imply nonnegative real parts without integrality.
Integer-valued coefficients have zero imaginary part. Exact inclusive
natural prefixes, lower support bounds and independently supplied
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
    (c : ι → ℤ → ℂ) (cutoff : ι → ℤ) (main error : ∀ i n, cutoff i < n → ℝ)
    (hprefix : ∀ i n, n ≤ cutoff i → 0 ≤ (c i n).re)
    (herror : ∀ i n (hn : cutoff i < n),
      ‖c i n - (main i n hn : ℂ)‖ ≤ error i n hn)
    (hdominance : ∀ i n (hn : cutoff i < n), error i n hn ≤ main i n hn) :
    ∀ i n, 0 ≤ (c i n).re := by
  intro i n
  by_cases hc : n ≤ cutoff i
  · exact hprefix i n hc
  have htail : cutoff i < n := lt_of_not_ge hc
  have hr := Complex.re_le_norm ((main i n htail : ℂ) - c i n)
  rw [norm_sub_rev] at hr
  simp only [Complex.sub_re, Complex.ofReal_re] at hr
  linarith [herror i n htail, hdominance i n htail]

/-- Natural-valued coefficients are certified by zeros below `lower`, natural witnesses
on the inclusive prefix, and integer-valued tails with dominating main terms.
Main and error data are defined only on the tail where their laws use them. -/
structure ComplexCoefficientTailCertificate {ι : Type*} (c : ι → ℤ → ℂ) where
  /-- Componentwise lower integer support bound. -/
  lower : ι → ℤ
  /-- Last index checked by the exact prefix, included in that prefix. -/
  cutoff : ι → ℤ
  /-- The main term after any grouping or cancellation treatment. -/
  main : ∀ i n, cutoff i < n → ℝ
  /-- A bound for the entire error, including every ungrouped contribution. -/
  error : ∀ i n, cutoff i < n → ℝ
  /-- Every coefficient strictly below its lower support bound vanishes. -/
  eq_zero_of_lt_lower : ∀ i n, n < lower i → c i n = 0
  /-- Exact natural witnesses at every index of the inclusive finite prefix. -/
  prefix_exists_natCast : ∀ i n, lower i ≤ n → n ≤ cutoff i → ∃ a : ℕ, c i n = (a : ℂ)
  /-- Integrality is independently certified at every later index. -/
  tail_exists_intCast : ∀ i n, cutoff i < n → ∃ z : ℤ, c i n = (z : ℂ)
  /-- The quantified bound applies to the whole error at every later index. -/
  tail_norm_sub_main_le_error : ∀ i n (hn : cutoff i < n),
    ‖c i n - (main i n hn : ℂ)‖ ≤ error i n hn
  /-- The grouped main term dominates the certified error at every later index. -/
  tail_error_le_main : ∀ i n (hn : cutoff i < n), error i n hn ≤ main i n hn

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
  main i n _ := main i n
  error i n _ := ∑ k ∈ groups i n, bound i n k
  eq_zero_of_lt_lower := hbelow
  prefix_exists_natCast := hprefix
  tail_exists_intCast := hintegral
  tail_norm_sub_main_le_error := by
    intro i n hn
    rw [hidentity i n hn]
    exact (norm_sum_le (groups i n) (remainder i n)).trans (Finset.sum_le_sum (hbound i n hn))
  tail_error_le_main := hdominance

/-- Every coefficient of `c` is the cast of an integer. -/
theorem ComplexCoefficientTailCertificate.forall_exists_intCast_eq {ι : Type*}
    {c : ι → ℤ → ℂ} (s : ComplexCoefficientTailCertificate c) :
    ∀ i n, ∃ z : ℤ, c i n = (z : ℂ) := by
  intro i n
  by_cases hl : n < s.lower i
  · exact ⟨0, by simpa using s.eq_zero_of_lt_lower i n hl⟩
  by_cases hc : n ≤ s.cutoff i
  · obtain ⟨a, ha⟩ := s.prefix_exists_natCast i n (le_of_not_gt hl) hc
    exact ⟨(a : ℤ), by simpa using ha⟩
  exact s.tail_exists_intCast i n (lt_of_not_ge hc)
/-- Every coefficient of `c` has nonnegative real part. -/
theorem ComplexCoefficientTailCertificate.forall_re_nonneg {ι : Type*}
    {c : ι → ℤ → ℂ} (s : ComplexCoefficientTailCertificate c) :
    ∀ i n, 0 ≤ (c i n).re := by
  apply coefficient_re_nonneg_of_prefix_and_tail c s.cutoff s.main s.error
  · intro i n hc
    by_cases hl : n < s.lower i
    · simp [s.eq_zero_of_lt_lower i n hl]
    obtain ⟨a, ha⟩ := s.prefix_exists_natCast i n (le_of_not_gt hl) hc
    simp [ha]
  · exact s.tail_norm_sub_main_le_error
  · exact s.tail_error_le_main
/-- Every coefficient of `c` is the cast of a natural number. -/
theorem ComplexCoefficientTailCertificate.forall_exists_natCast_eq {ι : Type*}
    {c : ι → ℤ → ℂ} (s : ComplexCoefficientTailCertificate c) :
    ∀ i n, ∃ a : ℕ, c i n = (a : ℂ) := by
  intro i n
  obtain ⟨z, hz⟩ := s.forall_exists_intCast_eq i n
  have hpos := s.forall_re_nonneg i n
  rw [hz] at hpos
  have hzpos : 0 ≤ z := by exact_mod_cast hpos
  refine ⟨z.toNat, ?_⟩
  rw [hz]
  exact_mod_cast (Int.toNat_of_nonneg hzpos).symm
/-- Every coefficient has zero imaginary part. -/
theorem ComplexCoefficientTailCertificate.forall_im_eq_zero {ι : Type*}
    {c : ι → ℤ → ℂ} (s : ComplexCoefficientTailCertificate c) :
    ∀ i n, (c i n).im = 0 := by
  intro i n
  obtain ⟨z, hz⟩ := s.forall_exists_intCast_eq i n
  simp [hz]
/-- Pointwise equality of coefficient families transports a certificate from `c` to `d`,
keeping its data unchanged. -/
@[expose] def ComplexCoefficientTailCertificate.transport {ι : Type*} {c d : ι → ℤ → ℂ}
    (s : ComplexCoefficientTailCertificate c) (h : ∀ i n, d i n = c i n) :
    ComplexCoefficientTailCertificate d where
  lower := s.lower
  cutoff := s.cutoff
  main := s.main
  error := s.error
  eq_zero_of_lt_lower i n hn := (h i n).trans (s.eq_zero_of_lt_lower i n hn)
  prefix_exists_natCast i n hl hc :=
    (s.prefix_exists_natCast i n hl hc).imp fun _ ha ↦ (h i n).trans ha
  tail_exists_intCast i n hn :=
    (s.tail_exists_intCast i n hn).imp fun _ ha ↦ (h i n).trans ha
  tail_norm_sub_main_le_error i n hn := by
    rw [h i n]
    exact s.tail_norm_sub_main_le_error i n hn
  tail_error_le_main := s.tail_error_le_main


namespace ComplexCoefficientTailCertificate
variable {ι κ : Type*} (c : ι → ℤ → ℂ) (lower cutoff : ι → ℤ)
  (main : ι → ℤ → ℝ) (groups : ι → ℤ → Finset κ)
  (remainder : ι → ℤ → κ → ℂ) (bound : ι → ℤ → κ → ℝ)
  (hbelow : ∀ i n, n < lower i → c i n = 0)
  (hprefix : ∀ i n, lower i ≤ n → n ≤ cutoff i → ∃ a : ℕ, c i n = (a : ℂ))
  (hint : ∀ i n, cutoff i < n → ∃ z : ℤ, c i n = (z : ℂ))
  (hid : ∀ i n, cutoff i < n →
    c i n - (main i n : ℂ) = ∑ k ∈ groups i n, remainder i n k)
  (hb : ∀ i n, cutoff i < n → ∀ k ∈ groups i n,
    ‖remainder i n k‖ ≤ bound i n k)
  (hdom : ∀ i n, cutoff i < n → ∑ k ∈ groups i n, bound i n k ≤ main i n)
/-- The grouped constructor preserves the supplied lower exactly. -/
@[simp] theorem ofGroupedRemainders_lower :
    (ofGroupedRemainders c lower cutoff main groups remainder bound
      hbelow hprefix hint hid hb hdom).lower = lower := by rfl
/-- The grouped constructor preserves the supplied cutoff exactly. -/
@[simp] theorem ofGroupedRemainders_cutoff :
    (ofGroupedRemainders c lower cutoff main groups remainder bound
      hbelow hprefix hint hid hb hdom).cutoff = cutoff := by rfl
/-- The grouped constructor has the supplied main at every tail index. -/
@[simp] theorem ofGroupedRemainders_main (i : ι) (n : ℤ) (hn : cutoff i < n) :
    (ofGroupedRemainders c lower cutoff main groups remainder bound
      hbelow hprefix hint hid hb hdom).main i n
      (by simpa only [ofGroupedRemainders_cutoff] using hn) = main i n := by rfl
/-- The grouped constructor has the supplied error at every tail index. -/
@[simp] theorem ofGroupedRemainders_error (i : ι) (n : ℤ) (hn : cutoff i < n) :
    (ofGroupedRemainders c lower cutoff main groups remainder bound
      hbelow hprefix hint hid hb hdom).error i n
      (by simpa only [ofGroupedRemainders_cutoff] using hn) =
        ∑ k ∈ groups i n, bound i n k := by rfl

/-- All stored numerical data determine the certificate; proof fields are irrelevant. -/
@[ext (iff := false)] theorem ext {ι : Type*} {c : ι → ℤ → ℂ}
    (s t : ComplexCoefficientTailCertificate c) (hl : s.lower = t.lower)
    (hc : s.cutoff = t.cutoff)
    (hm : ∀ i n (hn : s.cutoff i < n), s.main i n hn =
      t.main i n (by simpa only [← hc] using hn))
    (he : ∀ i n (hn : s.cutoff i < n), s.error i n hn =
      t.error i n (by simpa only [← hc] using hn)) : s = t := by
  cases s with
  | mk sl sc sm se sb sp si sE sD =>
    cases t with
    | mk tl tc tm te tb tp ti tE tD =>
      cases hl
      cases hc
      have hmain : sm = tm := by
        funext i n hn
        exact hm i n hn
      have herror : se = te := by
        funext i n hn
        exact he i n hn
      cases hmain
      cases herror
      rfl
variable {ι : Type*} {c d : ι → ℤ → ℂ}
  (s : ComplexCoefficientTailCertificate c) (h : ∀ i n, d i n = c i n)
/-- Equality transport preserves the lower data. -/
@[simp] theorem transport_lower : (s.transport h).lower = s.lower := by
  rfl
/-- Equality transport preserves the cutoff data. -/
@[simp] theorem transport_cutoff : (s.transport h).cutoff = s.cutoff := by
  rfl
/-- Equality transport preserves the dependent main data on the tail. -/
@[simp] theorem transport_main (i : ι) (n : ℤ) (hn : (s.transport h).cutoff i < n) :
    (s.transport h).main i n hn = s.main i n hn := by
  rfl
/-- Equality transport preserves the dependent error data on the tail. -/
@[simp] theorem transport_error (i : ι) (n : ℤ) (hn : (s.transport h).cutoff i < n) :
    (s.transport h).error i n hn = s.error i n hn := by
  rfl
end ComplexCoefficientTailCertificate

end TauCeti
