/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import Mathlib.Analysis.Complex.Order
public import TauCeti.Analysis.Complex.Basic
/-!
# Certificates for integer-indexed complex coefficient families

These certificates certify that modular-form expansion coefficients are natural numbers
from an exact finite computation and an independently proved analytic tail estimate.
The resulting all-index natural coefficient witnesses can be consumed by formal or analytic
expansion comparisons. Prefix signs and whole-tail domination imply nonnegative real parts
without integrality; together with an independent reality hypothesis they give `0 ≤ c i n` in
the standard partial order on `ℂ`, and together with independent integrality at every index they
give natural-number coefficients.
Integer-valued coefficients have zero imaginary part. Exact inclusive
natural prefixes, lower support bounds and independently supplied
integrality and whole-error bounds dominated by the main term at every later index give
natural-number coefficients at every index. Finite grouped remainders construct the whole-error
certificate. No analytic expansion, effective cutoff or error-constant existence
is asserted.
-/
public section
namespace TauCeti

/-- Sign data for complex coefficient families, with no integrality witnesses.
The inclusive prefix supplies only nonnegative real parts; the tail bounds control the
whole error. No reality, cutoff existence or analytic expansion is asserted. -/
structure ComplexCoefficientSignCertificate {ι : Type*} (c : ι → ℤ → ℂ) where
  /-- Componentwise lower support bound. -/
  lower : ι → ℤ
  /-- Last index of the inclusive prefix. -/
  cutoff : ι → ℤ
  /-- Main term on the tail. -/
  main : ∀ i n, cutoff i < n → ℝ
  /-- Bound for the whole error on the tail. -/
  error : ∀ i n, cutoff i < n → ℝ
  /-- Vanishing below the support bound. -/
  eq_zero_of_lt_lower : ∀ i n, n < lower i → c i n = 0
  /-- Sign witnesses on the inclusive prefix. -/
  prefix_re_nonneg : ∀ i n, lower i ≤ n → n ≤ cutoff i → 0 ≤ (c i n).re
  /-- The main-term approximation bounds the whole error. -/
  tail_norm_sub_main_le_error : ∀ i n (hn : cutoff i < n),
    ‖c i n - (main i n hn : ℂ)‖ ≤ error i n hn
  /-- Main-term domination holds at every tail index. -/
  tail_error_le_main : ∀ i n (hn : cutoff i < n), error i n hn ≤ main i n hn

/-- Sign data alone give nonnegative real parts at all integer indices. -/
theorem ComplexCoefficientSignCertificate.forall_re_nonneg {ι : Type*}
    {c : ι → ℤ → ℂ} (s : ComplexCoefficientSignCertificate c) :
    ∀ i n, 0 ≤ (c i n).re := by
  intro i n
  by_cases hc : n ≤ s.cutoff i
  · by_cases hl : n < s.lower i
    · simp [s.eq_zero_of_lt_lower i n hl]
    exact s.prefix_re_nonneg i n (le_of_not_gt hl) hc
  exact Complex.re_nonneg_of_norm_sub_ofReal_le
    ((s.tail_norm_sub_main_le_error i n (lt_of_not_ge hc)).trans
      (s.tail_error_le_main i n (lt_of_not_ge hc)))

open scoped ComplexOrder in
/-- Sign data together with an independent reality hypothesis give nonnegative coefficients in
the standard partial order on `ℂ`, that is, real coefficients with nonnegative real part. -/
theorem ComplexCoefficientSignCertificate.forall_nonneg {ι : Type*} {c : ι → ℤ → ℂ}
    (s : ComplexCoefficientSignCertificate c) (hreal : ∀ i n, (c i n).im = 0) :
    ∀ i n, 0 ≤ c i n :=
  fun i n ↦ Complex.nonneg_iff.mpr ⟨s.forall_re_nonneg i n, (hreal i n).symm⟩

/-- Sign data together with independent integrality at every index give natural-number
coefficients, by ordered cast reflection. -/
theorem ComplexCoefficientSignCertificate.forall_exists_natCast_eq {ι : Type*}
    {c : ι → ℤ → ℂ} (s : ComplexCoefficientSignCertificate c)
    (hint : ∀ i n, ∃ z : ℤ, c i n = (z : ℂ)) :
    ∀ i n, ∃ a : ℕ, c i n = (a : ℂ) := by
  intro i n
  obtain ⟨z, hz⟩ := hint i n
  have hpos := s.forall_re_nonneg i n
  rw [hz] at hpos
  have hzpos : 0 ≤ z := by exact_mod_cast hpos
  refine ⟨z.toNat, ?_⟩
  rw [hz]
  exact_mod_cast (Int.toNat_of_nonneg hzpos).symm

namespace ComplexCoefficientSignCertificate
variable {ι : Type*} {c d : ι → ℤ → ℂ}

/-- The numerical data determine a sign certificate; proof fields are irrelevant. -/
@[ext (iff := false)] theorem ext (s t : ComplexCoefficientSignCertificate c)
    (hl : s.lower = t.lower) (hc : s.cutoff = t.cutoff)
    (hm : ∀ i n (hn : s.cutoff i < n), s.main i n hn =
      t.main i n (by simpa only [← hc] using hn))
    (he : ∀ i n (hn : s.cutoff i < n), s.error i n hn =
      t.error i n (by simpa only [← hc] using hn)) : s = t := by
  cases s with
  | mk sl sc sm se sb sp sE sD =>
    cases t with
    | mk tl tc tm te tb tp tE tD =>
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

/-- Pointwise equality transports sign data without any integrality assumption. -/
def transport (s : ComplexCoefficientSignCertificate c) (h : ∀ i n, d i n = c i n) :
    ComplexCoefficientSignCertificate d where
  lower := s.lower
  cutoff := s.cutoff
  main := s.main
  error := s.error
  eq_zero_of_lt_lower i n hn := (h i n).trans (s.eq_zero_of_lt_lower i n hn)
  prefix_re_nonneg i n hl hc := by
    rw [h i n]
    exact s.prefix_re_nonneg i n hl hc
  tail_norm_sub_main_le_error i n hn := by
    rw [h i n]
    exact s.tail_norm_sub_main_le_error i n hn
  tail_error_le_main := s.tail_error_le_main

variable (s : ComplexCoefficientSignCertificate c) (h : ∀ i n, d i n = c i n)
/-- Equality transport preserves the lower bound. -/
@[simp] theorem transport_lower : (s.transport h).lower = s.lower := by rfl
/-- Equality transport preserves the inclusive cutoff. -/
@[simp] theorem transport_cutoff : (s.transport h).cutoff = s.cutoff := by rfl
/-- Equality transport preserves the main term at each tail index. -/
@[simp] theorem transport_main (i : ι) (n : ℤ) (hn : s.cutoff i < n) :
    (s.transport h).main i n (by simpa only [transport_cutoff] using hn) =
      s.main i n hn := by rfl
/-- Equality transport preserves the error bound at each tail index. -/
@[simp] theorem transport_error (i : ι) (n : ℤ) (hn : s.cutoff i < n) :
    (s.transport h).error i n (by simpa only [transport_cutoff] using hn) =
      s.error i n hn := by rfl
end ComplexCoefficientSignCertificate

/-- Natural-valued coefficients are certified by zeros below `lower`, natural witnesses
on the inclusive prefix, and integer-valued tails with dominating main terms.
Main and error data are defined only on the tail where their laws use them. -/
structure ComplexCoefficientTailCertificate {ι : Type*} (c : ι → ℤ → ℂ)
    extends ComplexCoefficientSignCertificate c where
  /-- Exact natural witnesses at every index of the inclusive finite prefix. -/
  prefix_exists_natCast : ∀ i n, lower i ≤ n → n ≤ cutoff i → ∃ a : ℕ, c i n = (a : ℂ)
  /-- Integrality is independently certified at every later index. -/
  tail_exists_intCast : ∀ i n, cutoff i < n → ∃ z : ℤ, c i n = (z : ℂ)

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
  prefix_re_nonneg := by
    intro i n hl hc
    obtain ⟨a, ha⟩ := hprefix i n hl hc
    simp [ha]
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
/-- Every coefficient of `c` is the cast of a natural number. -/
theorem ComplexCoefficientTailCertificate.forall_exists_natCast_eq {ι : Type*}
    {c : ι → ℤ → ℂ} (s : ComplexCoefficientTailCertificate c) :
    ∀ i n, ∃ a : ℕ, c i n = (a : ℂ) :=
  s.toComplexCoefficientSignCertificate.forall_exists_natCast_eq s.forall_exists_intCast_eq
/-- Every coefficient has zero imaginary part. -/
theorem ComplexCoefficientTailCertificate.forall_im_eq_zero {ι : Type*}
    {c : ι → ℤ → ℂ} (s : ComplexCoefficientTailCertificate c) :
    ∀ i n, (c i n).im = 0 := by
  intro i n
  obtain ⟨z, hz⟩ := s.forall_exists_intCast_eq i n
  simp [hz]
/-- Pointwise equality of coefficient families transports a certificate from `c` to `d`,
keeping its data unchanged. -/
def ComplexCoefficientTailCertificate.transport {ι : Type*} {c d : ι → ℤ → ℂ}
    (s : ComplexCoefficientTailCertificate c) (h : ∀ i n, d i n = c i n) :
    ComplexCoefficientTailCertificate d where
  toComplexCoefficientSignCertificate := s.toComplexCoefficientSignCertificate.transport h
  prefix_exists_natCast i n hl hc :=
    (s.prefix_exists_natCast i n hl hc).imp fun _ ha ↦ (h i n).trans ha
  tail_exists_intCast i n hn :=
    (s.tail_exists_intCast i n hn).imp fun _ ha ↦ (h i n).trans ha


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
  | mk ss sp si =>
    cases t with
    | mk ts tp ti =>
      have hs : ss = ts := ComplexCoefficientSignCertificate.ext ss ts hl hc hm he
      cases hs
      rfl
variable {ι : Type*} {c d : ι → ℤ → ℂ}
  (s : ComplexCoefficientTailCertificate c) (h : ∀ i n, d i n = c i n)
/-- Integral equality transport shares exactly the general sign transport. -/
@[simp] theorem transport_toComplexCoefficientSignCertificate :
    (s.transport h).toComplexCoefficientSignCertificate =
      s.toComplexCoefficientSignCertificate.transport h := by
  rfl
end ComplexCoefficientTailCertificate

end TauCeti
