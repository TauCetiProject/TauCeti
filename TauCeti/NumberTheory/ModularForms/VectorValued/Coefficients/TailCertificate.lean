/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Linarith
/-!
# Nonnegative coefficients from a finite prefix and a whole-tail bound

For a fixed vector Laurent coefficient dictionary `c : ι → ℤ → ℂ`, a certificate consists of a
componentwise lower support bound below which the coefficients vanish, an inclusive cutoff, an
independent proof that every coefficient is real, nonnegative real parts on the finite prefix,
and, at every degree after the cutoff, a real main term dominating a bound on the remainder.
These conditions give real nonnegative coefficients at every integer degree; integrality is
neither assumed nor concluded. Combined with a separate all-degree integrality hypothesis, ordered
cast reflection then gives natural-number witnesses at every degree.
-/
public section
open scoped ComplexOrder
namespace TauCeti.ModularForms.VectorValued.Coefficients

/-- Support bounds, reality, prefix nonnegativity and whole-tail domination for one fixed
coefficient dictionary. -/
structure VectorTailCertificate {ι : Type*} (c : ι → ℤ → ℂ) where
  /-- Componentwise lower integer support bound. -/
  lower : ι → ℤ
  /-- Last index included in the finite prefix. -/
  cutoff : ι → ℤ
  /-- Coefficients below the lower support bound vanish. -/
  below : ∀ i n, n < lower i → c i n = 0
  /-- Every coefficient is real. -/
  im_eq_zero : ∀ i n, (c i n).im = 0
  /-- The inclusive prefix has nonnegative real parts. -/
  prefix_re_nonneg : ∀ i n, lower i ≤ n → n ≤ cutoff i → 0 ≤ (c i n).re
  /-- At each tail index a real main term dominates a bound on the whole remainder. -/
  tailEstimate : ∀ i n, cutoff i < n →
    ∃ M E : ℝ, ‖c i n - (M : ℂ)‖ ≤ E ∧ E ≤ M

/-- Every coefficient has a nonnegative real part. -/
theorem VectorTailCertificate.re_nonneg {ι : Type*} {c : ι → ℤ → ℂ}
    (s : VectorTailCertificate c) : ∀ i n, 0 ≤ (c i n).re := by
  intro i n
  by_cases hl : n < s.lower i
  · simp [s.below i n hl]
  by_cases hc : n ≤ s.cutoff i
  · exact s.prefix_re_nonneg i n (le_of_not_gt hl) hc
  obtain ⟨M, E, he, hd⟩ := s.tailEstimate i n (lt_of_not_ge hc)
  have hr := Complex.re_le_norm ((M : ℂ) - c i n)
  rw [norm_sub_rev] at hr
  simp only [Complex.sub_re, Complex.ofReal_re] at hr
  linarith

/-- Every coefficient is nonnegative in the standard partial order on complex numbers, that is,
real with nonnegative real part. -/
theorem VectorTailCertificate.nonneg {ι : Type*} {c : ι → ℤ → ℂ}
    (s : VectorTailCertificate c) : ∀ i n, 0 ≤ c i n :=
  fun i n ↦ Complex.nonneg_iff.mpr ⟨s.re_nonneg i n, (s.im_eq_zero i n).symm⟩

/-- A certificate together with an independent all-degree integrality hypothesis gives a
natural-number witness for every coefficient. -/
theorem VectorTailCertificate.exists_natCast {ι : Type*} {c : ι → ℤ → ℂ}
    (s : VectorTailCertificate c) (hint : ∀ i n, ∃ z : ℤ, c i n = (z : ℂ)) :
    ∀ i n, ∃ a : ℕ, c i n = (a : ℂ) := by
  intro i n
  obtain ⟨z, hz⟩ := hint i n
  have hzp : 0 ≤ z := by
    have h := s.re_nonneg i n
    rw [hz, Complex.intCast_re] at h
    exact_mod_cast h
  refine ⟨z.toNat, ?_⟩
  rw [hz]
  exact_mod_cast (Int.toNat_of_nonneg hzp).symm

/-- Pointwise equality of dictionaries transports a certificate with the same bounds. -/
def VectorTailCertificate.congr {ι : Type*} {c d : ι → ℤ → ℂ}
    (s : VectorTailCertificate c) (h : ∀ i n, d i n = c i n) : VectorTailCertificate d where
  lower := s.lower
  cutoff := s.cutoff
  below := by intro i n hn; rw [h]; exact s.below i n hn
  im_eq_zero := by intro i n; rw [h]; exact s.im_eq_zero i n
  prefix_re_nonneg := by intro i n hl hc; rw [h]; exact s.prefix_re_nonneg i n hl hc
  tailEstimate := by intro i n hn; rw [h]; exact s.tailEstimate i n hn

/-- Transport along pointwise equality keeps the lower support bound. -/
@[simp]
theorem VectorTailCertificate.congr_lower {ι : Type*} {c d : ι → ℤ → ℂ}
    (s : VectorTailCertificate c) (h : ∀ i n, d i n = c i n) :
    (s.congr h).lower = s.lower := (rfl)

/-- Transport along pointwise equality keeps the cutoff. -/
@[simp]
theorem VectorTailCertificate.congr_cutoff {ι : Type*} {c d : ι → ℤ → ℂ}
    (s : VectorTailCertificate c) (h : ∀ i n, d i n = c i n) :
    (s.congr h).cutoff = s.cutoff := (rfl)

end TauCeti.ModularForms.VectorValued.Coefficients
