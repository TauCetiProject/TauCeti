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
# Natural coefficients from a finite prefix and a whole-tail bound

For a fixed vector Laurent coefficient dictionary, coefficients below a support bound vanish,
an inclusive finite prefix has exact natural-cast witnesses, and every later coefficient has
an independent integer-cast witness and a dominating real main term. These conditions give
natural-cast witnesses at every integer degree. Main terms and error bounds occur only as
existential propositions on the tail, so the certificate stores no unused values for them.

This contribution was aided by Muse Spark and Codex.
-/
public section
open scoped ComplexOrder
namespace TauCeti.ModularForms.VectorValued.Coefficients

/-- Support bounds, an inclusive exact prefix, and integer-cast and remainder statements
on the tail of one fixed coefficient dictionary. -/
structure VectorTailCertificate {ι : Type*} (c : ι → ℤ → ℂ) where
  /-- Componentwise lower integer support bound. -/
  lower : ι → ℤ
  /-- Last index included in the exact finite prefix. -/
  cutoff : ι → ℤ
  /-- Coefficients below the lower support bound vanish. -/
  below : ∀ i n, n < lower i → c i n = 0
  /-- The inclusive prefix consists of natural casts. -/
  finitePrefix : ∀ i n, lower i ≤ n → n ≤ cutoff i → ∃ a : ℕ, c i n = (a : ℂ)
  /-- Every tail coefficient is independently an integer cast. -/
  tailIntCast : ∀ i n, cutoff i < n → ∃ z : ℤ, c i n = (z : ℂ)
  /-- At each tail index a real main term dominates a bound on the whole remainder. -/
  tailEstimate : ∀ i n, cutoff i < n →
    ∃ M E : ℝ, ‖c i n - (M : ℂ)‖ ≤ E ∧ E ≤ M

/-- Every component and every integer degree has a natural-cast witness. -/
theorem VectorTailCertificate.exists_natCast {ι : Type*} {c : ι → ℤ → ℂ}
    (s : VectorTailCertificate c) : ∀ i n, ∃ a : ℕ, c i n = (a : ℂ) := by
  intro i n
  by_cases hl : n < s.lower i
  · exact ⟨0, by simpa using s.below i n hl⟩
  by_cases hc : n ≤ s.cutoff i
  · exact s.finitePrefix i n (le_of_not_gt hl) hc
  obtain ⟨M, E, he, hd⟩ := s.tailEstimate i n (lt_of_not_ge hc)
  have hp : 0 ≤ (c i n).re := by
    have hr := Complex.re_le_norm ((M : ℂ) - c i n)
    rw [norm_sub_rev] at hr
    simp only [Complex.sub_re, Complex.ofReal_re] at hr
    linarith
  obtain ⟨z, hz⟩ := s.tailIntCast i n (lt_of_not_ge hc)
  rw [hz] at hp
  have hzp : 0 ≤ z := by exact_mod_cast hp
  refine ⟨z.toNat, ?_⟩
  rw [hz]
  have ht : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hzp
  exact_mod_cast ht.symm

/-- Every coefficient is real. -/
theorem VectorTailCertificate.im_eq_zero {ι : Type*} {c : ι → ℤ → ℂ}
    (s : VectorTailCertificate c) : ∀ i n, (c i n).im = 0 := by
  intro i n
  obtain ⟨a, ha⟩ := s.exists_natCast i n
  simp [ha]

/-- Every coefficient is nonnegative in the standard partial order on complex numbers. -/
theorem VectorTailCertificate.nonneg {ι : Type*} {c : ι → ℤ → ℂ}
    (s : VectorTailCertificate c) : ∀ i n, 0 ≤ c i n := by
  intro i n
  obtain ⟨a, ha⟩ := s.exists_natCast i n
  simp [ha]

/-- Every coefficient, including the prefix and pole region, is an integer cast. -/
theorem VectorTailCertificate.exists_intCast {ι : Type*} {c : ι → ℤ → ℂ}
    (s : VectorTailCertificate c) : ∀ i n, ∃ z : ℤ, c i n = (z : ℂ) := by
  intro i n
  obtain ⟨a, ha⟩ := s.exists_natCast i n
  exact ⟨(a : ℤ), by simpa using ha⟩

/-- Pointwise equality of dictionaries transports a certificate with the same bounds. -/
def VectorTailCertificate.congr {ι : Type*} {c d : ι → ℤ → ℂ}
    (s : VectorTailCertificate c) (h : ∀ i n, d i n = c i n) : VectorTailCertificate d where
  lower := s.lower
  cutoff := s.cutoff
  below := by intro i n hn; rw [h]; exact s.below i n hn
  finitePrefix := by intro i n hl hc; rw [h]; exact s.finitePrefix i n hl hc
  tailIntCast := by intro i n hn; rw [h]; exact s.tailIntCast i n hn
  tailEstimate := by intro i n hn; rw [h]; exact s.tailEstimate i n hn

end TauCeti.ModularForms.VectorValued.Coefficients
