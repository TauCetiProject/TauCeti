/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.NumberTheory.WeilNumber.Embedding

/-!
# Weil polynomials

An `IsWeilPolynomial q P` is a monic integer polynomial whose complex roots have modulus
`Real.sqrt q`. Monicity gives nonvanishing via `Polynomial.Monic.ne_zero` and integrality
of the roots via `IsWeilPolynomial.isIntegral_of_mem_aroots`. For `1 ≤ q`, the roots
are nonzero by `IsWeilPolynomial.ne_zero_of_mem_aroots`. Over `ℂ` the polynomial splits, and
`IsAlgClosed.card_aroots_eq_natDegree` counts its roots with multiplicity.

For `1 < q`, `isWeilPolynomial_iff_isWeilNumber_of_one_lt` expresses the modulus condition
in terms of the weight-one case of `IsWeilNumber`.
-/

public section

namespace TauCeti

open Polynomial

/-- A Weil `q`-polynomial is a monic polynomial over `ℤ` all of whose complex roots have
absolute value `Real.sqrt q`. The parameter `q` may be any natural number. -/
structure IsWeilPolynomial (q : ℕ) (P : ℤ[X]) : Prop where
  /-- A Weil polynomial is monic, hence nonzero. -/
  monic : P.Monic
  /-- All complex roots of a Weil `q`-polynomial have modulus `Real.sqrt q`. -/
  norm_eq_of_mem_aroots ⦃z : ℂ⦄ : z ∈ P.aroots ℂ → ‖z‖ = Real.sqrt q

-- Intentionally not `@[simp]`: preserve the named predicate for use with its API.
/-- A polynomial is a Weil `q`-polynomial exactly when it is monic and its complex roots
all have modulus `Real.sqrt q`. -/
theorem isWeilPolynomial_iff {q : ℕ} {P : ℤ[X]} :
    IsWeilPolynomial q P ↔ P.Monic ∧ ∀ z ∈ P.aroots ℂ, ‖z‖ = Real.sqrt q := by
  constructor
  · intro h
    exact ⟨h.monic, h.norm_eq_of_mem_aroots⟩
  · rintro ⟨hmonic, hnorm⟩
    exact ⟨hmonic, hnorm⟩

/-- Every complex root of a Weil polynomial is integral over `ℤ`. -/
theorem IsWeilPolynomial.isIntegral_of_mem_aroots {q : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) {z : ℂ} (hz : z ∈ P.aroots ℂ) : IsIntegral ℤ z :=
  ⟨P, hP.monic, (mem_aroots.mp hz).2⟩

/-- If `1 ≤ q`, every complex root of a Weil `q`-polynomial is nonzero. -/
theorem IsWeilPolynomial.ne_zero_of_mem_aroots {q : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) (hq : 1 ≤ q) {z : ℂ} (hz : z ∈ P.aroots ℂ) : z ≠ 0 := by
  have hqReal : (0 : ℝ) < q := by exact_mod_cast Nat.succ_le_iff.mp hq
  apply norm_pos_iff.mp
  rw [hP.norm_eq_of_mem_aroots hz]
  exact Real.sqrt_pos.mpr hqReal

/-- For `1 < q`, a polynomial over `ℤ` is a Weil `q`-polynomial if and only if it is
monic and all its complex roots are Weil numbers of weight `1`. -/
theorem isWeilPolynomial_iff_isWeilNumber_of_one_lt {q : ℕ} (hq : 1 < q) {P : ℤ[X]} :
    IsWeilPolynomial q P ↔ P.Monic ∧ ∀ z ∈ P.aroots ℂ, IsWeilNumber (q : ℝ) 1 z := by
  have hqReal : (1 : ℝ) < q := by exact_mod_cast hq
  have hsqrt : Real.sqrt q = (q : ℝ) ^ (((1 : ℤ) : ℝ) / 2) := by
    rw [Int.cast_one, Real.sqrt_eq_rpow]
  have hroots : (∀ z ∈ P.aroots ℂ, IsWeilNumber (q : ℝ) 1 z) ↔
      ∀ z ∈ P.aroots ℂ, ‖z‖ = Real.sqrt q := by
    simpa only [aroots_map, ← hsqrt] using
      (forall_isWeilNumber_mem_aroots_iff_of_rat (K := ℂ) (n := 1) hqReal
        (P.map (algebraMap ℤ ℚ)))
  exact ⟨fun h ↦ ⟨h.monic, hroots.mpr h.norm_eq_of_mem_aroots⟩,
    fun ⟨hP, hnorm⟩ ↦ ⟨hP, hroots.mp hnorm⟩⟩

end TauCeti
