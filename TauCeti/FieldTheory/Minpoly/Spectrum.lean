/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.FieldTheory.Minpoly.Field

/-!
# The spectrum of an integral element

The spectrum of an integral element of an algebra over a field, not necessarily commutative, is
the set of roots of its minimal polynomial. For endomorphisms of a vector space Mathlib has this as
`Module.End.hasEigenvalue_iff_isRoot`, in terms of eigenvalues.
-/

public section

open Polynomial

/-- The spectrum of an integral element `a` of an algebra over a field consists of the roots of the
minimal polynomial of `a`. -/
theorem IsIntegral.mem_spectrum_iff_isRoot_minpoly {𝕜 A : Type*} [Field 𝕜] [Ring A]
    [Algebra 𝕜 A] {a : A} (ha : IsIntegral 𝕜 a) {μ : 𝕜} :
    μ ∈ spectrum 𝕜 a ↔ (minpoly 𝕜 a).IsRoot μ := by
  constructor
  · intro hμ
    have : Nontrivial A := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      simp at hμ
    have h := spectrum.subset_polynomial_aeval a (minpoly 𝕜 a) ⟨μ, hμ, rfl⟩
    rwa [minpoly.aeval, spectrum.zero_eq, Set.mem_singleton_iff] at h
  · intro h hμ
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 h
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact minpoly.ne_zero ha (by simpa using hq)
    -- If `μ1 - a` were a unit, `a` would be a root of the cofactor `q` of `X - μ`.
    have h0 : (algebraMap 𝕜 A μ - a) * aeval a q = 0 := by
      have := minpoly.aeval 𝕜 a
      rwa [hq, map_mul, map_sub, aeval_X, aeval_C, ← neg_sub, neg_mul, neg_eq_zero] at this
    have hdeg := natDegree_le_of_dvd (minpoly.dvd 𝕜 a (hμ.mul_right_eq_zero.1 h0)) hq0
    rw [hq, natDegree_mul (X_sub_C_ne_zero μ) hq0, natDegree_X_sub_C] at hdeg
    omega
