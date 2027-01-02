/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import TauCeti.Algebra.Algebra.Resolvent
import TauCeti.FieldTheory.Minpoly.Dvd

/-!
# The spectrum of an integral element

The spectrum of an integral element of an algebra over a field, not necessarily commutative, is
the set of roots of its minimal polynomial. For endomorphisms of a finite-dimensional vector space
Mathlib has this as `Module.End.hasEigenvalue_iff_isRoot`, in terms of eigenvalues. On the resolvent
set, every linear functional of the resolvent of an integral element is a rational function with the
minimal polynomial as denominator (`IsIntegral.exists_forall_apply_resolvent_eq_div`).
-/

public section

open Polynomial

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {a : A}

/-- The spectrum of an integral element `a` of an algebra over a field consists of the roots of the
minimal polynomial of `a`. -/
theorem IsIntegral.mem_spectrum_iff_isRoot_minpoly (ha : IsIntegral 𝕜 a) {μ : 𝕜} :
    μ ∈ spectrum 𝕜 a ↔ (minpoly 𝕜 a).IsRoot μ := by
  constructor
  · intro hμ
    have : Nontrivial A := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      simp at hμ
    have h := spectrum.subset_polynomial_aeval a (minpoly 𝕜 a) ⟨μ, hμ, rfl⟩
    rw [minpoly.aeval, spectrum.zero_eq, Set.mem_singleton_iff] at h
    exact IsRoot.def.2 h
  · intro h
    rw [spectrum.mem_iff]
    intro hμ
    exact minpoly.not_isUnit_aeval_of_dvd ha (by simp) (dvd_iff_isRoot.2 h)
      (by simpa using IsUnit.sub_iff.1 hμ)

/-- The minimal polynomial of an integral element `a` does not vanish on the resolvent set
of `a`. -/
theorem IsIntegral.eval_minpoly_ne_zero_of_mem_resolventSet (ha : IsIntegral 𝕜 a) {r : 𝕜}
    (hr : r ∈ resolventSet 𝕜 a) : (minpoly 𝕜 a).eval r ≠ 0 := by
  rw [spectrum.mem_resolventSet_iff, ← spectrum.notMem_iff, ha.mem_spectrum_iff_isRoot_minpoly,
    IsRoot.def] at hr
  exact hr

/-- A linear functional of the resolvent of an integral element is a rational function on the
resolvent set: its denominator is the minimal polynomial, and the degree of its numerator is at most
that of the minimal polynomial. -/
theorem IsIntegral.exists_forall_apply_resolvent_eq_div (ha : IsIntegral 𝕜 a) (g : A →ₗ[𝕜] 𝕜) :
    ∃ p : 𝕜[X], p.natDegree ≤ (minpoly 𝕜 a).natDegree ∧ ∀ r ∈ resolventSet 𝕜 a,
      g (resolvent a r) = p.eval r / (minpoly 𝕜 a).eval r := by
  refine ⟨∑ i ∈ Finset.range (minpoly 𝕜 a).natDegree,
    C (g (aeval a (divX^[i + 1] (minpoly 𝕜 a)))) * X ^ i,
    natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.1 hi).le, fun r hr ↦ ?_⟩
  have h := congrArg g (spectrum.eval_smul_resolvent hr (le_refl (minpoly 𝕜 a).natDegree))
  rw [minpoly.aeval, zero_mul, zero_add, map_smul, map_sum, smul_eq_mul] at h
  rw [eq_div_iff (ha.eval_minpoly_ne_zero_of_mem_resolventSet hr), mul_comm, h, eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, smul_eq_mul, eval_C_mul, eval_X_pow, mul_comm]
