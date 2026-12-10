/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import TauCeti.Algebra.Order.Ring.Ordering.QuadraticModule.Basic
public import Mathlib.Algebra.MvPolynomial.Basic

/-! # Archimedean quadratic modules of real polynomials

A quadratic module `Q` of the real polynomial ring `ℝ[xᵢ | i ∈ ι]` is Archimedean exactly when
each variable is bounded, that is when `Nᵢ - xᵢ² ∈ Q` for each `i` and some real `Nᵢ`. For
finitely many variables this is equivalent to `N - ∑ᵢ xᵢ² ∈ Q` for some real `N`. This is the
form in which the Archimedean hypothesis of Putinar's Positivstellensatz is checked in practice.

The proof uses that the bounded elements of a quadratic module form a subalgebra, which then
contains the variables and hence every polynomial.

## Main results

* `TauCeti.IsQuadraticModule.isArchimedeanCone_iff_forall_exists_C_sub_X_sq_mem`: `Q` is
  Archimedean exactly when `Nᵢ - xᵢ² ∈ Q` for each `i`.
* `TauCeti.IsQuadraticModule.isArchimedeanCone_iff_exists_C_sub_sum_X_sq_mem`: for finitely many
  variables, `Q` is Archimedean exactly when `N - ∑ᵢ xᵢ² ∈ Q`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017:
  Corollary 12.8.
-/

public section

open MvPolynomial

namespace TauCeti.IsQuadraticModule

variable {ι : Type*} {Q : Set (MvPolynomial ι ℝ)}

/-- A quadratic module of `ℝ[xᵢ | i ∈ ι]` is Archimedean exactly when it contains `Nᵢ - xᵢ²` for
each `i` and some real `Nᵢ` (Schmüdgen, Corollary 12.8). -/
theorem isArchimedeanCone_iff_forall_exists_C_sub_X_sq_mem (hQ : IsQuadraticModule Q) :
    IsArchimedeanCone Q ↔ ∀ i, ∃ N : ℝ, C N - X i ^ 2 ∈ Q := by
  refine ⟨fun hA i ↦ by simpa [algebraMap_eq] using isArchimedeanCone_def.1 hA (X i ^ 2),
    fun h ↦ isArchimedeanCone_of_adjoin_eq_top (.inl hQ) adjoin_range_X ?_⟩
  -- Every variable is bounded, and the variables generate the polynomial ring.
  rintro _ ⟨i, rfl⟩
  obtain ⟨N, hN⟩ := h i
  exact hQ.mem_boundedElements_iff.2 ⟨N, by simpa [algebraMap_eq, sq] using hN⟩

/-- A quadratic module of `ℝ[x₁, …, x_d]` is Archimedean exactly when it contains `N - ∑ᵢ xᵢ²`
for some real `N` (Schmüdgen, Corollary 12.8). -/
theorem isArchimedeanCone_iff_exists_C_sub_sum_X_sq_mem [Fintype ι] (hQ : IsQuadraticModule Q) :
    IsArchimedeanCone Q ↔ ∃ N : ℝ, C N - ∑ i, X i ^ 2 ∈ Q := by
  classical
  refine ⟨fun hA ↦ by simpa [algebraMap_eq] using isArchimedeanCone_def.1 hA (∑ i, X i ^ 2),
    fun ⟨N, hN⟩ ↦ ?_⟩
  refine (hQ.isArchimedeanCone_iff_forall_exists_C_sub_X_sq_mem).2 fun i ↦ ⟨N, ?_⟩
  -- `N - xᵢ² = (N - ∑ⱼ xⱼ²) + ∑_{j ≠ i} xⱼ²`.
  have h := hQ.add_mem hN
    (hQ.isSumSq_mem (IsSumSq.sum_sq (Finset.univ.erase i) fun j ↦ (X j : MvPolynomial ι ℝ)))
  rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_add_eq_sub_sub, sub_add_cancel] at h

end TauCeti.IsQuadraticModule
