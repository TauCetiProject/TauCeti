/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Ideal.Inertia

/-!
# Inertia forms of two small families

Two families of two polynomials in `ℤ[X₀, X₁]` illustrate `MvPolynomial.inertiaIdeal` and
`MvPolynomial.resultantIdeal`.

* For `(X₀², X₁²)`, whose only common zero is `0`, every polynomial is an inertia form, so the
  resultant ideal is the unit ideal.
* For `(X₀, X₀)`, which vanish on the line `X₀ = 0`, no nonzero integer is an inertia form. Here a
  power of the single variable `X₀` multiplies `1` into the ideal of the family, but `1` is not an
  inertia form. So testing one variable, which suffices for the generic forms
  (`TauCeti.MvPolynomial.mem_inertiaIdeal_genericForm_iff`), does not suffice in general.
-/

public section

open MvPolynomial

namespace TauCeti.Examples.Inertia

/-- Every polynomial is an inertia form of `(X₀², X₁²)`. -/
theorem inertiaIdeal_X_sq : inertiaIdeal ![(X 0 : MvPolynomial (Fin 2) ℤ) ^ 2, X 1 ^ 2] = ⊤ := by
  refine eq_top_iff.mpr fun p _ ↦ (mem_inertiaIdeal_iff _ p).mpr
    ⟨2, fun i ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, ?_⟩)⟩
  fin_cases i <;> rfl

/-- `X₀ X₁` is an inertia form of `(X₀², X₁²)`. -/
example : X 0 * X 1 ∈ inertiaIdeal ![(X 0 : MvPolynomial (Fin 2) ℤ) ^ 2, X 1 ^ 2] := by
  simp [inertiaIdeal_X_sq]

/-- The resultant ideal of `(X₀², X₁²)` is the unit ideal. -/
theorem resultantIdeal_X_sq :
    resultantIdeal ![(X 0 : MvPolynomial (Fin 2) ℤ) ^ 2, X 1 ^ 2] = ⊤ := by
  rw [resultantIdeal_def, inertiaIdeal_X_sq, Ideal.comap_top]

/-- Evaluation at `(0, 1)` kills the ideal of `(X₀, X₀)`. -/
private theorem eval_eq_zero_of_mem_span {p : MvPolynomial (Fin 2) ℤ}
    (hp : p ∈ Ideal.span (Set.range ![(X 0 : MvPolynomial (Fin 2) ℤ), X 0])) :
    eval ![0, 1] p = 0 := by
  refine (Ideal.span_le.mpr ?_ : _ ≤ RingHom.ker (eval ![(0 : ℤ), 1])) hp
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> simp [RingHom.mem_ker]

/-- No nonzero integer is an inertia form of `(X₀, X₀)`. -/
theorem resultantIdeal_X_X : resultantIdeal ![(X 0 : MvPolynomial (Fin 2) ℤ), X 0] = ⊥ := by
  refine eq_bot_iff.mpr fun a ha ↦ ?_
  obtain ⟨n, hn⟩ := (mem_resultantIdeal_iff _ a).mp ha
  simpa using eval_eq_zero_of_mem_span (hn 1)

/-- A power of `X₀` multiplies `1` into the ideal of `(X₀, X₀)`, but `1` is not an inertia form. -/
theorem exists_X_pow_mul_one_mem_and_one_notMem_inertiaIdeal :
    (∃ n : ℕ, X 0 ^ n * 1 ∈ Ideal.span (Set.range ![(X 0 : MvPolynomial (Fin 2) ℤ), X 0])) ∧
      (1 : MvPolynomial (Fin 2) ℤ) ∉ inertiaIdeal ![X 0, X 0] := by
  refine ⟨⟨1, Ideal.subset_span ⟨0, by simp⟩⟩, fun h ↦ one_ne_zero (α := ℤ) ?_⟩
  rw [← C_1, C_mem_inertiaIdeal_iff, resultantIdeal_X_X] at h
  exact (Submodule.mem_bot ℤ).mp h

end TauCeti.Examples.Inertia
