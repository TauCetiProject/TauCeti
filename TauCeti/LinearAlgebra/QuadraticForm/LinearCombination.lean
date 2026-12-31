/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Quadratic maps on linear combinations

On the linear combinations of a finite family of vectors, a quadratic map `Q : M → N` over a
commutative semiring `R` is given by a quadratic expression with coefficients in `N`:
`Q (∑ₖ xₖ vₖ) = ∑ₖₗ xₖ xₗ wₖₗ` (`QuadraticMap.exists_forall_apply_sum_smul_eq`). For a quadratic
form on a coordinate module over a commutative ring, `QuadraticMap.toMvPolynomial` is this
expression as a polynomial.
-/

public section

/-- A quadratic map is given by a quadratic expression in the coordinates on the linear
combinations of a finite family of vectors. The coefficients `w` need not be unique. -/
theorem QuadraticMap.exists_forall_apply_sum_smul_eq {R κ M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Fintype κ]
    (Q : QuadraticMap R M N) (v : κ → M) :
    ∃ w : κ × κ → N, ∀ x : κ → R, Q (∑ k, x k • v k) = ∑ p, (x p.1 * x p.2) • w p := by
  classical
  obtain ⟨B, hB⟩ := Q.exists_companion
  suffices h : ∀ s : Finset κ, ∃ w : κ × κ → N, ∀ x : κ → R,
      Q (∑ k ∈ s, x k • v k) = ∑ p, (x p.1 * x p.2) • w p from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨Pi.single (a, a) (Q (v a)) + w + ∑ k ∈ s, Pi.single (k, a) (B (v a) (v k)),
      fun x ↦ ?_⟩
    rw [Finset.sum_insert ha, hB, Q.map_smul, hw]
    simp [Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_comm (s := Finset.univ),
      Pi.single_apply, mul_smul]
