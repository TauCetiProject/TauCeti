/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic
import TauCeti.Algebra.Polynomial.Splits

/-!
# Satake parameters and root uniqueness for the `GL_n` Hecke polynomial

This file develops the bidirectional correspondence between linear factorizations of the `GL_n`
Hecke polynomial `TauCeti.glnHeckePolynomial n q T` and elementary symmetric functions of its
roots (Satake parameters), together with existence over any commutative ring in which the
polynomial splits, uniqueness up to permutation over any integral domain, and identification of
the roots with exponent parameters when evaluated on a nonzero linear functional.

## Main results

* `TauCeti.glnHeckePolynomial_eq_prod_X_sub_C_iff`: over any commutative ring `A`,
  `glnHeckePolynomial n q T = ∏ j, (X - C (y j))` if and only if
  `q ^ i.choose 2 * T i = e_i(y)` for every `i : Fin (n + 1)`.
* `TauCeti.glnHeckePolynomial_eq_prod_X_sub_C_iff_eq_pow_mul_esymm`: for a unit `s : A` with
  `q = s ^ 2`, `glnHeckePolynomial n (s ^ 2) T = ∏ j, (X - C (s ^ (n - 1) * z j))` if and only if
  `T i = s ^ (i * (n - i)) * e_i(z)` for every `i : Fin (n + 1)`.
* `TauCeti.prod_eq_pow_choose_two_mul_last_of_glnHeckePolynomial_eq_prod_X_sub_C`: for any
  factorization `glnHeckePolynomial n q T = ∏ j, (X - C (y j))`,
  `∏ j, y j = q ^ n.choose 2 * T (Fin.last n)`.
* `TauCeti.exists_glnHeckePolynomial_eq_prod_X_sub_C`: over any commutative ring `A`, if `T 0 = 1`
  and `glnHeckePolynomial n q T` splits, there exists `y : Fin n → A` with
  `glnHeckePolynomial n q T = ∏ j, (X - C (y j))`.
* `TauCeti.exists_perm_of_glnHeckePolynomial_eq_prod_X_sub_C`: over an integral domain `A`, the
  root tuple `y : Fin n → A` of `glnHeckePolynomial n q T = ∏ j, (X - C (y j))` is unique up to
  permutation of `Fin n`.
* `TauCeti.exists_perm_of_glnHeckePolynomial_eq_prod_X_sub_C_of_pow_choose_two_mul_apply`: if a
  linear functional `ℓ : V →ₗ[A] A` is nonzero at a simultaneous Hecke eigenvector `x`
  (`T i x = t i • x`) and satisfies `q ^ i.choose 2 * ℓ (T i x) = e_i(θ) * ℓ x`, then the roots of
  `glnHeckePolynomial n q t` are a permutation of `θ`.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over `𝔭`-adic fields*,
  Publ. Math. IHÉS **18** (1963), 5–69.
* W. Casselman, *The unramified principal series of `p`-adic groups I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.

## Provenance

* New results built on `TauCeti.glnHeckePolynomial` and
  `TauCeti.glnHeckePolynomial_eq_prod_X_sub_C_of_pow_choose_two_mul` (whose underlying Hecke
  polynomial framework is adapted from `src/Lib/LocalGL/Iwahori/` in `grh-lean`,
  https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial
open scoped BigOperators

namespace TauCeti

section CommRing

variable {A : Type*} [CommRing A] {n : ℕ}

/-- **Bidirectional unnormalized Satake factorization.** Over any commutative ring `A`,
`glnHeckePolynomial n q T = ∏ j, (X - C (y j))` holds if and only if
`q ^ i.choose 2 * T i = e_i(y)` for every `i : Fin (n + 1)`. -/
theorem glnHeckePolynomial_eq_prod_X_sub_C_iff {q : A} {y : Fin n → A} {T : Fin (n + 1) → A} :
    glnHeckePolynomial n q T = ∏ j : Fin n, (X - C (y j)) ↔
      ∀ i : Fin (n + 1), q ^ (i : ℕ).choose 2 * T i = (Finset.univ.val.map y).esymm i := by
  refine ⟨fun h i ↦ ?_, glnHeckePolynomial_eq_prod_X_sub_C_of_pow_choose_two_mul⟩
  have h1 : glnHeckePolynomial n 1 (fun j ↦ (Finset.univ.val.map y).esymm j) =
      ∏ j : Fin n, (X - C (y j)) :=
    glnHeckePolynomial_eq_prod_X_sub_C_of_pow_choose_two_mul fun j ↦ by simp
  have hc := congrArg (fun p : A[X] ↦ p.coeff (n - i)) (h.trans h1.symm)
  simp only [coeff_glnHeckePolynomial, one_pow, mul_one, mul_assoc] at hc
  exact (isUnit_one.neg.pow (i : ℕ)).mul_left_cancel hc

/-- **Bidirectional normalized Satake factorization.** For a unit `s : A` with `q = s ^ 2`,
`glnHeckePolynomial n (s ^ 2) T = ∏ j, (X - C (s ^ (n - 1) * z j))` holds if and only if
`T i = s ^ (i * (n - i)) * e_i(z)` for every `i : Fin (n + 1)`. -/
theorem glnHeckePolynomial_eq_prod_X_sub_C_iff_eq_pow_mul_esymm {s : A} (hs : IsUnit s)
    {z : Fin n → A} {T : Fin (n + 1) → A} :
    glnHeckePolynomial n (s ^ 2) T = ∏ j : Fin n, (X - C (s ^ (n - 1) * z j)) ↔
      ∀ i : Fin (n + 1), T i = s ^ ((i : ℕ) * (n - i)) * (Finset.univ.val.map z).esymm i := by
  rw [← glnHeckePolynomial_pow_mul_esymm s z]
  refine ⟨fun h i ↦ ?_, fun h ↦ by congr; exact funext h⟩
  have hc := congrArg (fun p : A[X] ↦ p.coeff (n - i)) h
  simp only [coeff_glnHeckePolynomial, mul_assoc] at hc
  exact ((hs.pow 2).pow ((i : ℕ).choose 2)).mul_left_cancel
    ((isUnit_one.neg.pow (i : ℕ)).mul_left_cancel hc)

/-- If `glnHeckePolynomial n q T = ∏ j, (X - C (y j))`, then the product of the roots equals
`q ^ n.choose 2 * T (Fin.last n)`. -/
theorem prod_eq_pow_choose_two_mul_last_of_glnHeckePolynomial_eq_prod_X_sub_C
    {q : A} {y : Fin n → A} {T : Fin (n + 1) → A}
    (h : glnHeckePolynomial n q T = ∏ j : Fin n, (X - C (y j))) :
    ∏ j : Fin n, y j = q ^ n.choose 2 * T (Fin.last n) := by
  have h0 := congrArg (Polynomial.eval 0) h
  rw [← coeff_zero_eq_eval_zero, coeff_zero_glnHeckePolynomial, eval_prod] at h0
  simp only [eval_sub, eval_X, eval_C, zero_sub, Finset.prod_neg, Finset.card_univ,
    Fintype.card_fin, mul_assoc] at h0
  exact ((isUnit_one.neg.pow n).mul_left_cancel h0).symm

/-- **Existence of Satake root parameters over any splitting ring.** Over any commutative ring `A`,
if `T 0 = 1` and `glnHeckePolynomial n q T` splits, there exists `y : Fin n → A` such that
`glnHeckePolynomial n q T = ∏ j, (X - C (y j))`. -/
theorem exists_glnHeckePolynomial_eq_prod_X_sub_C {q : A} {T : Fin (n + 1) → A}
    (hT0 : T 0 = 1) (hsplits : (glnHeckePolynomial n q T).Splits) :
    ∃ y : Fin n → A, glnHeckePolynomial n q T = ∏ j : Fin n, (X - C (y j)) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact ⟨fun _ ↦ 0, Subsingleton.elim _ _⟩
  have hdeg : (glnHeckePolynomial n q T).natDegree = n :=
    natDegree_glnHeckePolynomial (by simp [hT0])
  obtain ⟨a, ha⟩ := hsplits.exists_eq_prod_X_sub_C (monic_glnHeckePolynomial hT0)
  exact ⟨a ∘ finCongr hdeg.symm, ha.trans (Equiv.prod_comp (finCongr hdeg.symm) _).symm⟩

end CommRing

section Domain

variable {A : Type*} [CommRing A] [IsDomain A] {n : ℕ}

/-- **Uniqueness of Hecke polynomial roots up to permutation.** Over an integral domain `A`, if
`glnHeckePolynomial n q T` factors as both `∏ j, (X - C (y j))` and `∏ j, (X - C (y' j))`, then
`y'` is a permutation of `y`. -/
theorem exists_perm_of_glnHeckePolynomial_eq_prod_X_sub_C {q : A} {y y' : Fin n → A}
    {T : Fin (n + 1) → A}
    (hy : glnHeckePolynomial n q T = ∏ j : Fin n, (X - C (y j)))
    (hy' : glnHeckePolynomial n q T = ∏ j : Fin n, (X - C (y' j))) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, y' j = y (σ j) :=
  Polynomial.exists_perm_of_prod_X_sub_C_eq_prod_X_sub_C (hy.symm.trans hy')

/-- **Identification of Hecke polynomial roots with exponent parameters.** Let `x` be a simultaneous
eigenvector of operators `T i` (`T i x = t i • x`) with Hecke polynomial
`glnHeckePolynomial n q t = ∏ j, (X - C (y j))`. If a linear functional `ℓ : V →ₗ[A] A` satisfies
`ℓ x ≠ 0` and `q ^ i.choose 2 * ℓ (T i x) = e_i(θ) * ℓ x` for all `i : Fin (n + 1)`, then `y` is
a permutation of `θ`. -/
theorem exists_perm_of_glnHeckePolynomial_eq_prod_X_sub_C_of_pow_choose_two_mul_apply
    {V : Type*} [AddCommGroup V] [Module A V]
    {q : A} {t : Fin (n + 1) → A} {y θ : Fin n → A}
    {T : Fin (n + 1) → V → V} {x : V} (ℓ : V →ₗ[A] A)
    (hℓx : ℓ x ≠ 0) (hT : ∀ i : Fin (n + 1), T i x = t i • x)
    (hP : glnHeckePolynomial n q t = ∏ j : Fin n, (X - C (y j)))
    (hℓ : ∀ i : Fin (n + 1),
      q ^ (i : ℕ).choose 2 * ℓ (T i x) = (Finset.univ.val.map θ).esymm i * ℓ x) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, y j = θ (σ j) := by
  have hθ : glnHeckePolynomial n q t = ∏ j : Fin n, (X - C (θ j)) := by
    refine glnHeckePolynomial_eq_prod_X_sub_C_of_pow_choose_two_mul fun i ↦ ?_
    have hi := hℓ i
    rw [hT i, map_smul, smul_eq_mul, ← mul_assoc] at hi
    exact mul_right_cancel₀ hℓx hi
  exact exists_perm_of_glnHeckePolynomial_eq_prod_X_sub_C hθ hP

end Domain

end TauCeti
