/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Satake parameter extraction and exponent identification for the `GL_n` Hecke polynomial

This file develops the existence of Satake root tuples for `TauCeti.glnHeckePolynomial n q T` over
any commutative ring in which the polynomial splits, and the identification (up to permutation) of
its roots with exponent parameters when evaluated on a nonzero linear functional at a simultaneous
Hecke eigenvector.

## Main results

* `TauCeti.exists_glnHeckePolynomial_eq_prod_X_sub_C`: over any commutative ring `A`, if `T 0 = 1`
  and `glnHeckePolynomial n q T` splits, there exists `y : Fin n → A` with
  `glnHeckePolynomial n q T = ∏ j, (X - C (y j))`.
* `LinearMap.exists_perm_of_glnHeckePolynomial_eq_prod_X_sub_C_of_pow_choose_two_mul_apply`: if a
  linear functional `ℓ : V →ₗ[A] A` is nonzero at a simultaneous Hecke eigenvector `x`
  (`T i x = t i • x`) and satisfies `q ^ i.choose 2 * ℓ (T i x) = e_i(θ) * ℓ x`, then the roots of
  `glnHeckePolynomial n q t` are a permutation of `θ`.

* `TauCeti.exists_forall_ne_zero_and_eq_pow_mul_esymm_of_last_ne_zero_of_splits`: over an integral
  domain, a unit `s`, splitting of the Hecke polynomial at `s ^ 2`, `T 0 = 1` and
  `T (Fin.last n) ≠ 0` give nonzero normalized Satake parameters unique up to permutation.
* `TauCeti.exists_forall_ne_zero_and_eq_pow_mul_esymm_of_last_ne_zero`: over an
  algebraically closed field with a unit square root of the residue cardinality, `T 0 = 1` and
  `T (Fin.last n) ≠ 0` give nonzero normalized Satake parameters unique up to permutation.
* `TauCeti.det_eq_of_charpoly_pow_smul_eq_glnHeckePolynomial`: for a unit `s`, a matrix `M` for
  which `s ^ (n - 1) • M` has the Hecke polynomial at `s ^ 2` as characteristic polynomial has
  determinant `T (Fin.last n)`.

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

/-- **The determinant of a normalized Satake matrix.** If the Hecke polynomial at `s ^ 2`, for a
unit `s`, is the characteristic polynomial of `s ^ (n - 1) • M`, then `det M = Tₙ`: the powers of
`s` cancel. -/
theorem det_eq_of_charpoly_pow_smul_eq_glnHeckePolynomial {A : Type*} [CommRing A] {n : ℕ} {s : A}
    (hs : IsUnit s) {M : Matrix (Fin n) (Fin n) A} {T : Fin (n + 1) → A}
    (h : (s ^ (n - 1) • M).charpoly = glnHeckePolynomial n (s ^ 2) T) :
    M.det = T (Fin.last n) := by
  have hexp : (s ^ 2) ^ n.choose 2 = (s ^ (n - 1)) ^ n := by
    rw [← pow_mul, ← pow_mul, Nat.two_mul_choose_two, mul_comm]
  have hsign : (-1 : A) ^ n * (-1) ^ n = 1 := by simp [← mul_pow]
  have hdet := Matrix.det_eq_sign_charpoly_coeff (s ^ (n - 1) • M)
  rw [h, coeff_zero_glnHeckePolynomial, Matrix.det_smul, Fintype.card_fin, hexp] at hdet
  refine ((hs.pow (n - 1)).pow n).mul_left_cancel ?_
  linear_combination hdet + (s ^ (n - 1)) ^ n * T (Fin.last n) * hsign

/-- **Existence of Satake root parameters over any splitting ring.** Over any commutative ring `A`,
if `T 0 = 1` and `glnHeckePolynomial n q T` splits, there exists `y : Fin n → A` such that
`glnHeckePolynomial n q T = ∏ j, (X - C (y j))`. -/
theorem exists_glnHeckePolynomial_eq_prod_X_sub_C {A : Type*} [CommRing A] {n : ℕ}
    {q : A} {T : Fin (n + 1) → A}
    (hT0 : T 0 = 1) (hsplits : (glnHeckePolynomial n q T).Splits) :
    ∃ y : Fin n → A, glnHeckePolynomial n q T = ∏ j : Fin n, (X - C (y j)) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact ⟨fun _ ↦ 0, Subsingleton.elim _ _⟩
  have hdeg : (glnHeckePolynomial n q T).natDegree = n :=
    natDegree_glnHeckePolynomial (by simp [hT0])
  obtain ⟨a, ha⟩ := hsplits.exists_eq_prod_X_sub_C (monic_glnHeckePolynomial hT0)
  exact ⟨a ∘ finCongr hdeg.symm, ha.trans (Equiv.prod_comp (finCongr hdeg.symm) _).symm⟩

/-- Let `A` be an integral domain and `s` a unit. Assume the Hecke polynomial at `q = s ^ 2` splits.
If `T 0 = 1` and `T (Fin.last n) ≠ 0`, there is a tuple `z` of nonzero elements such that
`T i = s ^ (i * (n - i)) * e_i(z)` for every `i`. Every tuple satisfying these equations
is a permutation of `z`. -/
theorem exists_forall_ne_zero_and_eq_pow_mul_esymm_of_last_ne_zero_of_splits {A : Type*}
    [CommRing A] [IsDomain A] {n : ℕ} {s : A} (hs : IsUnit s) {T : Fin (n + 1) → A}
    (hT0 : T 0 = 1) (hTn : T (Fin.last n) ≠ 0)
    (hsplits : (glnHeckePolynomial n (s ^ 2) T).Splits) :
    ∃ z : Fin n → A, (∀ j, z j ≠ 0) ∧
      (∀ i : Fin (n + 1), T i = s ^ ((i : ℕ) * (n - i)) * (Finset.univ.val.map z).esymm i) ∧
      ∀ w : Fin n → A,
        (∀ i : Fin (n + 1), T i = s ^ ((i : ℕ) * (n - i)) * (Finset.univ.val.map w).esymm i) →
        ∃ σ : Equiv.Perm (Fin n), ∀ j, w j = z (σ j) := by
  obtain ⟨y, hy⟩ := exists_glnHeckePolynomial_eq_prod_X_sub_C hT0 hsplits
  have hy0 : ∏ j, y j ≠ 0 := by
    rw [prod_eq_pow_choose_two_mul_last_of_glnHeckePolynomial_eq_prod_X_sub_C hy]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hs.ne_zero)) hTn
  let u := (hs.pow (n - 1)).unit
  let z := fun j ↦ (↑(u⁻¹) : A) * y j
  have hscale (j : Fin n) : s ^ (n - 1) * z j = y j :=
    u.mul_inv_cancel_left (y j)
  have hz : glnHeckePolynomial n (s ^ 2) T = ∏ j, (X - C (s ^ (n - 1) * z j)) := by
    simp only [hscale]
    exact hy
  refine ⟨z, fun j ↦ mul_ne_zero (Units.ne_zero (u⁻¹))
    (Finset.prod_ne_zero_iff.mp hy0 j (Finset.mem_univ j)),
    (glnHeckePolynomial_eq_prod_X_sub_C_iff_eq_pow_mul_esymm hs).mp hz, ?_⟩
  intro w hw
  have hw' := (glnHeckePolynomial_eq_prod_X_sub_C_iff_eq_pow_mul_esymm hs).mpr hw
  obtain ⟨σ, hσ⟩ := exists_perm_of_prod_X_sub_C_eq_prod_X_sub_C (hz.symm.trans hw')
  exact ⟨σ, fun j ↦ mul_left_cancel₀ (pow_ne_zero _ hs.ne_zero) (hσ j)⟩

/-- Let `A` be an algebraically closed field and `s` a unit with normalization `q = s ^ 2`.
If `T 0 = 1` and `T (Fin.last n) ≠ 0`, there is a tuple `z` of nonzero elements such that
`T i = s ^ (i * (n - i)) * e_i(z)` for every `i`. Every tuple satisfying these equations
is a permutation of `z`. -/
theorem exists_forall_ne_zero_and_eq_pow_mul_esymm_of_last_ne_zero {A : Type*}
    [Field A] [IsAlgClosed A] {n : ℕ} {s : A} (hs : IsUnit s) {T : Fin (n + 1) → A}
    (hT0 : T 0 = 1) (hTn : T (Fin.last n) ≠ 0) :
    ∃ z : Fin n → A, (∀ j, z j ≠ 0) ∧
      (∀ i : Fin (n + 1), T i = s ^ ((i : ℕ) * (n - i)) * (Finset.univ.val.map z).esymm i) ∧
      ∀ w : Fin n → A,
        (∀ i : Fin (n + 1), T i = s ^ ((i : ℕ) * (n - i)) * (Finset.univ.val.map w).esymm i) →
        ∃ σ : Equiv.Perm (Fin n), ∀ j, w j = z (σ j) := by
  exact exists_forall_ne_zero_and_eq_pow_mul_esymm_of_last_ne_zero_of_splits hs hT0 hTn
    (IsAlgClosed.splits (glnHeckePolynomial n (s ^ 2) T))

end TauCeti

namespace LinearMap

/-- **Identification of Hecke polynomial roots with exponent parameters.** Let `x` be a simultaneous
eigenvector of operators `T i` (`T i x = t i • x`) with Hecke polynomial
`glnHeckePolynomial n q t = ∏ j, (X - C (y j))`. If a linear functional `ℓ : V →ₗ[A] A` satisfies
`ℓ x ≠ 0` and `q ^ i.choose 2 * ℓ (T i x) = e_i(θ) * ℓ x` for all `i : Fin (n + 1)`, then `y` is
a permutation of `θ`. -/
theorem exists_perm_of_glnHeckePolynomial_eq_prod_X_sub_C_of_pow_choose_two_mul_apply
    {A : Type*} [CommRing A] [IsDomain A] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module A V]
    {q : A} {t : Fin (n + 1) → A} {y θ : Fin n → A}
    {T : Fin (n + 1) → V → V} {x : V} (ℓ : V →ₗ[A] A)
    (hℓx : ℓ x ≠ 0) (hT : ∀ i : Fin (n + 1), T i x = t i • x)
    (hP : TauCeti.glnHeckePolynomial n q t = ∏ j : Fin n, (X - C (y j)))
    (hℓ : ∀ i : Fin (n + 1),
      q ^ (i : ℕ).choose 2 * ℓ (T i x) = (Finset.univ.val.map θ).esymm i * ℓ x) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, y j = θ (σ j) := by
  have hθ : TauCeti.glnHeckePolynomial n q t = ∏ j : Fin n, (X - C (θ j)) := by
    refine TauCeti.glnHeckePolynomial_eq_prod_X_sub_C_of_pow_choose_two_mul fun i ↦ ?_
    have hi := hℓ i
    rw [hT i, map_smul, smul_eq_mul, ← mul_assoc] at hi
    exact mul_right_cancel₀ hℓx hi
  exact Polynomial.exists_perm_of_prod_X_sub_C_eq_prod_X_sub_C (hθ.symm.trans hP)

end LinearMap
