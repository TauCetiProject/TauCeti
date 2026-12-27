/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

-- Proof-only: supply `Polynomial.X_sub_C_pow_dvd_iff` and `Polynomial.X_pow_dvd_iff`.
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div

/-!
# Recovering a polynomial of bounded degree from its coefficient vector

`Polynomial.ofFn n` and `Polynomial.toFn n` pass between vectors of length `n` and polynomials.
Mathlib records that a polynomial of `natDegree` below `n` is recovered from its first `n`
coefficients; this file states the same recovery in terms of `degree`, so that it also applies
to the zero polynomial, and bounds `natDegree (ofFn n v)` by `n - 1` for every `n`, including
`n = 0`. This file also records evaluation of the coefficient vector, evaluation
of `ofFn n c` as the sum `∑ j, c j * t ^ j`, the coefficients of products of such polynomials,
also after substituting `X ^ s` into the second factor, and reconstruction of a coordinate vector
as a power of `X`, and characterizes divisibility of `ofFn n f` by `(X - t) ^ r` through the Taylor
coefficients of order `< r` at `t`. Finally, the polynomials whose coefficient vectors are the
coordinates of finitely many vectors in a basis of their span are linearly independent.
-/

public section

namespace TauCeti

open Polynomial

variable {R : Type*} [Semiring R] [DecidableEq R]

omit [DecidableEq R] in
/-- Evaluating the coefficient vector reads the corresponding polynomial coefficient. -/
@[simp]
theorem _root_.Polynomial.toFn_apply (n : ℕ) (p : R[X]) (i : Fin n) :
    toFn n p i = p.coeff i := (rfl)

/-- Evaluating the polynomial with coefficient vector `c` under a ring map `f` is the sum of
`f (c j) * t ^ j`. -/
@[simp]
theorem _root_.Polynomial.eval₂_ofFn {S : Type*} [Semiring S] (f : R →+* S) (t : S) {n : ℕ}
    (c : Fin n → R) : (ofFn n c).eval₂ f t = ∑ j, f (c j) * t ^ (j : ℕ) := by
  simp only [ofFn_eq_sum_monomial, eval₂_finsetSum, eval₂_monomial]

/-- Evaluating the polynomial with coefficient vector `c` at `t` is the sum of `c j * t ^ j`. -/
@[simp]
theorem _root_.Polynomial.eval_ofFn (t : R) {n : ℕ} (c : Fin n → R) :
    (ofFn n c).eval t = ∑ j, c j * t ^ (j : ℕ) := by
  simp only [← eval₂_id, eval₂_ofFn, RingHom.id_apply]

/-- The coefficient of the product of two polynomials given by coefficient vectors is the
convolution over bounded pairs of indices of total degree equal to the requested degree. -/
theorem _root_.Polynomial.coeff_ofFn_mul_ofFn {m n : ℕ} (a : Fin m → R) (b : Fin n → R)
    (j : ℕ) :
    (ofFn m a * ofFn n b).coeff j =
      ∑ l : Fin m × Fin n with (l.1 : ℕ) + (l.2 : ℕ) = j, a l.1 * b l.2 := by
  rw [ofFn_eq_sum_monomial, ofFn_eq_sum_monomial, Finset.sum_mul_sum, finsetSum_coeff]
  simp only [finsetSum_coeff, monomial_mul_monomial, coeff_monomial_apply, @eq_comm ℕ j]
  rw [Finset.sum_filter, Fintype.sum_prod_type]

/-- The coefficients of `v(X) · w(X ^ s)`: coefficient `q` collects the products `v i * w j` with
`s * j + i = q`. -/
theorem _root_.Polynomial.coeff_ofFn_mul_ofFn_comp_X_pow {k l : ℕ} (v : Fin k → R)
    (w : Fin l → R) (s q : ℕ) :
    (ofFn k v * (ofFn l w).comp (X ^ s)).coeff q =
      ∑ j : Fin l, ∑ i : Fin k, if s * j + i = q then v i * w j else 0 := by
  simp only [ofFn_eq_sum_monomial, sum_comp, monomial_comp, Finset.sum_mul_sum, ← pow_mul,
    C_mul_X_pow_eq_monomial, monomial_mul_monomial, finsetSum_coeff, coeff_monomial,
    Finsupp.single_apply, @eq_comm ℕ q]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm (i : ℕ)]

-- Mathlib's `ofFn` takes `[DecidableEq R]`, so this instance occurs in the statement.
/-- The coordinate vector with value one at `l` reconstructs the monomial `X ^ l.val`. -/
@[simp]
theorem _root_.Polynomial.ofFn_single {n : ℕ} (l : Fin n) :
    ofFn n (fun i => if i = l then (1 : R) else 0) = X ^ l.val := by
  simp [ofFn_eq_sum_monomial, apply_ite (monomial _), monomial_one_right_eq_X_pow]

/-- A polynomial of degree below `n` is recovered from its vector of first `n` coefficients.
This is the `degree` form of `Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt`, which also covers
the zero polynomial. -/
theorem _root_.Polynomial.ofFn_comp_toFn_eq_id_of_degree_lt {n : ℕ} {p : R[X]} (h : p.degree < n) :
    ofFn n (toFn n p) = p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · exact ofFn_comp_toFn_eq_id_of_natDegree_lt ((natDegree_lt_iff_degree_lt hp).mpr h)

/-- The polynomial with coefficient vector `v` of length `n` has `natDegree` at most `n - 1`.
Unlike `Polynomial.ofFn_natDegree_lt`, this also covers the empty vector. -/
theorem _root_.Polynomial.natDegree_ofFn_le_sub_one {n : ℕ} (v : Fin n → R) :
    (ofFn n v).natDegree ≤ n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Nat.le_sub_one_of_lt (ofFn_natDegree_lt hn v)

/-- `(X - t) ^ r` divides the polynomial with coefficient vector `f` if and only if its Taylor
coefficients of order `< r` at `t` vanish. -/
theorem _root_.Polynomial.X_sub_C_pow_dvd_ofFn_iff {R : Type*} [CommRing R] [DecidableEq R]
    (t : R) (r : ℕ) {n : ℕ} (f : Fin n → R) :
    (X - C t) ^ r ∣ ofFn n f ↔
      ∀ k < r, ∑ i : Fin n, f i * (t ^ ((i : ℕ) - k) * ((i : ℕ).choose k : R)) = 0 := by
  rw [ofFn_eq_sum_monomial, X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  refine forall₂_congr fun k _ ↦ ?_
  simp [← C_mul_X_pow_eq_monomial, coeff_X_add_C_pow]

/-- If a basis `b` of the span of finitely many vectors `Qⱼ` is given, the polynomials
`∑ⱼ (b.repr Qⱼ k) Tʲ`, one for each basis index `k`, are linearly independent. -/
theorem linearIndependent_ofFn_repr {R : Type*} [CommSemiring R] [DecidableEq R] {M : Type*}
    [AddCommMonoid M] [Module R M] {ι : Type*} {N : ℕ}
    (Q : Fin N → M) (b : Module.Basis ι R (Submodule.span R (Set.range Q))) :
    LinearIndependent R fun k : ι ↦
      ofFn N fun j ↦ b.repr ⟨Q j, Submodule.subset_span (Set.mem_range_self j)⟩ k := by
  classical
  have hv : Submodule.span R (Set.range fun j : Fin N ↦
      (⟨Q j, Submodule.subset_span (Set.mem_range_self j)⟩ : Submodule.span R (Set.range Q))) =
      ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff _ _).mpr rfl
  -- Adapted from the proof of Mathlib's `Module.Basis.linearIndependent_coord`.
  -- Two combinations with equal polynomials give linear forms on the span agreeing on every `Qⱼ`.
  refine linearIndependent_iff'ₛ.2 fun s f g h i hi ↦ ?_
  have hφ : ∑ k ∈ s, f k • b.coord k = ∑ k ∈ s, g k • b.coord k :=
    LinearMap.ext_on_range hv fun j ↦ by simpa [mul_comm] using congr_fun congr(toFn N $h) j
  simpa [hi, Finsupp.single_apply] using congr($hφ (b i))

end TauCeti
