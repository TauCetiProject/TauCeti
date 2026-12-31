/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Algebra.Polynomial.QuadraticDiscriminant

/-!
# The characteristic polynomial of a `2 × 2` matrix

Mathlib's `Matrix.charpoly_fin_two` records the characteristic polynomial of a `2 × 2` matrix as
`X ^ 2 - C M.trace * X + C M.det`. This file records the *homogeneous* two-variable form of the
same fact, evaluated directly as a determinant rather than through `Polynomial`:

`(r • M - s • 1).det = M.det * r ^ 2 - M.trace * (r * s) + s ^ 2`.

The two are close. Applying `charpoly_fin_two` to `r • M`, evaluating at `s` with
`Matrix.eval_charpoly`, and simplifying the resulting `Matrix.trace_smul` and `Matrix.det_smul`
does prove the identity below — in about twice the lines, and only over a `[Nontrivial R]`, which
`charpoly_fin_two` requires and the statement here does not. For this identity, what the file
adds is therefore the *name* and the `Polynomial`-free form: an equation between two ring elements
over any `CommRing`, which is the shape a caller with matrix data in hand wants to rewrite with.

Read as a binary quadratic form in `(r, s)`, the right-hand side has leading coefficient `M.det`,
middle coefficient `-M.trace` and constant coefficient `1`, so its discriminant is
`M.trace ^ 2 - 4 * M.det` — which is Mathlib's `Matrix.discr` by `Matrix.discr_fin_two`.

Conversely, the characteristic polynomial itself is determined by the trace and determinant, which
its coefficients recover over any commutative ring. This file states that as an equivalence between
equal characteristic polynomials and equal (trace, determinant), with no `[Nontrivial R]`.

The same coefficient reading descends the trace: if the characteristic polynomial of `M` over an
`A`-algebra comes from `P` over `A`, and `P` maps to `(X - u) (X - v)` along a ring hom
`f : A →+* F`, then the trace of `M` is the image of some `t : A` with `f t = u + v`. For the
residue map of a local ring `A`, this is integrality of the trace with residue `u + v`.

Over a field, trace and determinant also decide when the eigenvalues have a prescribed ratio `q`:
for `q ≠ 0` and determinant `q s`, the characteristic polynomial is `(X - a) (X - q a)` for some
`a` exactly when `trace ^ 2 = (q + 1) ^ 2 s` and `s` is a square. This is the shape of the
level-raising condition for modular forms at an auxiliary prime `q`, where the eigenvalues of
Frobenius at `q` are required to have ratio `q`.

## Main results

* `TauCeti.Matrix.det_smul_sub_smul_one_fin_two`: the identity displayed above.
* `TauCeti.Matrix.det_smul_sub_smul_one_of_card_eq_two`: the same for a square matrix on any
  index type of cardinality two, matching the relationship Mathlib's
  `Matrix.charpoly_of_card_eq_two` bears to `Matrix.charpoly_fin_two`.
* `Matrix.det_one_sub_fin_two`, `Matrix.det_one_add_fin_two`: the values
  `det (1 ∓ M) = 1 ∓ trace M + det M` of the pencil at `r = s = ∓1`, which govern the eigenvalues
  `± 1` of `M`.
* `Matrix.trace_sq_eq_one_add_det_sq_iff_fin_two`: `trace M ^ 2 = (1 + det M) ^ 2` exactly when
  `1` or `-1` is a root of the characteristic polynomial of `M`, through the factorization
  `Matrix.det_one_sub_mul_det_one_add_fin_two`.
* `Matrix.charpoly_eq_charpoly_iff_fin_two`: two `2 × 2` matrices have the same characteristic
  polynomial exactly when they have the same trace and determinant, over any commutative ring.
* `Matrix.charpolyRev_fin_two`: the reversed characteristic polynomial
  `det (1 - X M) = 1 - trace M X + det M X ^ 2`.
* `Matrix.mem_aroots_charpoly_iff_fin_two`: `z` is a root of the characteristic polynomial of `M`
  in a domain exactly when `z ^ 2 - trace M z + det M = 0`.
* `TauCeti.exists_algebraMap_eq_trace_fin_two`: a `2 × 2` matrix whose characteristic
  polynomial comes from `P` over `A`, where `P` maps to `(X - u) (X - v)` along `f : A →+* F`,
  has trace the image of some `t : A` with `f t = u + v`.
* `Matrix.exists_charpoly_eq_X_sub_C_mul_X_sub_C_mul_iff_fin_two`: over a field and for `q ≠ 0`,
  a `2 × 2` matrix of determinant `q s` has characteristic polynomial `(X - a) (X - q a)` exactly
  when `trace ^ 2 = (q + 1) ^ 2 s` and `s` is a square. It is read off from the quadratic
  criterion `Polynomial.exists_X_sub_C_mul_X_sub_C_mul_eq_iff`.
* `Matrix.mem_spectrum_iff_of_card_eq_two`: over a field, `z` is an eigenvalue of a square matrix
  `A` indexed by a two-element type exactly when `z ^ 2 - trace A z + det A = 0`;
  `Matrix.spectrum_eq_pair_of_card_eq_two` reads off the spectrum `{μ, ν}` once
  `trace A = μ + ν` and `det A = μ ν`. `Matrix.mem_spectrum_iff_fin_two` and
  `Matrix.spectrum_eq_pair_fin_two` are the `Fin 2` cases.

## Provenance

Ported from the AINTLIB `HasseWeil` project (Apache-2.0), revision `513e83879e2f`, file
`HasseWeil/WeilPairing/MatrixDet.lean`, declarations `det_smul_sub_smul_one_fin_two` and
`det_one_sub_fin_two` (here `Matrix.det_one_sub_fin_two`). Its `+` companion
`Matrix.det_one_add_fin_two` is adapted from the same source.

The source's `det_smul_sub_smul_one_fin_two_of`, which rewrites the identity under hypotheses
`M.det = q` and `M.trace = t`, is deliberately not ported: it is a one-line consequence better
written at its call sites than carried as API. `TauCeti.exists_algebraMap_eq_trace_fin_two` is
not from that source.
-/

public section

open Matrix

namespace TauCeti.Matrix

/-- The determinant of the pencil `r • M - s • 1` of a `2 × 2` matrix, as a binary quadratic form
in `(r, s)` whose coefficients are the determinant and the trace of `M`.

This is the homogeneous form of `Matrix.charpoly_fin_two`, from which it can also be derived by
applying that lemma to the matrix `r • M` and evaluating the resulting polynomial at the scalar
`s`; stated directly it needs no `[Nontrivial R]` hypothesis and no `Polynomial`. -/
theorem det_smul_sub_smul_one_fin_two {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (r s : R) :
    (r • M - s • (1 : Matrix (Fin 2) (Fin 2) R)).det
      = M.det * r ^ 2 - M.trace * (r * s) + s ^ 2 := by
  have hlit : r • M - s • (1 : Matrix (Fin 2) (Fin 2) R)
      = !![r * M 0 0 - s, r * M 0 1; r * M 1 0, r * M 1 1 - s] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hlit, det_fin_two_of, det_fin_two M, trace_fin_two M]
  ring

/-- The pencil determinant of a square matrix on any index type of cardinality two, as a binary
quadratic form in `(r, s)` with coefficients the determinant and trace of `M`.

This is `det_smul_sub_smul_one_fin_two` transported along an equivalence `n ≃ Fin 2`, in the same
relationship that Mathlib's `Matrix.charpoly_of_card_eq_two` bears to `Matrix.charpoly_fin_two`. -/
theorem det_smul_sub_smul_one_of_card_eq_two {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (M : Matrix n n R) (hn : Fintype.card n = 2) (r s : R) :
    (r • M - s • (1 : Matrix n n R)).det = M.det * r ^ 2 - M.trace * (r * s) + s ^ 2 := by
  let e : n ≃ Fin 2 := Fintype.equivFinOfCardEq hn
  have hsub : (r • M - s • (1 : Matrix n n R)).submatrix e.symm e.symm
      = r • M.submatrix e.symm e.symm - s • (1 : Matrix (Fin 2) (Fin 2) R) := by
    simp [Matrix.submatrix_sub, Matrix.submatrix_smul]
  -- `trace` is transported by hand: Mathlib has `det_submatrix_equiv_self` but no trace analogue.
  have htr : (M.submatrix e.symm e.symm).trace = M.trace :=
    Equiv.sum_comp e.symm fun j => M j j
  rw [← det_submatrix_equiv_self e.symm, hsub, det_smul_sub_smul_one_fin_two,
    det_submatrix_equiv_self e.symm, htr]

end TauCeti.Matrix

namespace Matrix

/-- The determinant of `1 - M` for a `2 × 2` matrix `M`: `det (1 - M) = 1 - trace M + det M`. It
vanishes exactly when `1` is a root of the characteristic polynomial of `M`. -/
theorem det_one_sub_fin_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    (1 - M).det = 1 - M.trace + M.det := by
  have h := TauCeti.Matrix.det_smul_sub_smul_one_fin_two M (-1) (-1)
  simp only [neg_smul, one_smul, sub_neg_eq_add, neg_add_eq_sub] at h
  rw [h]
  ring

/-- The determinant of `1 + M` for a `2 × 2` matrix `M`: `det (1 + M) = 1 + trace M + det M`. It
vanishes exactly when `-1` is a root of the characteristic polynomial of `M`. -/
theorem det_one_add_fin_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    (1 + M).det = 1 + M.trace + M.det := by
  have h := TauCeti.Matrix.det_smul_sub_smul_one_fin_two M 1 (-1)
  simp only [one_smul, neg_smul, sub_neg_eq_add, add_comm M] at h
  rw [h]
  ring

/-- The product of the values `det (1 ∓ M)` of the pencil of a `2 × 2` matrix `M` is
`(1 + det M) ^ 2 - trace M ^ 2`. -/
theorem det_one_sub_mul_det_one_add_fin_two {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    (1 - M).det * (1 + M).det = (1 + M.det) ^ 2 - M.trace ^ 2 := by
  rw [det_one_sub_fin_two, det_one_add_fin_two]
  ring

/-- A `2 × 2` matrix `M` over a ring without zero divisors satisfies
`trace M ^ 2 = (1 + det M) ^ 2` exactly when `1` or `-1` is a root of its characteristic
polynomial, that is, when `det (1 - M) = 0` or `det (1 + M) = 0`. -/
theorem trace_sq_eq_one_add_det_sq_iff_fin_two {R : Type*} [CommRing R] [NoZeroDivisors R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    M.trace ^ 2 = (1 + M.det) ^ 2 ↔ (1 - M).det = 0 ∨ (1 + M).det = 0 := by
  rw [← mul_eq_zero, det_one_sub_mul_det_one_add_fin_two, sub_eq_zero, eq_comm]

/-- Two `2 × 2` matrices have the same characteristic polynomial exactly when they have the same
trace and the same determinant. -/
theorem charpoly_eq_charpoly_iff_fin_two {R : Type*} [CommRing R]
    (M N : Matrix (Fin 2) (Fin 2) R) :
    M.charpoly = N.charpoly ↔ M.trace = N.trace ∧ M.det = N.det := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨htr, hdet⟩ ↦ ?_⟩
  · rw [trace_eq_neg_charpoly_coeff, trace_eq_neg_charpoly_coeff, h]
  · rw [det_eq_sign_charpoly_coeff, det_eq_sign_charpoly_coeff, h]
  · nontriviality R
    rw [charpoly_fin_two, charpoly_fin_two, htr, hdet]

open Polynomial in
/-- The reversed characteristic polynomial of a `2 × 2` matrix:
`det (1 - X M) = 1 - trace M X + det M X ^ 2`. -/
theorem charpolyRev_fin_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.charpolyRev = 1 - C M.trace * X + C M.det * X ^ 2 := by
  simp only [charpolyRev, det_fin_two, trace_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.map_apply, one_apply_eq, one_apply_ne zero_ne_one,
    one_apply_ne one_ne_zero, map_add, map_sub, map_mul]
  ring

open Polynomial in
/-- An element `z` of a domain `S` is a root of the characteristic polynomial of a `2 × 2` matrix
`A` over `R` exactly when `z ^ 2 - trace A z + det A = 0`. -/
theorem mem_aroots_charpoly_iff_fin_two {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] (A : Matrix (Fin 2) (Fin 2) R) (z : S) :
    z ∈ A.charpoly.aroots S ↔
      z ^ 2 - algebraMap R S A.trace * z + algebraMap R S A.det = 0 := by
  have := (algebraMap R S).domain_nontrivial
  rw [mem_aroots', and_iff_right ((charpoly_monic A).map _).ne_zero, charpoly_fin_two]
  simp

end Matrix

namespace TauCeti

open Polynomial Matrix

variable {A K F : Type*} [CommRing A] [CommRing K] [Algebra A K] [Ring F]

/-- If the characteristic polynomial of a `2 × 2` matrix `M` over an `A`-algebra comes from `P`
over `A`, and `P` maps to `(X - C u) * (X - C v)` along a ring hom `f : A →+* F`, then the trace
of `M` is the image of some `t : A` with `f t = u + v`.

For the residue map of a local ring `A`, this says that the trace is integral and its residue is
the sum of the residual roots of `P`. -/
theorem exists_algebraMap_eq_trace_fin_two {M : Matrix (Fin 2) (Fin 2) K} {P : A[X]}
    {f : A →+* F} {u v : F} (hP : P.map (algebraMap A K) = M.charpoly)
    (hPf : P.map f = (X - C u) * (X - C v)) :
    ∃ t : A, algebraMap A K t = M.trace ∧ f t = u + v := by
  refine ⟨-P.coeff 1, by simp [trace_eq_neg_charpoly_coeff, ← hP], ?_⟩
  have h : f (P.coeff 1) = -u - v := by
    simpa [mul_sub, sub_mul, coeff_X, coeff_C] using
      congrArg (fun p : F[X] => p.coeff 1) hPf
  rw [map_neg, h]
  abel

end TauCeti

namespace Matrix

open Polynomial

variable {K : Type*} [Field K]

/-- A `2 × 2` matrix `A` over a field with `det A = q s` and `q ≠ 0` has characteristic polynomial
`(X - a) (X - q a)` for some `a`, that is, eigenvalues of ratio `q`, exactly when
`trace A ^ 2 = (q + 1) ^ 2 s` and `s` is a square. -/
theorem exists_charpoly_eq_X_sub_C_mul_X_sub_C_mul_iff_fin_two (A : Matrix (Fin 2) (Fin 2) K)
    {q s : K} (hq : q ≠ 0) (hA : A.det = q * s) :
    (∃ a, A.charpoly = (X - C a) * (X - C (q * a))) ↔
      A.trace ^ 2 = (q + 1) ^ 2 * s ∧ IsSquare s := by
  rw [← Polynomial.exists_X_sub_C_mul_X_sub_C_mul_eq_iff hq, charpoly_fin_two, hA]
  exact exists_congr fun _ => eq_comm

/-- An element `z` of a field `K` is an eigenvalue of a square matrix `A` over `K` indexed by a
two-element type exactly when `z ^ 2 - trace A z + det A = 0`. -/
theorem mem_spectrum_iff_of_card_eq_two {n : Type*} [Fintype n] [DecidableEq n]
    (hn : Fintype.card n = 2) (A : Matrix n n K) (z : K) :
    z ∈ spectrum K A ↔ z ^ 2 - A.trace * z + A.det = 0 := by
  rw [mem_spectrum_iff_isRoot_charpoly, A.charpoly_of_card_eq_two hn]
  simp

/-- An element `z` of a field `K` is an eigenvalue of a `2 × 2` matrix `A` over `K` exactly when
`z ^ 2 - trace A z + det A = 0`. -/
theorem mem_spectrum_iff_fin_two (A : Matrix (Fin 2) (Fin 2) K) (z : K) :
    z ∈ spectrum K A ↔ z ^ 2 - A.trace * z + A.det = 0 :=
  mem_spectrum_iff_of_card_eq_two (Fintype.card_fin 2) A z

/-- A square matrix over a field, indexed by a two-element type, with trace `μ + ν` and
determinant `μ ν` has spectrum `{μ, ν}`. -/
theorem spectrum_eq_pair_of_card_eq_two {n : Type*} [Fintype n] [DecidableEq n]
    (hn : Fintype.card n = 2) {A : Matrix n n K} {μ ν : K}
    (htr : A.trace = μ + ν) (hdet : A.det = μ * ν) : spectrum K A = {μ, ν} := by
  ext z
  rw [mem_spectrum_iff_of_card_eq_two hn, htr, hdet, Set.mem_insert_iff, Set.mem_singleton_iff,
    show z ^ 2 - (μ + ν) * z + μ * ν = (z - μ) * (z - ν) by ring, mul_eq_zero, sub_eq_zero,
    sub_eq_zero]

/-- A `2 × 2` matrix over a field with trace `μ + ν` and determinant `μ ν` has spectrum
`{μ, ν}`. -/
theorem spectrum_eq_pair_fin_two {A : Matrix (Fin 2) (Fin 2) K} {μ ν : K}
    (htr : A.trace = μ + ν) (hdet : A.det = μ * ν) : spectrum K A = {μ, ν} :=
  spectrum_eq_pair_of_card_eq_two (Fintype.card_fin 2) htr hdet

end Matrix
