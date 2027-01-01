/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.CharP.Two
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Trace identities for `2 × 2` matrices

By the Cayley–Hamilton theorem in size two, a `2 × 2` matrix `A` satisfies
`A ^ 2 = (trace A) • A - (det A) • 1`, so its powers obey the linear recurrence
`A ^ (n + 2) = (trace A) • A ^ (n + 1) - (det A) • A ^ n`, and so do their traces. Over a linearly
ordered commutative ring this controls the powers of a hyperbolic matrix of determinant one: if
`2 < trace A` then the traces of the powers of `A` increase strictly, so `2 < trace (A ^ n)` for
every `n ≠ 0`; hence if `2 < |trace A|` then `2 < |trace (A ^ n)|` for every `n ≠ 0`. In particular
no nonzero power of such a matrix is `± 1`. For determinant one, `2 < |trace A|` is equivalent to
Mathlib's `Matrix.IsHyperbolic A`, whose discriminant is `trace A ^ 2 - 4`.
The criteria `Matrix.trace_pow_lt_neg_two_iff` and `Matrix.two_lt_trace_pow_iff` distinguish
the two hyperbolic cases. Only odd powers of a negative hyperbolic matrix have trace below
`-2`, and its nonzero even powers have trace above `2`.

Every power of `A` is a combination `a • A - b • 1`, whose discriminant is `a ^ 2` times that of
`A`; so if `|trace A| ≤ 2` and `det A = 1` then `|trace (A ^ n)| ≤ 2` for every `n`. Since
`det (1 - A ^ n) = 2 - trace (A ^ n)` for determinant one, this gives the sign of `det (1 - A ^ n)`,
which decides whether `1` is an eigenvalue of `A ^ n`, for all iterates at once: it is negative for
`2 < trace A`, alternates as `(-1) ^ (n + 1)` for `trace A < -2`, and is nonnegative for
`|trace A| ≤ 2`. Hence, when `A ^ n` is nondegenerate, the sign of `det (1 - A ^ n)` is that of
`det (1 - A)` for `n` odd and the product of the signs of `det (1 ∓ A)` for `n` even; and, when
`det (1 + A ^ n) ≠ 0`, the sign of `det (1 + A ^ n)` is that of `det (1 + A)` for `n` odd and `+`
for `n` even, since `det (1 + A ^ 2) = (trace A) ^ 2`.

Over a field, if `trace A ≠ 0` and `A ^ 2 = c • 1` then `trace A • A = (c + det A) • 1`, so `A`
is scalar. In characteristic two `A ^ 2` has trace `(trace A) ^ 2`, so by induction `A` is scalar
as soon as some power `A ^ 2 ^ n` is.

The **Fricke trace identity** expresses the trace of a commutator in `SL(2, R)` through the traces
of the two matrices and of their product:
`tr ⁅A, B⁆ = tr A ^ 2 + tr B ^ 2 + tr (A B) ^ 2 - tr A tr B tr (A B) - 2`. Alternatively, the
trace of a commutator differs from `2` by minus the determinant of the additive commutator:
`tr ⁅A, B⁆ - 2 = -det (A B - B A)`, since `⁅A, B⁆ - 1 = (A B - B A) A⁻¹ B⁻¹` and
`det (M - 1) = 2 - tr M` for `M ∈ SL(2, R)`.

In `SL(2, R)` the inverse `A⁻¹` is the adjugate `tr A • 1 - A`, so `A + A⁻¹ = tr A • 1`, and
`tr A⁻¹ = tr A`, `tr (A⁻¹ B) = tr A tr B - tr (A B)` and `tr (A⁻¹ B⁻¹) = tr (A B)`; in `GL(2, R)`,
`A + det A • A⁻¹ = tr A • 1` and `tr A⁻¹ = (det A)⁻¹ tr A`. These reduce the trace of a word in two
matrices of `SL(2, R)` to the three traces `tr A`, `tr B`, `tr (A B)`. For three `2 × 2` matrices,
the traces of `A B C` and `A C B` have a sum and a product given by polynomials in the traces and
determinants of `A`, `B`, `C` and the traces of their pairwise products; in `SL(2, R)` these are
the **Fricke relations**, which make `tr (A B C)` and `tr (A C B)` the two roots of a monic
quadratic over the six traces `tr A, tr B, tr C, tr (A B), tr (B C), tr (A C)`.

For an invertible `2 × 2` matrix `g` over a commutative ring, `det g • g⁻¹` is the adjugate
`tr g • 1 - g`, so multiplying by `h` and taking traces gives the rank-two trace identity
`det g * tr (g⁻¹ h) - tr g * tr h + tr (g h) = 0` in `GL₂(A)`. Together with `tr 1 = 2`,
`tr (g h) = tr (h g)` and multiplicativity of `det`, it is what the pair
`(tr ∘ ρ, det ∘ ρ)` of a representation `ρ : Γ →* GL₂(A)` satisfies.

These are the matrix inputs for reading off the order of an element of `SL(2, R)` or `PSL(2, R)`
from its trace, and for recognizing a commutator as hyperbolic. The real elliptic case, where the
trace is `2 cos θ`, is in `TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic`.

For a ring map `ρ : S → M₂(A)` sending an idempotent `e` to `diag(1, 0)`, the traces of
`ρ(e u)` and `ρ((1 - e) u)` are the diagonal entries of `ρ(u)`, and the trace of
`ρ(e y (1 - e) z)` is the product of the upper right entry of `ρ(y)` and the lower left entry of
`ρ(z)`. These read the entries of a matrix realization of a pseudocharacter off its trace.

## Main results

* `Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two`: the Cayley–Hamilton identity in size two.
* `Matrix.pow_add_two_fin_two`, `Matrix.trace_pow_add_two_fin_two`: the Cayley–Hamilton recurrence
  for the powers of a `2 × 2` matrix and for their traces.
* `Matrix.mul_sub_mul_eq_smul_sub_of_trace_eq_of_det_eq_fin_two`: for `2 × 2` matrices `A`, `B`
  of equal trace and determinant, `M A - B M = (α + β tr A + δ det A) • (A - B)` for
  `M = α • 1 + β • (A + B) + δ • (B A)`.
* `Matrix.mul_add_mul_eq_fin_two`: the polarized Cayley–Hamilton identity, expressing the
  anticommutator `A * B + B * A` through traces; hence
  `Matrix.mul_eq_neg_mul_of_trace_eq_zero_fin_two`: traceless matrices with traceless product
  anticommute.
* `Matrix.trace_mul_mul_add_trace_mul_mul_fin_two`,
  `Matrix.trace_mul_mul_mul_trace_mul_mul_fin_two`: the sum and the product of `tr (A B C)` and
  `tr (A C B)` for three `2 × 2` matrices.
* `Matrix.two_lt_trace_pow`, `Matrix.two_lt_abs_trace_pow`: the nonzero powers of a
  determinant-one matrix of trace (respectively absolute trace) greater than `2` again have that
  property.
* `Matrix.exists_pow_eq_smul_sub_smul_one_fin_two`, `Matrix.discr_smul_sub_smul_one_fin_two`,
  `Matrix.exists_discr_pow_eq_sq_mul_fin_two`: the powers of a `2 × 2` matrix are combinations of
  the matrix and `1`, and their discriminants are square multiples of its discriminant.
* `Matrix.det_one_sub_eq_two_sub_trace_of_det_eq_one`,
  `Matrix.det_one_add_eq_two_add_trace_of_det_eq_one`: `det (1 ∓ A) = 2 ∓ trace A` for a
  determinant-one matrix `A`.
* `Matrix.det_one_add_eq_four_of_det_one_sub_eq_zero`: `det (1 + A) = 4` for a determinant-one
  matrix `A` with eigenvalue `1`.
* `Matrix.det_sq_sub_smul_one_fin_two`:
  `det (A ^ 2 - s • 1) = (det A + s) ^ 2 - s * (trace A) ^ 2`; hence
  `Matrix.det_sq_sub_smul_one_fin_two_of_det_eq`: for `det A = q s` this is
  `s ((q + 1) ^ 2 s - (trace A) ^ 2)`.
* `Matrix.det_one_add_sq_of_det_one_add_eq_zero`: `det (1 + A ^ 2) = 2 + 2 (det A) ^ 2` for a
  matrix `A` with eigenvalue `-1`, that is with `det (1 + A) = 0`.
* `Matrix.exists_charpoly_eq_X_sub_C_mul_X_sub_C_mul_iff_det_sq_sub_smul_one_eq_zero_fin_two`:
  over a field, for `det A = q s` with `q ≠ 0` and `s ≠ 0`, the characteristic polynomial of `A` is
  `(X - a) (X - q a)` for some `a` exactly when `A ^ 2 - s • 1` is singular and `s` is a square.
* `Matrix.mul_eq_neg_sq_of_trace_eq_zero_of_det_eq_zero_fin_two`: `Y₀₁ Y₁₀ = -Y₀₀²` for a `2 × 2`
  matrix of trace zero and determinant zero.
* `Matrix.eq_zero_of_isDiag_of_trace_eq_zero_of_det_eq_zero_fin_two`: such a matrix that is
  diagonal is zero.
* `Matrix.setOf_trace_eq_zero_det_eq_zero_ne_zero_eq_union`,
  `Matrix.disjoint_setOf_trace_eq_zero_det_eq_zero_ne_zero`: over a linearly ordered commutative
  ring, the punctured nilpotent cone `{Y | tr Y = 0, det Y = 0, Y ≠ 0}` is the disjoint union of
  the half with `Y₀₁ ≥ 0 ≥ Y₁₀` and the half with `Y₀₁ ≤ 0 ≤ Y₁₀`.
* `Matrix.mem_range_scalar_of_sq_mem_range_scalar_of_trace_ne_zero_fin_two`: over a field, a
  `2 × 2` matrix with nonzero trace and a scalar square is scalar.
* `Matrix.mem_range_scalar_of_pow_two_pow_mem_range_scalar_fin_two`: in characteristic two, a
  `2 × 2` matrix with nonzero trace and a scalar `2 ^ n`-th power is scalar.
* `Matrix.trace_ne_zero_or_sub_ne_zero_of_det_eq_one_fin_two`: a determinant-one matrix is not
  both traceless and symmetric.
* `Matrix.abs_trace_pow_le_two`: the powers of a determinant-one matrix of trace at most `2` in
  absolute value again have this property.
* `Matrix.det_one_sub_pow_neg_of_two_lt_trace`, `Matrix.det_one_sub_pow_neg_of_trace_lt_neg_two`,
  `Matrix.det_one_sub_pow_pos_of_trace_lt_neg_two`,
  `Matrix.det_one_sub_pow_nonneg_of_abs_trace_le_two`: the sign of `det (1 - A ^ n)` for a
  determinant-one matrix `A`, according to its trace.
* `Matrix.sign_det_one_sub_pow_of_trace_lt_neg_two`: for a determinant-one matrix of trace less
  than `-2`, the sign of `det (1 - A ^ n)` is `(-1) ^ (n + 1)` for `n ≠ 0`.
* `Matrix.det_one_sub_pow_ne_zero_of_two_lt_abs_trace`: for a determinant-one matrix of trace of
  absolute value greater than `2`, every nonzero power `A ^ n` has `det (1 - A ^ n) ≠ 0`.
* `Matrix.abs_trace_le_two_of_det_one_sub_pow_eq_zero`,
  `Matrix.det_one_add_nonneg_of_det_one_sub_pow_eq_zero`: conversely, a determinant-one matrix with
  a nonzero power of eigenvalue `1` has trace of absolute value at most `2`, so `det (1 + A) ≥ 0`.
* `Matrix.det_one_sub_sq_eq_zero_iff_trace_eq_neg_two`,
  `Matrix.det_one_sub_pow_of_trace_eq_neg_two`: detect degeneracy at the double cover and
  compute the return determinants of all iterates in the trace `-2` case.
* `Matrix.trace_pow_eq_two_of_trace_eq_two`: the powers of a determinant-one matrix of trace `2`
  have trace `2`.
* `Matrix.charpoly_pow_of_sub_one_sq_eq_zero_fin_two`: if `(A - 1) ^ 2 = 0` and an off-diagonal
  entry of `A` is regular, the powers of `A` have characteristic polynomial `(X - 1) ^ 2`.
* `Matrix.sign_det_one_sub_pow_succ_of_det_eq_one`: for a determinant-one matrix, the signs of
  `det (1 - A ^ n)` over the nondegenerate powers follow a geometric sequence.
* `Matrix.sign_det_one_sub_pow_of_odd`, `Matrix.sign_det_one_sub_pow_of_even`,
  `Matrix.sign_det_one_add_pow_of_odd`, `Matrix.sign_det_one_add_pow_of_even`: the signs of
  `det (1 ∓ A ^ n)` for a determinant-one matrix, according to the parity of `n`.
* `Matrix.isHyperbolic_iff_two_lt_abs_trace`: a determinant-one matrix is hyperbolic exactly when
  its trace has absolute value greater than `2`.
* `Matrix.isElliptic_iff_abs_trace_lt_two`: a determinant-one matrix is elliptic exactly when its
  trace has absolute value less than `2`.
* `Matrix.IsElliptic.map_intCast`: an elliptic integer matrix is elliptic in every linearly
  ordered commutative ring.
* `Matrix.SpecialLinearGroup.sq_eq_neg_one_of_trace_eq_zero`,
  `Matrix.SpecialLinearGroup.pow_three_eq_neg_one_of_trace_eq_one`: an element of `SL(2, R)` of
  trace `0` squares to `-1`, and one of trace `1` has cube `-1`, as for `S = !![0, -1; 1, 0]` and
  `S * T = !![0, -1; 1, 1]` in `SL(2, ℤ)`.
* `Matrix.SpecialLinearGroup.trace_commutatorElement_fin_two`: the Fricke trace identity.
* `Matrix.SpecialLinearGroup.trace_commutatorElement_sub_two_fin_two`: the trace of a commutator
  through the determinant of the additive commutator.
* `Matrix.GeneralLinearGroup.det_mul_trace_inv_mul_sub_trace_mul_trace_add_trace_mul_fin_two`:
  `det g * tr (g⁻¹ h) - tr g * tr h + tr (g h) = 0` in `GL₂(A)`.
* `Matrix.GeneralLinearGroup.coe_add_det_smul_coe_inv_fin_two`,
  `Matrix.GeneralLinearGroup.trace_inv_fin_two`: `A + det A • A⁻¹ = tr A • 1` and
  `tr A⁻¹ = (det A)⁻¹ tr A` in `GL₂(R)`.
* `Matrix.SpecialLinearGroup.coe_add_coe_inv_fin_two`,
  `Matrix.SpecialLinearGroup.trace_inv_fin_two`, `Matrix.SpecialLinearGroup.trace_inv_mul_fin_two`,
  `Matrix.SpecialLinearGroup.trace_mul_inv_fin_two`,
  `Matrix.SpecialLinearGroup.trace_inv_mul_inv_fin_two`,
  `Matrix.SpecialLinearGroup.trace_sq_mul_fin_two`: the basic trace identities of `SL(2, R)`.
* `Matrix.SpecialLinearGroup.trace_inv_mul_inv_mul_mul_fin_two`: the Fricke identity for the
  commutator `A⁻¹ B⁻¹ A B`.
* `Matrix.SpecialLinearGroup.trace_commutatorElement_eq_two_iff_fin_two`: a commutator has trace
  `2` exactly when the additive commutator has determinant zero.
* `Matrix.SpecialLinearGroup.trace_mul_mul_add_trace_mul_mul_fin_two`,
  `Matrix.SpecialLinearGroup.trace_mul_mul_mul_trace_mul_mul_fin_two`: the three-generator Fricke
  relations for the sum `tr (A B C) + tr (A C B)` and the product `tr (A B C) * tr (A C B)` in
  `SL(2, R)`.
* `Matrix.trace_apply_mul_of_apply_eq`, `Matrix.trace_apply_one_sub_mul_of_apply_eq`,
  `Matrix.trace_apply_mul_mul_one_sub_mul_of_apply_eq`: for a ring map `ρ : S → M₂(A)` with
  `ρ(e) = diag(1, 0)`, the traces of `ρ(e u)`, `ρ((1 - e) u)` and `ρ(e y (1 - e) z)` are the
  entries `ρ(u)₀₀`, `ρ(u)₁₁` and the product `ρ(y)₀₁ ρ(z)₁₀`.

## References

* Svetlana Katok, *Fuchsian Groups*, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, §2.1 (the classification of elements of `PSL(2, ℝ)` by their trace).
* William M. Goldman, *Trace coordinates on Fricke spaces of some simple hyperbolic surfaces*,
  in *Handbook of Teichmüller theory, Vol. II*, EMS, 2009, §2 (the basic trace identities and the
  trace of a commutator) and §5.1 (the sum and product relations for three generators).
* H. Vogt, *Sur les invariants fondamentaux des équations différentielles linéaires du second
  ordre*, Ann. Sci. École Norm. Sup. (3) 6 (1889), supplement, S3–S71, n° 1, formula (2) and
  n° 3, equation (11) (the trace identities of `SL(2)` and the product relation for three
  generators).
* G. Chenevier, arXiv:0809.0415v2, Lemma 1.9, p. 11 (the rank-two trace identity).
* CaptainSude, *Every elliptic curve over a CM number field is modular* (v1.0.0, 2026), Lemma 3.1
  and its proof (the Cayley–Hamilton argument for a square-zero `A - 1`, in a special case).
-/

public section

namespace Matrix

section CommRing

variable {R : Type*} [CommRing R]

/-- **Cayley–Hamilton in size two**: a `2 × 2` matrix `A` satisfies
`A ^ 2 = (trace A) • A - (det A) • 1`. -/
theorem sq_eq_trace_smul_sub_det_smul_one_fin_two (A : Matrix (Fin 2) (Fin 2) R) :
    A ^ 2 = A.trace • A - A.det • 1 := by
  have h := A.mul_adjugate
  rw [adjugate_fin_two_eq_trace_smul_one_sub, mul_sub, Matrix.mul_smul, mul_one] at h
  rw [sq, ← h, sub_sub_cancel]

/-- Let `A`, `B` be `2 × 2` matrices of equal trace and determinant. On the matrices
`M = α • 1 + β • (A + B) + δ • (B A)`, the map `M ↦ M A - B M` takes the value
`(α + β tr A + δ det A) • (A - B)`. -/
theorem mul_sub_mul_eq_smul_sub_of_trace_eq_of_det_eq_fin_two {A B : Matrix (Fin 2) (Fin 2) R}
    (htr : B.trace = A.trace) (hdet : B.det = A.det) (α β δ : R) :
    (α • 1 + β • (A + B) + δ • (B * A)) * A - B * (α • 1 + β • (A + B) + δ • (B * A)) =
      (α + β * A.trace + δ * A.det) • (A - B) := by
  -- Cayley–Hamilton: `A * A = tr A • A - det A • 1`, and the same for `B`.
  have hA := sq_eq_trace_smul_sub_det_smul_one_fin_two A
  have hB := sq_eq_trace_smul_sub_det_smul_one_fin_two B
  rw [sq] at hA hB
  rw [htr, hdet] at hB
  have hBAA : B * (A * A) = A.trace • (B * A) - A.det • B := by
    rw [hA, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
  have hBBA : B * (B * A) = A.trace • (B * A) - A.det • A := by
    rw [← Matrix.mul_assoc, hB, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc]
  linear_combination (norm := module) β • hA - β • hB + δ • hBAA - δ • hBBA

/-- **Cayley–Hamilton in size two**, as a recurrence for the powers of a `2 × 2` matrix. -/
theorem pow_add_two_fin_two (A : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    A ^ (n + 2) = A.trace • A ^ (n + 1) - A.det • A ^ n := by
  rw [pow_add, sq_eq_trace_smul_sub_det_smul_one_fin_two, mul_sub, Matrix.mul_smul,
    Matrix.mul_smul, mul_one, pow_succ]

/-- The traces of the powers of a `2 × 2` matrix satisfy the Cayley–Hamilton recurrence. -/
theorem trace_pow_add_two_fin_two (A : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    (A ^ (n + 2)).trace = A.trace * (A ^ (n + 1)).trace - A.det * (A ^ n).trace := by
  rw [pow_add_two_fin_two, trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]

/-- If a `2 × 2` matrix of determinant one has trace `2`, then so does every power of it: the
recurrence `tr A ^ (n + 2) = 2 tr A ^ (n + 1) - tr A ^ n` starts at `tr 1 = tr A = 2`. -/
theorem trace_pow_eq_two_of_trace_eq_two {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1)
    (htr : A.trace = 2) (n : ℕ) : (A ^ n).trace = 2 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [trace_one]
  | one => simpa using htr
  | more n h₀ h₁ => rw [trace_pow_add_two_fin_two, h₀, h₁, htr, hdet]; ring

open Polynomial in
/-- If `(A - 1) ^ 2 = 0` and some off-diagonal entry of the `2 × 2` matrix `A` is regular, then
every natural power of `A` has characteristic polynomial `(X - 1) ^ 2`. -/
theorem charpoly_pow_of_sub_one_sq_eq_zero_fin_two (A : Matrix (Fin 2) (Fin 2) R) {i j : Fin 2}
    (hij : i ≠ j) (hreg : IsRightRegular (A i j)) (hsq : (A - 1) ^ 2 = 0) (n : ℕ) :
    (A ^ n).charpoly = (X - 1) ^ 2 := by
  have h := sq_eq_trace_smul_sub_det_smul_one_fin_two (A - 1)
  rw [hsq, eq_comm, sub_eq_zero] at h
  have ht : (A - 1).trace = 0 := by
    apply hreg.mul_right_eq_zero_iff.mp
    simpa [one_apply_ne hij] using congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M i j) h
  have hd : (A - 1).det = 0 := by
    simpa [ht] using congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) h.symm
  have htr : A.trace = 2 := by
    simpa [trace_sub, trace_one, sub_eq_zero] using ht
  have hdet : A.det = 1 := by
    have e := det_one_add_fin_two (A - 1)
    rw [add_comm 1 (A - 1), sub_add_cancel, ht, hd, add_zero, add_zero] at e
    exact e
  have heq : (A ^ n).charpoly = (1 : Matrix (Fin 2) (Fin 2) R).charpoly := by
    rw [charpoly_eq_charpoly_iff_fin_two]
    simp [trace_pow_eq_two_of_trace_eq_two hdet htr, det_pow, hdet, trace_one]
  simpa [charpoly_one] using heq

/-- **Polarized Cayley–Hamilton in size two**: for `2 × 2` matrices `A` and `B`,
`A * B + B * A = trace A • B + trace B • A + (trace (A * B) - trace A * trace B) • 1`. -/
theorem mul_add_mul_eq_fin_two (A B : Matrix (Fin 2) (Fin 2) R) :
    A * B + B * A =
      A.trace • B + B.trace • A + ((A * B).trace - A.trace * B.trace) • (1 : Matrix _ _ R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Two traceless `2 × 2` matrices whose product is traceless anticommute. -/
theorem mul_eq_neg_mul_of_trace_eq_zero_fin_two {A B : Matrix (Fin 2) (Fin 2) R}
    (hA : A.trace = 0) (hB : B.trace = 0) (hAB : (A * B).trace = 0) : A * B = -(B * A) := by
  have h := mul_add_mul_eq_fin_two A B
  rw [hA, hB, hAB] at h
  simp only [zero_smul, add_zero, mul_zero, sub_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **The three-matrix sum relation in size two**: for `2 × 2` matrices `A`, `B`, `C`, the traces of
the two products `A B C` and `A C B` sum to
`tr A tr (B C) + tr B tr (A C) + tr C tr (A B) - tr A tr B tr C`. -/
theorem trace_mul_mul_add_trace_mul_mul_fin_two (A B C : Matrix (Fin 2) (Fin 2) R) :
    (A * B * C).trace + (A * C * B).trace =
      A.trace * (B * C).trace + B.trace * (A * C).trace + C.trace * (A * B).trace -
        A.trace * B.trace * C.trace := by
  -- Multiply the polarized Cayley–Hamilton identity for `B` and `C` by `A` and take traces.
  have h := congrArg (fun M => (A * M).trace) (mul_add_mul_eq_fin_two B C)
  simp only [mul_add, Matrix.mul_smul, mul_one, trace_add, trace_smul, smul_eq_mul,
    ← mul_assoc] at h
  linear_combination h

/-- **The three-matrix product relation in size two**: for `2 × 2` matrices `A`, `B`, `C`, the
product of the traces of `A B C` and `A C B` is a polynomial in the traces of `A`, `B`, `C`, of
their pairwise products, and in their determinants. For matrices of determinant one this is the
product relation of `Matrix.SpecialLinearGroup.trace_mul_mul_mul_trace_mul_mul_fin_two`. -/
theorem trace_mul_mul_mul_trace_mul_mul_fin_two (A B C : Matrix (Fin 2) (Fin 2) R) :
    (A * B * C).trace * (A * C * B).trace =
      A.det * (B * C).trace ^ 2 + B.det * (A * C).trace ^ 2 + C.det * (A * B).trace ^ 2 +
        A.trace ^ 2 * B.det * C.det + B.trace ^ 2 * A.det * C.det +
        C.trace ^ 2 * A.det * B.det - A.trace * B.trace * (A * B).trace * C.det -
        A.trace * C.trace * (A * C).trace * B.det - B.trace * C.trace * (B * C).trace * A.det +
        (A * B).trace * (A * C).trace * (B * C).trace - 4 * A.det * B.det * C.det := by
  simp only [trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Every power of a `2 × 2` matrix `A` is a linear combination `a • A - b • 1` of `A` and `1`, by
the Cayley–Hamilton identity in size two. -/
theorem exists_pow_eq_smul_sub_smul_one_fin_two (A : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    ∃ a b : R, A ^ n = a • A - b • 1 := by
  induction n with
  | zero => exact ⟨0, -1, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, h⟩ := ih
    refine ⟨a * A.trace - b, a * A.det, ?_⟩
    rw [pow_succ, h, sub_mul, smul_mul_assoc, ← sq, sq_eq_trace_smul_sub_det_smul_one_fin_two,
      smul_mul_assoc, one_mul]
    module

/-- The discriminant of the `2 × 2` matrix `a • A - b • 1` is `a ^ 2` times that of `A`. -/
theorem discr_smul_sub_smul_one_fin_two (A : Matrix (Fin 2) (Fin 2) R) (a b : R) :
    (a • A - b • 1).discr = a ^ 2 * A.discr := by
  simp only [discr_fin_two, TauCeti.Matrix.det_smul_sub_smul_one_fin_two, trace_sub, trace_smul,
    trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

/-- Multiplying a parabolic matrix by a unit scalar gives a parabolic matrix. -/
theorem isParabolic_smul_of_isUnit {r : R} (hr : IsUnit r)
    {m : Matrix (Fin 2) (Fin 2) R}
    (h : m.IsParabolic) : (r • m).IsParabolic := by
  obtain ⟨u, rfl⟩ := hr
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩
    refine h.1 ⟨↑u⁻¹ * s, ?_⟩
    have hm : m = (↑u⁻¹ : R) • ((u : R) • m) := by rw [smul_smul, Units.inv_mul, one_smul]
    rw [hm, ← hs]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  · simpa [h.2] using discr_smul_sub_smul_one_fin_two m u 0

/-- The discriminant of a power of a `2 × 2` matrix `A` is a square multiple of the discriminant
of `A`. In particular a power of an elliptic matrix is not hyperbolic, and a power of a hyperbolic
matrix is not elliptic. -/
theorem exists_discr_pow_eq_sq_mul_fin_two (A : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    ∃ a : R, (A ^ n).discr = a ^ 2 * A.discr := by
  obtain ⟨a, b, h⟩ := exists_pow_eq_smul_sub_smul_one_fin_two A n
  exact ⟨a, by rw [h, discr_smul_sub_smul_one_fin_two]⟩

/-- For a `2 × 2` matrix `A` of determinant one, `det (1 - A) = 2 - trace A`. -/
theorem det_one_sub_eq_two_sub_trace_of_det_eq_one {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) : (1 - A).det = 2 - A.trace := by
  rw [det_one_sub_fin_two, hdet]
  ring

/-- For a `2 × 2` matrix `A` of determinant one, `det (1 + A) = 2 + trace A`. -/
theorem det_one_add_eq_two_add_trace_of_det_eq_one {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) : (1 + A).det = 2 + A.trace := by
  rw [det_one_add_fin_two, hdet]
  ring

/-- For a `2 × 2` matrix `A` of determinant one with eigenvalue `1`, that is `det (1 - A) = 0`,
`trace A = 2` and so `det (1 + A) = 4`. -/
theorem det_one_add_eq_four_of_det_one_sub_eq_zero {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) (h : (1 - A).det = 0) : (1 + A).det = 4 := by
  rw [det_one_sub_eq_two_sub_trace_of_det_eq_one hdet] at h
  rw [det_one_add_eq_two_add_trace_of_det_eq_one hdet]
  linear_combination -h

/-- A nondegenerate determinant-one return matrix has a degenerate double cover exactly
when its trace is `-2`. This includes nontrivial Jordan blocks at `-1`. -/
theorem det_one_sub_sq_eq_zero_iff_trace_eq_neg_two [NoZeroDivisors R]
    {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1) (h : (1 - A).det ≠ 0) :
    (1 - A ^ 2).det = 0 ↔ A.trace = -2 := by
  have hfac := (Commute.one_left A).sq_sub_sq
  rw [one_pow] at hfac
  rw [hfac, det_mul, mul_eq_zero, or_iff_left h,
    det_one_add_eq_two_add_trace_of_det_eq_one hdet, add_comm, eq_neg_iff_add_eq_zero]

/-- For a determinant-one return matrix of trace `-2`, every even cover is degenerate
and `det (1 - A ^ n) = 4` for odd `n`, without assuming diagonalizability. -/
theorem det_one_sub_pow_of_trace_eq_neg_two {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) (htr : A.trace = -2) (n : ℕ) :
    (1 - A ^ n).det = if Even n then 0 else 4 := by
  have ht := trace_pow_eq_two_of_trace_eq_two (A := -A) (by simp [det_neg, hdet])
    (by simp [htr]) n
  rw [det_one_sub_eq_two_sub_trace_of_det_eq_one (by simp [det_pow, hdet])]
  split_ifs with hn
  · rw [hn.neg_pow] at ht
    exact sub_eq_zero.mpr ht.symm
  · rw [(Nat.not_even_iff_odd.mp hn).neg_pow, trace_neg] at ht
    linear_combination ht

/-- For a `2 × 2` matrix `A` of determinant one, `det (1 + A ^ 2) = (trace A) ^ 2`. -/
theorem det_one_add_sq_eq_trace_sq_of_det_eq_one {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) : (1 + A ^ 2).det = A.trace ^ 2 := by
  rw [det_one_add_eq_two_add_trace_of_det_eq_one (by rw [det_pow, hdet, one_pow]),
    sq_eq_trace_smul_sub_det_smul_one_fin_two A, hdet]
  simp only [one_smul, trace_sub, trace_smul, smul_eq_mul, trace_one, Fintype.card_fin,
    Nat.cast_ofNat]
  ring

/-- For a `2 × 2` matrix `A` and a scalar `s`,
`det (A ^ 2 - s • 1) = (det A + s) ^ 2 - s * (trace A) ^ 2`. -/
theorem det_sq_sub_smul_one_fin_two (A : Matrix (Fin 2) (Fin 2) R) (s : R) :
    (A ^ 2 - s • 1).det = (A.det + s) ^ 2 - s * A.trace ^ 2 := by
  rw [sq_eq_trace_smul_sub_det_smul_one_fin_two, sub_sub, ← add_smul,
    TauCeti.Matrix.det_smul_sub_smul_one_fin_two]
  ring

/-- For a `2 × 2` matrix `A` with eigenvalue `-1`, that is with `det (1 + A) = 0`,
`det (1 + A ^ 2) = 2 + 2 (det A) ^ 2`: the trace of `A` is `-1 - det A`. -/
theorem det_one_add_sq_of_det_one_add_eq_zero {A : Matrix (Fin 2) (Fin 2) R}
    (h : (1 + A).det = 0) : (1 + A ^ 2).det = 2 + 2 * A.det ^ 2 := by
  have e := det_sq_sub_smul_one_fin_two A (-1)
  rw [neg_smul, one_smul, sub_neg_eq_add, add_comm] at e
  rw [det_one_add_fin_two] at h
  rw [e, show A.trace = -1 - A.det by linear_combination h]
  ring

/-- For a `2 × 2` matrix `A` of determinant `q s`,
`det (A ^ 2 - s • 1) = s ((q + 1) ^ 2 s - (trace A) ^ 2)`. -/
theorem det_sq_sub_smul_one_fin_two_of_det_eq (A : Matrix (Fin 2) (Fin 2) R) {q s : R}
    (h : A.det = q * s) : (A ^ 2 - s • 1).det = s * ((q + 1) ^ 2 * s - A.trace ^ 2) := by
  rw [det_sq_sub_smul_one_fin_two, h]
  ring

/-- The off-diagonal entries of a `2 × 2` matrix of trace zero and determinant zero satisfy
`Y₀₁ Y₁₀ = -Y₀₀²`. -/
theorem mul_eq_neg_sq_of_trace_eq_zero_of_det_eq_zero_fin_two {Y : Matrix (Fin 2) (Fin 2) R}
    (htr : Y.trace = 0) (hdet : Y.det = 0) : Y 0 1 * Y 1 0 = -Y 0 0 ^ 2 := by
  rw [trace_fin_two] at htr
  rw [det_fin_two] at hdet
  linear_combination Y 0 0 * htr - hdet

/-- A diagonal `2 × 2` matrix of trace zero and determinant zero is zero. -/
theorem eq_zero_of_isDiag_of_trace_eq_zero_of_det_eq_zero_fin_two [NoZeroDivisors R]
    {Y : Matrix (Fin 2) (Fin 2) R} (hdiag : Y.IsDiag) (htr : Y.trace = 0) (hdet : Y.det = 0) :
    Y = 0 := by
  have h01 : Y 0 1 = 0 := hdiag (by decide)
  have h10 : Y 1 0 = 0 := hdiag (by decide)
  have h00 : Y 0 0 = 0 := by
    have h := mul_eq_neg_sq_of_trace_eq_zero_of_det_eq_zero_fin_two htr hdet
    rw [h01, zero_mul, eq_comm, neg_eq_zero] at h
    exact pow_eq_zero_iff two_ne_zero |>.mp h
  have h11 : Y 1 1 = 0 := by
    rw [trace_fin_two] at htr
    linear_combination htr - h00
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

open scoped MatrixGroups in
/-- An element of `SL(2, R)` of trace `0` squares to `-1`. -/
theorem SpecialLinearGroup.sq_eq_neg_one_of_trace_eq_zero {A : SL(2, R)}
    (h : (A : Matrix (Fin 2) (Fin 2) R).trace = 0) : A ^ 2 = -1 := by
  refine Subtype.ext ?_
  rw [SpecialLinearGroup.coe_pow, sq_eq_trace_smul_sub_det_smul_one_fin_two, h, A.det_coe,
    SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one]
  simp

open scoped MatrixGroups in
/-- An element of `SL(2, R)` of trace `1` has cube `-1`. -/
theorem SpecialLinearGroup.pow_three_eq_neg_one_of_trace_eq_one {A : SL(2, R)}
    (h : (A : Matrix (Fin 2) (Fin 2) R).trace = 1) : A ^ 3 = -1 := by
  refine Subtype.ext ?_
  have hsq := sq_eq_trace_smul_sub_det_smul_one_fin_two (A : Matrix (Fin 2) (Fin 2) R)
  rw [h, A.det_coe, one_smul, one_smul] at hsq
  rw [SpecialLinearGroup.coe_pow, pow_succ, hsq]
  simp [sub_mul, ← sq, hsq]

end CommRing

section Field

open Polynomial

variable {K : Type*} [Field K]

/-- A `2 × 2` matrix with nonzero trace whose square is scalar is itself scalar: if
`A ^ 2 = c • 1`, Cayley–Hamilton gives `trace A • A = (c + det A) • 1`. -/
theorem mem_range_scalar_of_sq_mem_range_scalar_of_trace_ne_zero_fin_two
    {A : Matrix (Fin 2) (Fin 2) K} (htr : A.trace ≠ 0)
    (hA : A ^ 2 ∈ Set.range (scalar (Fin 2))) : A ∈ Set.range (scalar (Fin 2)) := by
  obtain ⟨c, hc⟩ := hA
  have hc' : A ^ 2 = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [← hc, scalar_apply, smul_one_eq_diagonal]
  have hA' : A.trace • A = (c + A.det) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [add_smul, ← hc', sq_eq_trace_smul_sub_det_smul_one_fin_two, sub_add_cancel]
  refine ⟨A.trace⁻¹ * (c + A.det), ?_⟩
  rw [scalar_apply, ← smul_one_eq_diagonal, mul_smul, ← hA', smul_smul, inv_mul_cancel₀ htr,
    one_smul]

/-- **Eigenvalues of ratio `q` through `A ^ 2 - s`.** A `2 × 2` matrix `A` over a field with
`det A = q s`, where `q ≠ 0` and `s ≠ 0`, has characteristic polynomial `(X - a) (X - q a)` for
some `a` exactly when `A ^ 2 - s • 1` is singular and `s` is a square. Over an algebraically closed
field the square condition always holds, and it follows from the first one unless `q = -1`. -/
theorem exists_charpoly_eq_X_sub_C_mul_X_sub_C_mul_iff_det_sq_sub_smul_one_eq_zero_fin_two
    (A : Matrix (Fin 2) (Fin 2) K) {q s : K} (hq : q ≠ 0) (hs : s ≠ 0) (hA : A.det = q * s) :
    (∃ a, A.charpoly = (X - C a) * (X - C (q * a))) ↔
      (A ^ 2 - s • 1).det = 0 ∧ IsSquare s := by
  rw [exists_charpoly_eq_X_sub_C_mul_X_sub_C_mul_iff_fin_two A hq hA,
    det_sq_sub_smul_one_fin_two_of_det_eq A hA, mul_eq_zero, or_iff_right hs, sub_eq_zero, eq_comm]

variable [CharP K 2]

/-- In characteristic two, a `2 × 2` matrix with nonzero trace whose `2 ^ n`-th power is scalar
is itself scalar. -/
theorem mem_range_scalar_of_pow_two_pow_mem_range_scalar_fin_two
    {A : Matrix (Fin 2) (Fin 2) K} (htr : A.trace ≠ 0) {n : ℕ}
    (hA : A ^ 2 ^ n ∈ Set.range (scalar (Fin 2))) : A ∈ Set.range (scalar (Fin 2)) := by
  induction n generalizing A with
  | zero => simpa using hA
  | succ n ih =>
    -- `A ^ 2` has trace `trace A ^ 2 - 2 det A = trace A ^ 2 ≠ 0`, and a scalar `2 ^ n`-th power.
    have htr2 : (A ^ 2).trace ≠ 0 := by
      rw [sq_eq_trace_smul_sub_det_smul_one_fin_two, trace_sub, trace_smul, trace_smul, trace_one,
        Fintype.card_fin]
      simpa [CharTwo.two_eq_zero] using htr
    exact mem_range_scalar_of_sq_mem_range_scalar_of_trace_ne_zero_fin_two htr
      (ih htr2 (by rwa [← pow_mul, ← pow_succ']))

end Field

section Ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A `2 × 2` matrix `A` of determinant one is not both traceless and symmetric:
`trace A ≠ 0` or `A₁₀ - A₀₁ ≠ 0`. Otherwise its determinant would be `-A₀₀² - A₀₁² ≤ 0`. -/
theorem trace_ne_zero_or_sub_ne_zero_of_det_eq_one_fin_two {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) : A.trace ≠ 0 ∨ A 1 0 - A 0 1 ≠ 0 := by
  by_contra! h
  rw [trace_fin_two] at h
  rw [det_fin_two] at hdet
  rw [show A 1 1 = -A 0 0 by linarith [h.1], show A 1 0 = A 0 1 by linarith [h.2]] at hdet
  nlinarith [sq_nonneg (A 0 0), sq_nonneg (A 0 1)]

/-- Over a linearly ordered commutative ring, the punctured nilpotent cone of `2 × 2` matrices is
the union of the half with `Y₀₁ ≥ 0 ≥ Y₁₀` and the half with `Y₀₁ ≤ 0 ≤ Y₁₀`. -/
theorem setOf_trace_eq_zero_det_eq_zero_ne_zero_eq_union :
    {Y : Matrix (Fin 2) (Fin 2) R | Y.trace = 0 ∧ Y.det = 0 ∧ Y ≠ 0} =
      {Y | Y.trace = 0 ∧ Y.det = 0 ∧ Y ≠ 0 ∧ 0 ≤ Y 0 1 ∧ Y 1 0 ≤ 0} ∪
        {Y | Y.trace = 0 ∧ Y.det = 0 ∧ Y ≠ 0 ∧ Y 0 1 ≤ 0 ∧ 0 ≤ Y 1 0} := by
  ext Y
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨htr, hdet, hne⟩
    -- The off-diagonal entries have product `-Y₀₀² ≤ 0`, so they have opposite signs.
    have hle : Y 0 1 * Y 1 0 ≤ 0 := by
      rw [mul_eq_neg_sq_of_trace_eq_zero_of_det_eq_zero_fin_two htr hdet]
      exact neg_nonpos.mpr (sq_nonneg _)
    rcases mul_nonpos_iff.mp hle with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact .inl ⟨htr, hdet, hne, h, h'⟩
    · exact .inr ⟨htr, hdet, hne, h, h'⟩
  · rintro (⟨htr, hdet, hne, -⟩ | ⟨htr, hdet, hne, -⟩) <;> exact ⟨htr, hdet, hne⟩

/-- Over a linearly ordered commutative ring, the half of the punctured nilpotent cone of `2 × 2`
matrices with `Y₀₁ ≥ 0 ≥ Y₁₀` and the half with `Y₀₁ ≤ 0 ≤ Y₁₀` are disjoint. -/
theorem disjoint_setOf_trace_eq_zero_det_eq_zero_ne_zero :
    Disjoint
      {Y : Matrix (Fin 2) (Fin 2) R | Y.trace = 0 ∧ Y.det = 0 ∧ Y ≠ 0 ∧ 0 ≤ Y 0 1 ∧ Y 1 0 ≤ 0}
      {Y | Y.trace = 0 ∧ Y.det = 0 ∧ Y ≠ 0 ∧ Y 0 1 ≤ 0 ∧ 0 ≤ Y 1 0} := by
  rw [Set.disjoint_left]
  rintro Y ⟨htr, hdet, hne, hy, hz⟩ ⟨-, -, -, hy', hz'⟩
  have hdiag : Y.IsDiag := by
    simp [IsDiag, Pairwise, Fin.forall_fin_two, le_antisymm hy' hy, le_antisymm hz hz']
  exact hne (eq_zero_of_isDiag_of_trace_eq_zero_of_det_eq_zero_fin_two hdiag htr hdet)

end Ordered

section WeakOrder

variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]

/-- If a `2 × 2` matrix of determinant one has trace greater than `2`, then so does every nonzero
power of it: the traces of the powers increase strictly. -/
theorem two_lt_trace_pow {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1) (htr : 2 < A.trace)
    {n : ℕ} (hn : n ≠ 0) : 2 < (A ^ n).trace := by
  have key (m : ℕ) : 2 ≤ (A ^ m).trace ∧ (A ^ m).trace < (A ^ (m + 1)).trace := by
    induction m with
    | zero => simpa using htr
    | succ m ih =>
      refine ⟨ih.1.trans ih.2.le, ?_⟩
      rw [trace_pow_add_two_fin_two, hdet, one_mul]
      apply lt_sub_iff_add_lt.mpr
      have h := ih.1.trans ih.2.le
      refine (add_lt_add_right ih.2 _).trans_le ?_
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right htr.le (le_trans zero_le_two h)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact (key m).1.trans_lt (key m).2

end WeakOrder

section Ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- If a `2 × 2` matrix of determinant one has trace of absolute value greater than `2`, then so
does every nonzero power of it. In particular no nonzero power of it is `1` or `-1`. -/
theorem two_lt_abs_trace_pow {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1)
    (htr : 2 < |A.trace|) {n : ℕ} (hn : n ≠ 0) : 2 < |(A ^ n).trace| := by
  rcases lt_abs.mp htr with h | h
  · exact (two_lt_trace_pow hdet h hn).trans_le (le_abs_self _)
  · -- Apply the positive case to `-A`, whose powers are `± A ^ n`.
    have h' := two_lt_trace_pow (A := -A) (by simp [det_neg, hdet]) (by simpa using h) hn
    rcases n.even_or_odd with hn' | hn'
    · rw [hn'.neg_pow] at h'
      exact h'.trans_le (le_abs_self _)
    · rw [hn'.neg_pow, trace_neg] at h'
      exact h'.trans_le (neg_le_abs _)

/-- A `2 × 2` matrix of determinant one is hyperbolic, in the sense of `Matrix.IsHyperbolic`,
exactly when its trace has absolute value greater than `2`: its discriminant is
`trace A ^ 2 - 4`. -/
theorem isHyperbolic_iff_two_lt_abs_trace {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1) :
    A.IsHyperbolic ↔ 2 < |A.trace| := by
  rw [IsHyperbolic, discr_fin_two, hdet, mul_one, sub_pos, show (4 : R) = 2 ^ 2 by norm_num,
    sq_lt_sq, abs_two]

/-- A `2 × 2` matrix of determinant one is elliptic, in the sense of `Matrix.IsElliptic`, exactly
when its trace has absolute value less than `2`: its discriminant is `trace A ^ 2 - 4`. -/
theorem isElliptic_iff_abs_trace_lt_two {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1) :
    A.IsElliptic ↔ |A.trace| < 2 := by
  rw [IsElliptic, discr_fin_two, hdet, mul_one, sub_neg, show (4 : R) = 2 ^ 2 by norm_num,
    sq_lt_sq, abs_two]

/-- An elliptic `2 × 2` integer matrix stays elliptic in every linearly ordered commutative ring:
its discriminant is cast from `ℤ`, and the cast preserves negativity. -/
theorem IsElliptic.map_intCast {A : Matrix (Fin 2) (Fin 2) ℤ} (h : A.IsElliptic) :
    (A.map ((↑) : ℤ → R)).IsElliptic := by
  rw [IsElliptic, discr_fin_two, ← Int.cast_lt_zero (R := R)] at h
  simpa [IsElliptic, discr_fin_two, trace_fin_two, det_fin_two] using h

end Ordered

section WeakOrder

variable {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]

/-- If a `2 × 2` matrix of determinant one has trace of absolute value at most `2`, then so does
every power of it. -/
theorem abs_trace_pow_le_two {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1)
    (htr : |A.trace| ≤ 2) (n : ℕ) : |(A ^ n).trace| ≤ 2 := by
  obtain ⟨a, ha⟩ := exists_discr_pow_eq_sq_mul_fin_two A n
  rw [discr_fin_two, discr_fin_two, det_pow, hdet, one_pow, mul_one] at ha
  have hA := mul_self_le_mul_self (abs_nonneg _) htr
  rw [← sq, sq_abs, ← sq] at hA
  have hle : (A ^ n).trace ^ 2 ≤ 2 ^ 2 := by
    rw [show (2 : R) ^ 2 = 4 by ring] at hA ⊢
    exact sub_nonpos.mp (ha.le.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a)
      (sub_nonpos.mpr hA)))
  by_contra! h
  apply hle.not_gt
  rw [← sq_abs (A ^ n).trace, sq, sq]
  exact (show (2 : R) * 2 < 2 * |(A ^ n).trace| by
    rw [two_mul, two_mul]; exact add_lt_add h h).trans_le
      (mul_le_mul_of_nonneg_right h.le (abs_nonneg _))

/-- A power has negative hyperbolic trace exactly when the original matrix has negative
hyperbolic trace and the exponent is odd. -/
theorem trace_pow_lt_neg_two_iff {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1) (n : ℕ) :
    (A ^ n).trace < -2 ↔ A.trace < -2 ∧ Odd n := by
  constructor
  · intro h
    have hn : n ≠ 0 := by
      rintro rfl
      exact (zero_le_two : (0 : R) ≤ 2).not_gt (by simpa using h)
    have htr : A.trace < -2 := by
      by_contra! hle
      rcases lt_or_ge 2 A.trace with ht | ht
      · exact (two_lt_trace_pow hdet ht hn).not_ge (h.le.trans (neg_le_self zero_le_two))
      · exact (not_lt_of_ge (abs_le.mp (abs_trace_pow_le_two hdet (abs_le.mpr ⟨hle, ht⟩) n)).1) h
    refine ⟨htr, ?_⟩
    rcases n.even_or_odd with he | ho
    · have ht := two_lt_trace_pow (A := -A) (by simp [det_neg, hdet])
        (by simpa using neg_lt_neg htr) hn
      rw [he.neg_pow] at ht
      exact (ht.not_ge (h.le.trans (neg_le_self zero_le_two))).elim
    · exact ho
  · rintro ⟨htr, ho⟩
    have ht := two_lt_trace_pow (A := -A) (by simp [det_neg, hdet])
      (by simpa using neg_lt_neg htr) (n := n) (by rintro rfl; simp at ho)
    rw [ho.neg_pow, trace_neg] at ht
    simpa using neg_lt_neg ht

/-- A positive iterate is positive hyperbolic precisely for a positive hyperbolic return
matrix or an even iterate of a negative hyperbolic one. -/
theorem two_lt_trace_pow_iff {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1) {n : ℕ}
    (hn : n ≠ 0) :
    2 < (A ^ n).trace ↔ 2 < A.trace ∨ A.trace < -2 ∧ Even n := by
  constructor
  · intro h
    have ht : 2 < |A.trace| := by
      by_contra! hle
      exact (not_lt_of_ge (abs_le.mp (abs_trace_pow_le_two hdet hle n)).2) h
    rcases lt_abs.mp ht with hp | hm
    · exact Or.inl hp
    · have hm : A.trace < -2 := by simpa using neg_lt_neg hm
      refine Or.inr ⟨hm, ?_⟩
      rcases n.even_or_odd with he | ho
      · exact he
      · exact False.elim <| h.not_ge (((trace_pow_lt_neg_two_iff hdet n).2 ⟨hm, ho⟩).le.trans
          (neg_le_self zero_le_two))
  · rintro (hp | ⟨hm, he⟩)
    · exact two_lt_trace_pow hdet hp hn
    · rw [← he.neg_pow]
      exact two_lt_trace_pow (by simp [det_neg, hdet]) (by simpa using neg_lt_neg hm) hn

end WeakOrder

section Ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- If a `2 × 2` matrix `A` of determinant one has trace greater than `2`, then
`det (1 - A ^ n) < 0` for every `n ≠ 0`. -/
theorem det_one_sub_pow_neg_of_two_lt_trace {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1)
    (htr : 2 < A.trace) {n : ℕ} (hn : n ≠ 0) : (1 - A ^ n).det < 0 := by
  rw [det_one_sub_fin_two, det_pow, hdet, one_pow]
  linarith [two_lt_trace_pow hdet htr hn]

/-- If a `2 × 2` matrix `A` of determinant one has trace less than `-2`, then
`det (1 - A ^ n) < 0` for every even `n ≠ 0`. -/
theorem det_one_sub_pow_neg_of_trace_lt_neg_two {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) (htr : A.trace < -2) {n : ℕ} (hn : Even n) (hn₀ : n ≠ 0) :
    (1 - A ^ n).det < 0 := by
  rw [← hn.neg_pow]
  exact det_one_sub_pow_neg_of_two_lt_trace (by simp [det_neg, hdet])
    (by rw [trace_neg]; linarith) hn₀

/-- If a `2 × 2` matrix `A` of determinant one has trace less than `-2`, then
`0 < det (1 - A ^ n)` for every odd `n`. -/
theorem det_one_sub_pow_pos_of_trace_lt_neg_two {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) (htr : A.trace < -2) {n : ℕ} (hn : Odd n) : 0 < (1 - A ^ n).det := by
  -- `A ^ n = -(-A) ^ n`, and the trace of `(-A) ^ n` is greater than `2`.
  have h := two_lt_trace_pow (A := -A) (by simp [det_neg, hdet]) (by rw [trace_neg]; linarith)
    (n := n) (by rintro rfl; simp at hn)
  rw [hn.neg_pow, trace_neg] at h
  rw [det_one_sub_fin_two, det_pow, hdet, one_pow]
  linarith

/-- If a `2 × 2` matrix `A` of determinant one has trace of absolute value at most `2`, then
`0 ≤ det (1 - A ^ n)` for every `n`. -/
theorem det_one_sub_pow_nonneg_of_abs_trace_le_two {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) (htr : |A.trace| ≤ 2) (n : ℕ) : 0 ≤ (1 - A ^ n).det := by
  rw [det_one_sub_fin_two, det_pow, hdet, one_pow]
  linarith [(abs_le.1 (abs_trace_pow_le_two hdet htr n)).2]

/-- If a `2 × 2` matrix `A` of determinant one has trace less than `-2`, then the sign of
`det (1 - A ^ n)` is `(-1) ^ (n + 1)` for every `n ≠ 0`. -/
theorem sign_det_one_sub_pow_of_trace_lt_neg_two {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) (htr : A.trace < -2) {n : ℕ} (hn : n ≠ 0) :
    (SignType.sign (1 - A ^ n).det : ℤ) = (-1) ^ (n + 1) := by
  rcases n.even_or_odd with he | ho
  · rw [sign_neg (det_one_sub_pow_neg_of_trace_lt_neg_two hdet htr he hn),
      he.add_one.neg_one_pow]
    simp
  · rw [sign_pos (det_one_sub_pow_pos_of_trace_lt_neg_two hdet htr ho),
      ho.add_one.neg_one_pow]
    simp

/-- If a `2 × 2` matrix `A` of determinant one has trace of absolute value greater than `2`, then
`det (1 - A ^ n) ≠ 0` for every `n ≠ 0`: no nonzero power of `A` has eigenvalue `1`. -/
theorem det_one_sub_pow_ne_zero_of_two_lt_abs_trace {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) (htr : 2 < |A.trace|) {n : ℕ} (hn : n ≠ 0) : (1 - A ^ n).det ≠ 0 := by
  rw [det_one_sub_fin_two, det_pow, hdet, one_pow]
  intro h
  have h₂ : (A ^ n).trace = 2 := by linear_combination -h
  simpa [h₂] using two_lt_abs_trace_pow hdet htr hn

/-- If a `2 × 2` matrix `A` of determinant one has a nonzero power with eigenvalue `1`, that is
`det (1 - A ^ n) = 0` for some `n ≠ 0`, then `|trace A| ≤ 2`. This is the contrapositive of
`Matrix.det_one_sub_pow_ne_zero_of_two_lt_abs_trace`. -/
theorem abs_trace_le_two_of_det_one_sub_pow_eq_zero {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) {n : ℕ} (hn : n ≠ 0) (h : (1 - A ^ n).det = 0) : |A.trace| ≤ 2 :=
  not_lt.1 fun htr ↦ det_one_sub_pow_ne_zero_of_two_lt_abs_trace hdet htr hn h

/-- If a `2 × 2` matrix `A` of determinant one has a nonzero power with eigenvalue `1`, that is
`det (1 - A ^ n) = 0` for some `n ≠ 0`, then `0 ≤ det (1 + A)`, since `det (1 + A) = 2 + trace A`
and `|trace A| ≤ 2`. So `det (1 + A) > 0` unless `-1` is an eigenvalue of `A`. -/
theorem det_one_add_nonneg_of_det_one_sub_pow_eq_zero {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) {n : ℕ} (hn : n ≠ 0) (h : (1 - A ^ n).det = 0) : 0 ≤ (1 + A).det := by
  rw [det_one_add_eq_two_add_trace_of_det_eq_one hdet]
  linarith [(abs_le.1 (abs_trace_le_two_of_det_one_sub_pow_eq_zero hdet hn h)).1]

/-- For a `2 × 2` matrix `A` of determinant one, the signs of `det (1 - A ^ n)` over the
nondegenerate powers follow a geometric sequence: if `det (1 - A ^ (k + 1)) ≠ 0`, then
`sgn det (1 - A ^ (k + 1)) = sgn det (1 - A) * σ ^ k`, where `σ = -1` if `det (1 + A) < 0` (that
is, if `trace A < -2`) and `σ = 1` otherwise. Only the power `A ^ (k + 1)` needs to be
nondegenerate; it forces `A` to be nondegenerate as well. -/
theorem sign_det_one_sub_pow_succ_of_det_eq_one {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : A.det = 1) {k : ℕ} (hk : (1 - A ^ (k + 1)).det ≠ 0) :
    (SignType.sign (1 - A ^ (k + 1)).det : ℤ) =
      SignType.sign (1 - A).det * (if (1 + A).det < 0 then -1 else 1) ^ k := by
  rw [det_one_add_eq_two_add_trace_of_det_eq_one hdet]
  rcases lt_or_ge 2 A.trace with htr | htr
  · rw [ite_eq_right (by linarith), one_pow, mul_one,
      sign_neg (det_one_sub_pow_neg_of_two_lt_trace hdet htr k.succ_ne_zero),
      sign_neg (a := (1 - A).det)
        (by simpa using det_one_sub_pow_neg_of_two_lt_trace hdet htr one_ne_zero)]
  rcases lt_or_ge A.trace (-2) with htr' | htr'
  · rw [ite_eq_left (by linarith), sign_pos (a := (1 - A).det)
      (by simpa using det_one_sub_pow_pos_of_trace_lt_neg_two hdet htr' odd_one)]
    rw [sign_det_one_sub_pow_of_trace_lt_neg_two hdet htr' k.succ_ne_zero]
    simp [pow_succ]
  have hpos (n : ℕ) (hn : (1 - A ^ n).det ≠ 0) : 0 < (1 - A ^ n).det :=
    (det_one_sub_pow_nonneg_of_abs_trace_le_two hdet (abs_le.2 ⟨htr', htr⟩) n).lt_of_ne' hn
  -- If `trace A = 2`, every power has trace `2`, so `A ^ (k + 1)` would be degenerate.
  have hA : (1 - A ^ 1).det ≠ 0 := by
    rw [pow_one, det_one_sub_eq_two_sub_trace_of_det_eq_one hdet, sub_ne_zero]
    intro h
    apply hk
    rw [det_one_sub_eq_two_sub_trace_of_det_eq_one (by rw [det_pow, hdet, one_pow]),
      trace_pow_eq_two_of_trace_eq_two hdet h.symm, sub_self]
  rw [ite_eq_right (by linarith), sign_pos (hpos _ hk),
    sign_pos (a := (1 - A).det) (by simpa using hpos 1 hA)]
  simp

/-- For a `2 × 2` matrix `A` of determinant one and an odd `n` with `A ^ n` nondegenerate, the
sign of `det (1 - A ^ n)` is that of `det (1 - A)`. -/
theorem sign_det_one_sub_pow_of_odd {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1) {n : ℕ}
    (hn : Odd n) (h : (1 - A ^ n).det ≠ 0) :
    SignType.sign (1 - A ^ n).det = SignType.sign (1 - A).det := by
  obtain ⟨k, rfl⟩ := hn
  have hk := sign_det_one_sub_pow_succ_of_det_eq_one hdet h
  have hpow : ((if (1 + A).det < 0 then -1 else 1 : ℤ)) ^ (2 * k) = 1 := by
    split_ifs <;> simp [pow_mul]
  rw [hpow, mul_one] at hk
  -- The cast `SignType → ℤ` is injective.
  exact (by decide : Function.Injective ((↑) : SignType → ℤ)) hk

/-- For a `2 × 2` matrix `A` of determinant one and an odd `n` with `det (1 + A ^ n) ≠ 0`, the
sign of `det (1 + A ^ n)` is that of `det (1 + A)`. -/
theorem sign_det_one_add_pow_of_odd {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1) {n : ℕ}
    (hn : Odd n) (h : (1 + A ^ n).det ≠ 0) :
    SignType.sign (1 + A ^ n).det = SignType.sign (1 + A).det := by
  -- Apply the statement for `1 - A ^ n` to `-A`, whose `n`-th power is `-A ^ n`.
  have hneg := sign_det_one_sub_pow_of_odd (A := -A) (by simp [det_neg, hdet]) hn
    (by rwa [hn.neg_pow, sub_neg_eq_add])
  rwa [hn.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at hneg

/-- For a `2 × 2` matrix `A` of determinant one and an even `n` with `det (1 + A ^ n) ≠ 0`,
`det (1 + A ^ n)` is positive: for `n = 2 m` it is `(trace (A ^ m)) ^ 2`. -/
theorem sign_det_one_add_pow_of_even {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1) {n : ℕ}
    (hn : Even n) (h : (1 + A ^ n).det ≠ 0) : SignType.sign (1 + A ^ n).det = 1 := by
  obtain ⟨m, rfl⟩ := hn
  have hsq : (1 + A ^ (m + m)).det = (A ^ m).trace ^ 2 := by
    rw [← two_mul, pow_mul', det_one_add_sq_eq_trace_sq_of_det_eq_one (by simp [det_pow, hdet])]
  rw [hsq] at h ⊢
  exact sign_pos ((sq_nonneg _).lt_of_ne' h)

/-- For a `2 × 2` matrix `A` of determinant one and an even `n` with `A ^ n` nondegenerate (so
`n ≠ 0`), the sign of `det (1 - A ^ n)` is the product of the signs of `det (1 - A)` and
`det (1 + A)`. -/
theorem sign_det_one_sub_pow_of_even {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1) {n : ℕ}
    (hn : Even n) (h : (1 - A ^ n).det ≠ 0) :
    SignType.sign (1 - A ^ n).det = SignType.sign (1 - A).det * SignType.sign (1 + A).det := by
  -- `n ≠ 0`, since `det (1 - A ^ 0) = det 0 = 0`.
  have hn₀ : n ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
  have hk := sign_det_one_sub_pow_succ_of_det_eq_one hdet h
  have hodd : Odd k := by simpa [Nat.even_add_one] using hn
  -- `det (1 + A) ≠ 0`: otherwise `trace (-A) = 2`, so `trace (A ^ n) = trace ((-A) ^ n) = 2`.
  have hplus : (1 + A).det ≠ 0 := by
    intro h₀
    rw [det_one_add_eq_two_add_trace_of_det_eq_one hdet, add_comm,
      ← eq_neg_iff_add_eq_zero] at h₀
    exact h ((det_one_sub_pow_of_trace_eq_neg_two hdet h₀ _).trans (ite_eq_left hn))
  -- The cast `SignType → ℤ` is injective.
  refine (by decide : Function.Injective ((↑) : SignType → ℤ)) ?_
  rcases hplus.lt_or_gt with hlt | hgt
  · simpa [hlt, hodd.neg_one_pow, sign_neg hlt] using hk
  · simpa [hgt.not_gt, sign_pos hgt] using hk

end Ordered

open scoped commutatorElement MatrixGroups in
/-- The **Fricke trace identity**: the trace of the commutator `A * B * A⁻¹ * B⁻¹` of two matrices
of `SL(2, R)` is `tr A ^ 2 + tr B ^ 2 + tr (A * B) ^ 2 - tr A * tr B * tr (A * B) - 2`. -/
theorem SpecialLinearGroup.trace_commutatorElement_fin_two {R : Type*} [CommRing R]
    (A B : SL(2, R)) :
    ((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      (A : Matrix (Fin 2) (Fin 2) R).trace ^ 2 + (B : Matrix (Fin 2) (Fin 2) R).trace ^ 2 +
        ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace ^ 2 -
        (A : Matrix (Fin 2) (Fin 2) R).trace * (B : Matrix (Fin 2) (Fin 2) R).trace *
          ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace - 2 := by
  have hA := A.det_coe
  have hB := B.det_coe
  rw [det_fin_two] at hA hB
  simp only [commutatorElement_def, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    adjugate_fin_two, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  linear_combination ((B 0 0 + B 1 1) ^ 2 - 2) * hA +
    (A 0 0 ^ 2 + 2 * A 0 1 * A 1 0 + A 1 1 ^ 2) * hB

open scoped commutatorElement MatrixGroups in
/-- The trace of the commutator `A * B * A⁻¹ * B⁻¹` of two matrices of `SL(2, R)` differs from `2`
by minus the determinant of their additive commutator: `tr ⁅A, B⁆ - 2 = -det (A B - B A)`. -/
theorem SpecialLinearGroup.trace_commutatorElement_sub_two_fin_two {R : Type*} [CommRing R]
    (A B : SL(2, R)) :
    ((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace - 2 =
      -((A : Matrix (Fin 2) (Fin 2) R) * B - B * A).det := by
  have hA := A.det_coe
  have hB := B.det_coe
  rw [det_fin_two] at hA hB
  simp only [commutatorElement_def, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    adjugate_fin_two, trace_fin_two, det_fin_two, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, of_apply,
    cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  linear_combination 2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) * hB + 2 * hA

/-- **The rank-two trace identity.** For `g h ∈ GL₂(A)`,
`det g * tr (g⁻¹ h) - tr g * tr h + tr (g h) = 0`. -/
theorem GeneralLinearGroup.det_mul_trace_inv_mul_sub_trace_mul_trace_add_trace_mul_fin_two
    {A : Type*} [CommRing A] (g h : GL (Fin 2) A) :
    (g : Matrix (Fin 2) (Fin 2) A).det * ((g⁻¹ : GL (Fin 2) A) * h : Matrix (Fin 2) (Fin 2) A).trace
      - (g : Matrix (Fin 2) (Fin 2) A).trace * (h : Matrix (Fin 2) (Fin 2) A).trace
      + ((g : Matrix (Fin 2) (Fin 2) A) * h).trace = 0 := by
  have key := trace_adjugate_mul_fin_two (g : Matrix (Fin 2) (Fin 2) A) h
  -- `adj g = det g • g⁻¹`.
  rw [adjugate_eq_det_smul_of_mul_eq_one (Units.mul_inv g), smul_mul_assoc, trace_smul,
    smul_eq_mul] at key
  linear_combination key

/-- For `A ∈ GL₂(R)`, `A + det A • A⁻¹ = tr A • 1`: the adjugate of `A` is both `det A • A⁻¹` and
`tr A • 1 - A`. -/
theorem GeneralLinearGroup.coe_add_det_smul_coe_inv_fin_two {R : Type*} [CommRing R]
    (A : GL (Fin 2) R) :
    (A : Matrix (Fin 2) (Fin 2) R) +
        (A : Matrix (Fin 2) (Fin 2) R).det • ((A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      (A : Matrix (Fin 2) (Fin 2) R).trace • 1 := by
  rw [← adjugate_eq_det_smul_of_mul_eq_one (Units.mul_inv A),
    adjugate_fin_two_eq_trace_smul_one_sub, add_sub_cancel]

/-- For `A ∈ GL₂(R)`, `tr A⁻¹ = (det A)⁻¹ tr A`. -/
theorem GeneralLinearGroup.trace_inv_fin_two {R : Type*} [CommRing R] (A : GL (Fin 2) R) :
    ((A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace =
      ((GeneralLinearGroup.det A)⁻¹ : Rˣ) * (A : Matrix (Fin 2) (Fin 2) R).trace := by
  -- The rank-two trace identity at `h = 1` reads `det A * tr A⁻¹ = tr A`.
  have h := det_mul_trace_inv_mul_sub_trace_mul_trace_add_trace_mul_fin_two A 1
  simp only [Units.val_one, mul_one, trace_one, Fintype.card_fin, Nat.cast_ofNat] at h
  have hd : (((GeneralLinearGroup.det A)⁻¹ : Rˣ) : R) * (A : Matrix (Fin 2) (Fin 2) R).det = 1 := by
    rw [← GeneralLinearGroup.val_det_apply, Units.inv_mul]
  linear_combination (((GeneralLinearGroup.det A)⁻¹ : Rˣ) : R) * h -
    ((A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace * hd

/-! ### Traces of words in `SL(2, R)` -/

namespace SpecialLinearGroup

open scoped commutatorElement MatrixGroups

variable {R : Type*} [CommRing R]

/-- **Cayley–Hamilton for `SL(2, R)`**: `A + A⁻¹ = tr A • 1`, since `A⁻¹` is the adjugate
`tr A • 1 - A`. -/
theorem coe_add_coe_inv_fin_two (A : SL(2, R)) :
    (A : Matrix (Fin 2) (Fin 2) R) + ((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      (A : Matrix (Fin 2) (Fin 2) R).trace • 1 := by
  rw [coe_inv, adjugate_fin_two_eq_trace_smul_one_sub, add_sub_cancel]

/-- An element of `SL(2, R)` and its inverse have the same trace. -/
theorem trace_inv_fin_two (A : SL(2, R)) :
    ((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      (A : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [coe_inv, adjugate_fin_two_eq_trace_smul_one_sub, trace_sub, trace_smul, trace_one]
  simp only [Fintype.card_fin, smul_eq_mul]
  ring

/-- The basic trace identity of `SL(2, R)`: `tr (A⁻¹ B) = tr A tr B - tr (A B)`. -/
theorem trace_inv_mul_fin_two (A B : SL(2, R)) :
    ((A⁻¹ * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      (A : Matrix (Fin 2) (Fin 2) R).trace * (B : Matrix (Fin 2) (Fin 2) R).trace -
        ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [coe_mul, coe_mul, coe_inv, trace_adjugate_mul_fin_two]

/-- The basic trace identity of `SL(2, R)`, inverting the right factor:
`tr (A B⁻¹) = tr A tr B - tr (A B)`. -/
theorem trace_mul_inv_fin_two (A B : SL(2, R)) :
    ((A * B⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      (A : Matrix (Fin 2) (Fin 2) R).trace * (B : Matrix (Fin 2) (Fin 2) R).trace -
        ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace := by
  -- By cyclicity of the trace, this is `trace_inv_mul_fin_two B A`.
  have h := trace_inv_mul_fin_two B A
  simp only [coe_mul] at h ⊢
  rw [trace_mul_comm (B : Matrix (Fin 2) (Fin 2) R) (A : Matrix (Fin 2) (Fin 2) R)] at h
  rw [trace_mul_comm (A : Matrix (Fin 2) (Fin 2) R) ((B⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)]
  linear_combination h

/-- In `SL(2, R)`, `tr (A⁻¹ B⁻¹) = tr (A B)`. -/
theorem trace_inv_mul_inv_fin_two (A B : SL(2, R)) :
    ((A⁻¹ * B⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [trace_inv_mul_fin_two, trace_inv_fin_two, trace_mul_inv_fin_two]
  ring

/-- In `SL(2, R)`, `tr (A ^ 2 B) = tr A tr (A B) - tr B`. -/
theorem trace_sq_mul_fin_two (A B : SL(2, R)) :
    ((A ^ 2 * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      (A : Matrix (Fin 2) (Fin 2) R).trace *
          ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace -
        (B : Matrix (Fin 2) (Fin 2) R).trace := by
  have h := trace_inv_mul_fin_two A (A * B)
  rw [inv_mul_cancel_left, ← mul_assoc, ← sq] at h
  rw [h]
  ring

/-- The **Fricke trace identity** for the commutator `A⁻¹ B⁻¹ A B` of the relator of a surface
group: its trace is `tr A ^ 2 + tr B ^ 2 + tr (A B) ^ 2 - tr A tr B tr (A B) - 2`, as for the
commutator `A B A⁻¹ B⁻¹` in `Matrix.SpecialLinearGroup.trace_commutatorElement_fin_two`. -/
theorem trace_inv_mul_inv_mul_mul_fin_two (A B : SL(2, R)) :
    ((A⁻¹ * B⁻¹ * A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      (A : Matrix (Fin 2) (Fin 2) R).trace ^ 2 + (B : Matrix (Fin 2) (Fin 2) R).trace ^ 2 +
        ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace ^ 2 -
        (A : Matrix (Fin 2) (Fin 2) R).trace * (B : Matrix (Fin 2) (Fin 2) R).trace *
          ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace - 2 := by
  -- `A⁻¹ B⁻¹ A B = ⁅A⁻¹, B⁻¹⁆`, whose three traces are those of `A`, `B` and `A B`.
  have h := trace_commutatorElement_fin_two A⁻¹ B⁻¹
  rwa [commutatorElement_def, inv_inv, inv_inv, trace_inv_fin_two, trace_inv_fin_two,
    trace_inv_mul_inv_fin_two] at h

/-- The commutator of `A, B ∈ SL(2, R)` has trace `2` exactly when the additive commutator
`A B - B A` has determinant zero. -/
theorem trace_commutatorElement_eq_two_iff_fin_two (A B : SL(2, R)) :
    ((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace = 2 ↔
      ((A : Matrix (Fin 2) (Fin 2) R) * B - B * A).det = 0 := by
  rw [← sub_eq_zero, trace_commutatorElement_sub_two_fin_two, neg_eq_zero]

/-- **The three-generator Fricke relation, sum**: for `A, B, C ∈ SL(2, R)`,
`tr (A B C) + tr (A C B) = tr A tr (B C) + tr B tr (A C) + tr C tr (A B) - tr A tr B tr C`. -/
theorem trace_mul_mul_add_trace_mul_mul_fin_two (A B C : SL(2, R)) :
    ((A * B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace +
        ((A * C * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      (A : Matrix (Fin 2) (Fin 2) R).trace *
          ((B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace +
        (B : Matrix (Fin 2) (Fin 2) R).trace *
          ((A * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace +
        (C : Matrix (Fin 2) (Fin 2) R).trace *
          ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace -
        (A : Matrix (Fin 2) (Fin 2) R).trace * (B : Matrix (Fin 2) (Fin 2) R).trace *
          (C : Matrix (Fin 2) (Fin 2) R).trace := by
  simp only [coe_mul]
  exact Matrix.trace_mul_mul_add_trace_mul_mul_fin_two _ _ _

/-- **The three-generator Fricke relation, product**: for `A, B, C ∈ SL(2, R)`, with `x, y, z` the
traces of `A, B, C` and `u, v, w` those of `A B, B C, A C`,
`tr (A B C) * tr (A C B) = x² + y² + z² + u² + v² + w² - x y u - y z v - x z w + u v w - 4`.
Together with `Matrix.SpecialLinearGroup.trace_mul_mul_add_trace_mul_mul_fin_two`, it says that
`tr (A B C)` and `tr (A C B)` are the two roots of a monic quadratic over the six traces. -/
theorem trace_mul_mul_mul_trace_mul_mul_fin_two (A B C : SL(2, R)) :
    ((A * B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace *
        ((A * C * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      (A : Matrix (Fin 2) (Fin 2) R).trace ^ 2 + (B : Matrix (Fin 2) (Fin 2) R).trace ^ 2 +
        (C : Matrix (Fin 2) (Fin 2) R).trace ^ 2 +
        ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace ^ 2 +
        ((B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace ^ 2 +
        ((A * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace ^ 2 -
        (A : Matrix (Fin 2) (Fin 2) R).trace * (B : Matrix (Fin 2) (Fin 2) R).trace *
          ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace -
        (B : Matrix (Fin 2) (Fin 2) R).trace * (C : Matrix (Fin 2) (Fin 2) R).trace *
          ((B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace -
        (A : Matrix (Fin 2) (Fin 2) R).trace * (C : Matrix (Fin 2) (Fin 2) R).trace *
          ((A * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace +
        ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace *
          ((B * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace *
          ((A * C : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace - 4 := by
  simp only [coe_mul]
  rw [Matrix.trace_mul_mul_mul_trace_mul_mul_fin_two, A.det_coe, B.det_coe, C.det_coe]
  ring

end SpecialLinearGroup

end Matrix

/-! ### Ring maps adapted to an idempotent -/

namespace Matrix

variable {A S F : Type*} [Ring A] [Ring S] [FunLike F S (Matrix (Fin 2) (Fin 2) A)]
  [RingHomClass F S (Matrix (Fin 2) (Fin 2) A)] {e : S} (ρ : F) (hρe : ρ e = !![1, 0; 0, 0])
include hρe

/-- If `ρ(e) = diag(1, 0)`, the trace coordinate `tr ρ(e u)` is the upper left entry of `ρ(u)`. -/
theorem trace_apply_mul_of_apply_eq (u : S) : (ρ (e * u)).trace = ρ u 0 0 := by
  rw [map_mul, hρe, eta_fin_two (ρ u)]
  simp [trace_fin_two]

/-- If `ρ(e) = diag(1, 0)`, the trace coordinate `tr ρ((1 - e) u)` is the lower right entry of
`ρ(u)`. -/
theorem trace_apply_one_sub_mul_of_apply_eq (u : S) : (ρ ((1 - e) * u)).trace = ρ u 1 1 := by
  rw [map_mul, map_sub, map_one, hρe, eta_fin_two (ρ u)]
  simp [trace_fin_two, one_fin_two]

/-- If `ρ(e) = diag(1, 0)`, the off-diagonal pairing `tr ρ(e y (1 - e) z)` is the product of the
upper right entry of `ρ(y)` and the lower left entry of `ρ(z)`. -/
theorem trace_apply_mul_mul_one_sub_mul_of_apply_eq (y z : S) :
    (ρ (e * y * (1 - e) * z)).trace = ρ y 0 1 * ρ z 1 0 := by
  rw [map_mul, map_mul, map_mul, map_sub, map_one, hρe, eta_fin_two (ρ y), eta_fin_two (ρ z)]
  simp [trace_fin_two, one_fin_two]

end Matrix
