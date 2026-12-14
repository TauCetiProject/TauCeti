/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.LinearAlgebra.Matrix.Hankel
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Algebra.Polynomial.DivX
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.RingTheory.AdjoinRoot.Trace

/-!
# Hermite's matrix and the Horner matrix

Let `f` be a polynomial of degree `n` over a field `K`. *Hermite's matrix* `Her(f, g)` of `f` and
a second polynomial `g` is the `n × n` matrix whose `(j, k)` entry is the trace over `K` of
multiplication by `g Xʲ⁺ᵏ` on `K[X]/(f)`. It is the Hankel matrix of the traces
`Tr(g Xᵐ)`, `m < 2n - 1`. In an algebraically closed extension `L` of `K`, or in any domain over
`K` in which `f` splits, its `(j, k)` entry is the power sum `∑ g(α) αʲ⁺ᵏ` over the roots `α` of
`f` in `L`, counted with multiplicity. Over a real closed field its rank and its indices of
inertia count roots of `f` (Hermite's theorem).

The *Horner matrix* of a polynomial `f = ∑ fᵢ Xⁱ` of degree `n` over a commutative ring is the
shifted Hankel matrix `(f_{i + a + 1})_{i, a < n}`. Its column `a` holds the coefficients of the
Horner polynomial `Hor_{n-1-a}(f) = divX^[a + 1] f`. It vanishes below its antidiagonal, which
carries the leading coefficient of `f`, so its determinant is `(-1)^(n(n-1)/2) lc(f)ⁿ`. It is the
change of basis by which Hermite's matrix is congruent to a Bézout matrix.

## Main definitions

* `Polynomial.hermiteMatrix f g`: Hermite's matrix `Her(f, g)`.
* `Polynomial.hornerMatrix f`: the Horner matrix `(f_{i + a + 1})_{i, a < deg f}`.

## Main results

* `Polynomial.algebraMap_hermiteMatrix_apply`: the entries of `Her(f, g)` are the power sums
  `∑ g(α) αʲ⁺ᵏ` over the roots of `f`, with multiplicity, in a domain in which `f` splits.
* `Polynomial.det_hornerMatrix`: the determinant of the Horner matrix is
  `(-1)^(n(n-1)/2) lc(f)ⁿ`.

## Implementation notes

The entry formula is read off the trace formula
`AdjoinRoot.algebraMap_trace_mk_eq_sum_aroots_of_splits`, the spectral mapping theorem for the
multiplication by the root of `f`. Basu–Pollack–Roy instead split `K[X]/(f)` by the Chinese
remainder theorem.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer
  (2006), §4.3.2, Propositions 4.53–4.55 (pp. 127–130), and §9.2.1 (p. 334).
-/

public section

open Polynomial

namespace Polynomial

variable {R : Type*}

section Semiring

variable [Semiring R]

/-- The *Horner matrix* of `f`, the Hankel matrix `(f_{i + a + 1})_{i, a < n}`, `n = natDegree f`,
whose column `a` holds the coefficients of the Horner polynomial `Hor_{n-1-a}(f)`
(Basu–Pollack–Roy, §9.2.1, p. 334); see `Polynomial.hornerMatrix_apply_eq_coeff_iterate_divX`.
The constant coefficient of `f` does not enter. -/
def hornerMatrix (f : R[X]) : Matrix (Fin f.natDegree) (Fin f.natDegree) R :=
  TauCeti.hankelMatrix (fun m ↦ f.coeff (m + 1)) f.natDegree

/-- The Horner matrix is the Hankel matrix of the coefficients of `f` shifted by one. -/
theorem hornerMatrix_eq_hankelMatrix (f : R[X]) :
    hornerMatrix f = TauCeti.hankelMatrix (fun m ↦ f.coeff (m + 1)) f.natDegree :=
  (rfl)

@[simp]
theorem hornerMatrix_apply (f : R[X]) (i a : Fin f.natDegree) :
    hornerMatrix f i a = f.coeff (i + a + 1) := by
  rw [hornerMatrix_eq_hankelMatrix, TauCeti.hankelMatrix_apply]

/-- Column `a` of the Horner matrix holds the coefficients of `divX^[a + 1] f`, the Horner
polynomial `Hor_{n-1-a}(f)`. -/
theorem hornerMatrix_apply_eq_coeff_iterate_divX (f : R[X]) (i a : Fin f.natDegree) :
    hornerMatrix f i a = (divX^[a + 1] f).coeff i := by
  rw [hornerMatrix_apply, coeff_iterate_divX, add_assoc]

theorem isSymm_hornerMatrix (f : R[X]) : (hornerMatrix f).IsSymm := by
  rw [hornerMatrix_eq_hankelMatrix]
  exact TauCeti.isSymm_hankelMatrix _ _

end Semiring

section CommRing

variable [CommRing R]

/-- The Horner matrix vanishes below its antidiagonal, which carries the leading coefficient, so
its determinant is `(-1)^(n(n-1)/2) lc(f)ⁿ`, `n = natDegree f`. -/
theorem det_hornerMatrix (f : R[X]) :
    (hornerMatrix f).det =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff ^ f.natDegree := by
  -- Reversing the order of the columns gives an upper triangular matrix with `lc(f)` on the
  -- diagonal, and the reversal has sign `(-1)^(n choose 2)`.
  have htri : ((hornerMatrix f).submatrix id Fin.revPerm).IsUpperTriangular := by
    intro i a hai
    simp only [Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, hornerMatrix_apply, Fin.val_rev]
    exact coeff_eq_zero_of_natDegree_lt (by simp at hai; omega)
  have hdiag (i : Fin f.natDegree) :
      (hornerMatrix f).submatrix id Fin.revPerm i i = f.leadingCoeff := by
    simp only [Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, hornerMatrix_apply, Fin.val_rev]
    rw [← coeff_natDegree]
    congr 1
    omega
  have h := Matrix.det_permute' Fin.revPerm (hornerMatrix f)
  rw [Matrix.det_of_isUpperTriangular htri, Finset.prod_congr rfl fun i _ ↦ hdiag i,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.sign_revPerm] at h
  push_cast at h
  rw [← Nat.choose_two_right, h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Over a domain the determinant `(-1)^(n(n-1)/2) lc(f)ⁿ` of the Horner matrix is nonzero
(so the matrix is invertible over the fraction field), including for `f = 0`, whose Horner matrix
is empty. -/
theorem det_hornerMatrix_ne_zero [IsDomain R] (f : R[X]) : (hornerMatrix f).det ≠ 0 := by
  rw [det_hornerMatrix]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact pow_ne_zero _ (leadingCoeff_ne_zero.2 hf)

end CommRing

section Field

variable {K : Type*} [Field K]

/-- *Hermite's matrix* `Her(f, g)`: the `n × n` matrix, `n = natDegree f`, whose `(j, k)` entry is
the trace over `K` of multiplication by `g Xʲ⁺ᵏ` on `K[X]/(f)` (Basu–Pollack–Roy, §4.3.2, p. 127,
and Proposition 4.53, p. 128). It is the Hankel matrix of the traces `Tr(g Xᵐ)`. -/
noncomputable def hermiteMatrix (f g : K[X]) : Matrix (Fin f.natDegree) (Fin f.natDegree) K :=
  TauCeti.hankelMatrix
    (fun m ↦ Algebra.trace K (AdjoinRoot f) (AdjoinRoot.mk f (g * X ^ m))) f.natDegree

/-- Hermite's matrix is the Hankel matrix of the traces `Tr(g Xᵐ)` on `K[X]/(f)`. -/
theorem hermiteMatrix_eq_hankelMatrix (f g : K[X]) :
    hermiteMatrix f g = TauCeti.hankelMatrix
      (fun m ↦ Algebra.trace K (AdjoinRoot f) (AdjoinRoot.mk f (g * X ^ m))) f.natDegree :=
  (rfl)

@[simp]
theorem hermiteMatrix_apply (f g : K[X]) (j k : Fin f.natDegree) :
    hermiteMatrix f g j k =
      Algebra.trace K (AdjoinRoot f) (AdjoinRoot.mk f (g * X ^ (j + k : ℕ))) := by
  rw [hermiteMatrix_eq_hankelMatrix, TauCeti.hankelMatrix_apply]

theorem isSymm_hermiteMatrix (f g : K[X]) : (hermiteMatrix f g).IsSymm := by
  rw [hermiteMatrix_eq_hankelMatrix]
  exact TauCeti.isSymm_hankelMatrix _ _

/-- **Entries of Hermite's matrix as power sums.** In a domain `L` over `K` in which `f` splits,
for instance an algebraically closed extension of `K`, the image of the `(j, k)` entry of
`Her(f, g)` is `∑ g(α) αʲ⁺ᵏ`, the sum over the roots `α` of `f` in `L` counted with multiplicity
(Basu–Pollack–Roy, Propositions 4.53–4.55, pp. 128–130, for monic `f` over a subfield of a real
closed field). -/
theorem algebraMap_hermiteMatrix_apply {L : Type*} [CommRing L] [IsDomain L] [Algebra K L]
    {f : K[X]} (hf : (f.map (algebraMap K L)).Splits) (g : K[X]) (j k : Fin f.natDegree) :
    algebraMap K L (hermiteMatrix f g j k) =
      ((f.map (algebraMap K L)).roots.map fun α ↦ aeval α g * α ^ (j + k : ℕ)).sum := by
  rw [hermiteMatrix_apply, AdjoinRoot.algebraMap_trace_mk_eq_sum_aroots_of_splits hf,
    aroots_def]
  simp

end Field

end Polynomial
