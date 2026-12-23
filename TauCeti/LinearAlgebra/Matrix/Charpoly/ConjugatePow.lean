/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Polynomial.Nilpotent
public import TauCeti.LinearAlgebra.Eigenspace.ConjugatePow
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Characteristic polynomial of a matrix conjugate to its own power

Let `A` and `S` be invertible `n × n` matrices over a commutative ring `R` with
`A * S = S ^ q * A`, and let `T = S ^ (q ^ n! - 1)`. Then the characteristic polynomial of `T` and
`(X - 1) ^ n` differ by a nilpotent polynomial, and `T - 1` is nilpotent. If `R` is reduced, then
the characteristic polynomial of `T` is `(X - 1) ^ n`, and `(T - 1) ^ n = 0`.

Over an algebraically closed field, `y ↦ y ^ q` permutes the eigenvalues of `S`, so each eigenvalue
`μ` satisfies `μ ^ (q ^ n! - 1) = 1`
(`Matrix.pow_pow_factorial_sub_one_eq_one_of_mul_eq_mul_pow`). An element of `R` is nilpotent if it
vanishes in the algebraic closure of the residue field of each prime, so the statement for `R`
follows from the statement for these fields. The statements on `T - 1` follow by the
Cayley–Hamilton theorem.

For a tame inertia generator `τ` and a Frobenius element `φ` with `φ τ φ⁻¹ = τ ^ q`, this says that
a power of `τ` that depends only on `q` and `n` acts unipotently over each base.

## Main results

* `Matrix.isNilpotent_charpoly_pow_sub_X_sub_one_pow_of_mul_eq_pow_mul`: over any commutative ring,
  the characteristic polynomial of `T` is `(X - 1) ^ n` up to a nilpotent polynomial.
* `Matrix.isNilpotent_pow_sub_one_of_mul_eq_pow_mul`: over any commutative ring, `T - 1` is
  nilpotent.
* `Matrix.charpoly_pow_eq_X_sub_one_pow_of_mul_eq_pow_mul`: over a reduced ring, the characteristic
  polynomial of `T` is `(X - 1) ^ n`.
* `Matrix.pow_sub_one_pow_card_eq_zero_of_mul_eq_pow_mul`: over a reduced ring,
  `(T - 1) ^ n = 0`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.1.3.
-/

public section

open Polynomial

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The case of an algebraically closed field: the eigenvalues of `S ^ (q ^ n! - 1)` are the powers
`μ ^ (q ^ n! - 1) = 1` of the eigenvalues `μ` of `S`. -/
private theorem charpoly_pow_eq_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    {A S : Matrix n n K} {q : ℕ} (hA : IsUnit A) (hS : IsUnit S) (hAS : A * S = S ^ q * A) :
    (S ^ (q ^ (Fintype.card n).factorial - 1)).charpoly = (X - 1) ^ Fintype.card n := by
  obtain ⟨u, rfl⟩ := hA
  have h : S * (↑u⁻¹ : Matrix n n K) = (↑u⁻¹ : Matrix n n K) * S ^ q := by
    rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, ← hAS, Units.inv_mul_cancel_left]
  have hsp := IsAlgClosed.splits S.charpoly
  have key := charpoly_aeval_eq_prod_roots_charpoly_of_splits hsp
    (X ^ (q ^ (Fintype.card n).factorial - 1))
  rw [map_pow, aeval_X] at key
  have hroots : ∀ μ ∈ S.charpoly.roots,
      X - C ((X ^ (q ^ (Fintype.card n).factorial - 1) : K[X]).eval μ) = (X - 1 : K[X]) :=
    fun μ hμ ↦ by
      rw [eval_pow, eval_X, pow_pow_factorial_sub_one_eq_one_of_mul_eq_mul_pow h hS u⁻¹.isUnit
        (isRoot_of_mem_roots hμ), C_1]
  rw [key, Multiset.map_congr rfl hroots, Multiset.map_const', Multiset.prod_replicate,
    splits_iff_card_roots.mp hsp, charpoly_natDegree_eq_dim]

variable {R : Type*} [CommRing R] {A S : Matrix n n R} {q : ℕ}

/-- **The characteristic polynomial of a uniform power, up to nilpotents.** Let `A`, `S` be
invertible `n × n` matrices over a commutative ring with `A * S = S ^ q * A`. Then the
characteristic polynomial of `S ^ (q ^ n! - 1)` differs from `(X - 1) ^ n` by a nilpotent
polynomial. -/
theorem isNilpotent_charpoly_pow_sub_X_sub_one_pow_of_mul_eq_pow_mul (hA : IsUnit A)
    (hS : IsUnit S) (hAS : A * S = S ^ q * A) :
    IsNilpotent ((S ^ (q ^ (Fintype.card n).factorial - 1)).charpoly -
      (X - 1) ^ Fintype.card n) := by
  refine Polynomial.isNilpotent_iff.mpr fun k ↦ nilpotent_iff_mem_prime.mpr fun p hp ↦ ?_
  -- Each coefficient vanishes in the algebraic closure of the residue field of `p`.
  let f : R →+* AlgebraicClosure p.ResidueField :=
    (algebraMap p.ResidueField _).comp (algebraMap R p.ResidueField)
  have hker : RingHom.ker f = p :=
    (RingHom.ker_comp_of_injective _ (algebraMap p.ResidueField _).injective).trans
      p.ker_algebraMap_residueField
  have hf := charpoly_pow_eq_of_isAlgClosed (hA.map f.mapMatrix) (hS.map f.mapMatrix) (q := q)
    (by rw [← map_mul, ← map_pow, ← map_mul, hAS])
  rw [← map_pow, RingHom.mapMatrix_apply, charpoly_map] at hf
  rw [← hker, RingHom.mem_ker, ← coeff_map, Polynomial.map_sub, hf]
  simp

/-- **A uniform power is unipotent.** Let `A`, `S` be invertible `n × n` matrices over a commutative
ring with `A * S = S ^ q * A`. Then `S ^ (q ^ n! - 1) - 1` is nilpotent. -/
theorem isNilpotent_pow_sub_one_of_mul_eq_pow_mul (hA : IsUnit A) (hS : IsUnit S)
    (hAS : A * S = S ^ q * A) : IsNilpotent (S ^ (q ^ (Fintype.card n).factorial - 1) - 1) := by
  have h := (isNilpotent_charpoly_pow_sub_X_sub_one_pow_of_mul_eq_pow_mul hA hS hAS).map
    (aeval (S ^ (q ^ (Fintype.card n).factorial - 1)))
  rw [map_sub, aeval_self_charpoly, zero_sub, isNilpotent_neg_iff, map_pow, map_sub, aeval_X,
    map_one] at h
  exact h.of_pow

/-- **The characteristic polynomial of a uniform power over a reduced ring.** Let `A`, `S` be
invertible `n × n` matrices over a reduced commutative ring with `A * S = S ^ q * A`. Then the
characteristic polynomial of `S ^ (q ^ n! - 1)` is `(X - 1) ^ n`. -/
theorem charpoly_pow_eq_X_sub_one_pow_of_mul_eq_pow_mul [IsReduced R] (hA : IsUnit A)
    (hS : IsUnit S) (hAS : A * S = S ^ q * A) :
    (S ^ (q ^ (Fintype.card n).factorial - 1)).charpoly = (X - 1) ^ Fintype.card n :=
  -- The leading coefficient of the difference is nilpotent, hence zero.
  sub_eq_zero.mp <| leadingCoeff_eq_zero.mp (Polynomial.isNilpotent_iff.mp
    (isNilpotent_charpoly_pow_sub_X_sub_one_pow_of_mul_eq_pow_mul hA hS hAS) _).eq_zero

/-- Over a reduced commutative ring, `S ^ (q ^ n! - 1) - 1` is nilpotent of order at most `n`:
`(S ^ (q ^ n! - 1) - 1) ^ n = 0`. -/
theorem pow_sub_one_pow_card_eq_zero_of_mul_eq_pow_mul [IsReduced R] (hA : IsUnit A)
    (hS : IsUnit S) (hAS : A * S = S ^ q * A) :
    (S ^ (q ^ (Fintype.card n).factorial - 1) - 1) ^ Fintype.card n = 0 := by
  have h := aeval_self_charpoly (S ^ (q ^ (Fintype.card n).factorial - 1))
  rwa [charpoly_pow_eq_X_sub_one_pow_of_mul_eq_pow_mul hA hS hAS, map_pow, map_sub, aeval_X,
    map_one] at h

end Matrix
