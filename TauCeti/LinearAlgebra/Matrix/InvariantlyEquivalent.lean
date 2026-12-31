/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.LinearAlgebra.Matrix.Charpoly.ConjInvariants

/-!
# Matrices with the same polynomial invariants

Let `A` be a set of square matrices and `Γ` a set of invertible matrices of the same size. Two
matrices `x` and `y` are invariantly equivalent (`Matrix.InvariantlyEquivalent A Γ x y`) if every
polynomial in the entries whose restriction to `A` is invariant under conjugation by `Γ` takes the
same value at `x` and `y`. When `Γ` is a reductive group acting on an affine space `A` over an
algebraically closed field, this says that `x` and `y` have the same image in the
invariant-theoretic quotient of `A` by `Γ`.

The relation is coarser than conjugacy by `Γ`: over an infinite field the conjugation
invariants of all square matrices are the polynomials in the coefficients of the characteristic
polynomial, so two matrices are invariantly equivalent for the general linear group exactly when
their characteristic polynomials agree (`Matrix.invariantlyEquivalent_univ_iff_charpoly_eq`). For
example a nilpotent matrix is equivalent to `0`.

## Main definitions

* `Matrix.InvariantlyEquivalent`: equality of the values of all invariant polynomials.
-/

public section

open MvPolynomial

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- `x` and `y` are invariantly equivalent for the conjugation action of `Γ` on `A` if every
polynomial in the entries whose restriction to `A` is invariant under conjugation by `Γ` takes the
same value at `x` and `y`. -/
def InvariantlyEquivalent (A Γ : Set (Matrix n n R)) (x y : Matrix n n R) : Prop :=
  ∀ f : MvPolynomial (n × n) R,
    (∀ g ∈ Γ, ∀ z ∈ A, eval (fun ij : n × n => (g * z * g⁻¹) ij.1 ij.2) f =
      eval (fun ij : n × n => z ij.1 ij.2) f) →
    eval (fun ij : n × n => x ij.1 ij.2) f = eval (fun ij : n × n => y ij.1 ij.2) f

variable {A Γ : Set (Matrix n n R)} {x y z : Matrix n n R}

/-- The defining formula of `Matrix.InvariantlyEquivalent`. -/
theorem invariantlyEquivalent_iff : InvariantlyEquivalent A Γ x y ↔
    ∀ f : MvPolynomial (n × n) R,
      (∀ g ∈ Γ, ∀ z ∈ A, eval (fun ij : n × n => (g * z * g⁻¹) ij.1 ij.2) f =
        eval (fun ij : n × n => z ij.1 ij.2) f) →
      eval (fun ij : n × n => x ij.1 ij.2) f = eval (fun ij : n × n => y ij.1 ij.2) f :=
  Iff.rfl

@[refl]
theorem InvariantlyEquivalent.refl (x : Matrix n n R) : InvariantlyEquivalent A Γ x x :=
  fun _ _ => rfl

@[symm]
theorem InvariantlyEquivalent.symm (h : InvariantlyEquivalent A Γ x y) :
    InvariantlyEquivalent A Γ y x :=
  fun f hf => (h f hf).symm

@[trans]
theorem InvariantlyEquivalent.trans (h : InvariantlyEquivalent A Γ x y)
    (h' : InvariantlyEquivalent A Γ y z) : InvariantlyEquivalent A Γ x z :=
  fun f hf => (h f hf).trans (h' f hf)

variable (A Γ) in
/-- Invariant equivalence is an equivalence relation. -/
theorem equivalence_invariantlyEquivalent : Equivalence (InvariantlyEquivalent A Γ) :=
  ⟨.refl, .symm, .trans⟩

/-- An element of `A` is invariantly equivalent to its conjugates by `Γ`. -/
theorem invariantlyEquivalent_mul_mul_inv {g : Matrix n n R} (hg : g ∈ Γ) (hx : x ∈ A) :
    InvariantlyEquivalent A Γ x (g * x * g⁻¹) :=
  fun _ hf => (hf g hg x hx).symm

/-- Over an infinite field, two square matrices are invariantly equivalent for the general linear
group if and only if they have the same characteristic polynomial. -/
theorem invariantlyEquivalent_univ_iff_charpoly_eq {K : Type*} [Field K] [Infinite K]
    {x y : Matrix n n K} :
    InvariantlyEquivalent Set.univ {g | IsUnit g} x y ↔ x.charpoly = y.charpoly := by
  have hinv (f : MvPolynomial (n × n) K) : f ∈ TauCeti.Matrix.conjInvariants K n ↔
      ∀ g ∈ {g : Matrix n n K | IsUnit g}, ∀ z ∈ (Set.univ : Set (Matrix n n K)),
        eval (fun ij : n × n => (g * z * g⁻¹) ij.1 ij.2) f =
          eval (fun ij : n × n => z ij.1 ij.2) f := by
    rw [TauCeti.Matrix.mem_conjInvariants_iff]
    refine ⟨?_, fun h g z => by simpa using h g g.isUnit z trivial⟩
    rintro h _ ⟨g, rfl⟩ z -
    simpa using h g z
  simp only [invariantlyEquivalent_iff, ← hinv, ← TauCeti.Matrix.range_charpolyCoeffAlgHom,
    AlgHom.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    TauCeti.Matrix.eval_charpolyCoeffAlgHom]
  refine ⟨fun h => ?_, fun h Q => by rw [h]⟩
  ext i
  by_cases hi : i < Fintype.card n
  · simpa using h (X ⟨i, hi⟩)
  · exact Polynomial.IsMonicOfDegree.coeff_eq ⟨charpoly_natDegree_eq_dim x, x.charpoly_monic⟩
      ⟨charpoly_natDegree_eq_dim y, y.charpoly_monic⟩ (not_lt.1 hi)

end Matrix
