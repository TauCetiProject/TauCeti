/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import TauCeti.FieldTheory.RealClosure.Galois
public import TauCeti.FieldTheory.RealClosure.Complexification
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Minpoly.Finite

/-! # Algebraic closedness of the complexification

`finrank_eq_one_of_forall_isSquare` proves that a finite extension of a finite
square-closed extension of a real closed field is trivial. `isAlgClosed_of_forall_isSquare`
then proves algebraic closedness of that square-closed field. In particular,
`isAlgClosed_quadraticAlgebra` proves that `R[i] = QuadraticAlgebra R (-1) 0` is
algebraically closed, and `nonempty_algEquiv_or` deduces that an algebraic extension of `R` is
`R` or `R[i]`. `Polynomial.natDegree_le_two_of_irreducible` bounds irreducible degrees by two;
the polynomial IVT development uses this bound. Consequently
`Polynomial.irreducible_iff_natDegree_eq_one_or_natDegree_eq_two_and_forall_eval_ne_zero` identifies
the irreducible polynomials as those of degree one and those of degree two without a root.
Open `scoped TauCeti.RealClosure` to enable the algebraic-closedness instance on this
quadratic algebra.

The proof puts finite extensions inside a finite normal closure. The 2-group argument
then applies to the Galois group over a square-closed intermediate field.

The degree bound generalizes Mathlib's `Irreducible.natDegree_le_two` from
`Mathlib.Analysis.Complex.Polynomial.Basic`, following its root, minimal polynomial,
and finite-dimension proof over an arbitrary real closed field.

## References

The algebraic argument uses a Sylow 2-subgroup of the Galois group; see Salma Kuhlmann,
[Real Algebraic Geometry, Lecture 5](https://www.math.uni-konstanz.de/algebra/WS0910/Notes05.pdf),
Theorem 2.2.
-/

public section

namespace TauCeti.RealClosure

open Module IntermediateField

variable {R C L : Type*} [Field R] [IsRealClosed R] [Field C] [Algebra R C]
    [FiniteDimensional R C] [Field L] [Algebra C L] [FiniteDimensional C L]

include R in
/-- Every finite extension of a finite square-closed extension of a real
closed field is trivial. -/
theorem finrank_eq_one_of_forall_isSquare (hsq : ∀ x : C, IsSquare x) :
    finrank C L = 1 := by
  let : Algebra R L := ((algebraMap C L).comp (algebraMap R C)).toAlgebra
  have : IsScalarTower R C L := .of_algebraMap_eq' rfl
  let M := AlgebraicClosure L
  have : FiniteDimensional R L := FiniteDimensional.trans R C L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap R L).injective
  have : IsGalois R M := { }
  let N := normalClosure R L M
  let : Algebra C N := ((algebraMap L N).comp (algebraMap C L)).toAlgebra
  have : IsScalarTower C L N := .of_algebraMap_eq' rfl
  have : IsScalarTower R C N := .of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R L N, IsScalarTower.algebraMap_eq R C L]
    rfl)
  have hN : Module.finrank C N = 1 := finrank_eq_one_of_isGalois_of_forall_isSquare (R := R) hsq
  exact Nat.eq_one_of_dvd_one (hN ▸ finrank_dvd_finrank_right C L N)

include R in
/-- A finite square-closed extension of a real closed field is algebraically closed. -/
theorem isAlgClosed_of_forall_isSquare (hsq : ∀ x : C, IsSquare x) : IsAlgClosed C := by
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  have : Fact (Irreducible p) := ⟨hp⟩
  have : FiniteDimensional C (AdjoinRoot p) :=
    (AdjoinRoot.powerBasis hp.ne_zero).finite
  have hdim := finrank_eq_one_of_forall_isSquare (R := R) (L := AdjoinRoot p) hsq
  have hdeg : p.natDegree = 1 := by
    rwa [(AdjoinRoot.powerBasis hp.ne_zero).finrank] at hdim
  exact Polynomial.exists_root_of_degree_eq_one
    ((Polynomial.degree_eq_iff_natDegree_eq_of_pos one_pos).mpr hdeg)

/-- The complexification `R[i]` of a real closed field is algebraically closed. -/
scoped instance isAlgClosed_quadraticAlgebra : IsAlgClosed (QuadraticAlgebra R (-1) 0) :=
  isAlgClosed_of_forall_isSquare (R := R) QuadraticAlgebra.isSquare

/-- An algebraic field extension of a real closed field `R` is isomorphic to `R` or to its
complexification `R[i]`. This generalizes Mathlib's `Real.nonempty_algEquiv_or`. -/
theorem nonempty_algEquiv_or (E : Type*) [Field E] [Algebra R E] [Algebra.IsAlgebraic R E] :
    Nonempty (E ≃ₐ[R] R) ∨ Nonempty (E ≃ₐ[R] QuadraticAlgebra R (-1) 0) :=
  IsAlgClosed.nonempty_algEquiv_or_of_finrank_eq_two E (QuadraticAlgebra.finrank_eq_two _ _)

open Polynomial in
/-- Irreducible polynomials over a real closed field have degree at most two. -/
theorem _root_.Polynomial.natDegree_le_two_of_irreducible (p : R[X]) (hp : Irreducible p) :
    p.natDegree ≤ 2 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero
    (QuadraticAlgebra R (-1) 0) p (degree_pos_of_irreducible hp).ne'
  have heq := minpoly.eq_of_irreducible hp hz
  have hdeg : p.natDegree = (minpoly R z).natDegree := by
    rw [← heq, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp.ne_zero))]
  rw [hdeg]
  exact (minpoly.natDegree_le z).trans_eq (QuadraticAlgebra.finrank_eq_two _ _)

end TauCeti.RealClosure

namespace Polynomial

/-- A polynomial over a real closed field is irreducible exactly when it has degree one, or degree
two and no root. -/
theorem irreducible_iff_natDegree_eq_one_or_natDegree_eq_two_and_forall_eval_ne_zero {R : Type*}
    [Field R] [IsRealClosed R] {p : R[X]} :
    Irreducible p ↔ p.natDegree = 1 ∨ p.natDegree = 2 ∧ ∀ x, p.eval x ≠ 0 := by
  have key (h2 : p.natDegree = 2) : Irreducible p ↔ ∀ x, p.eval x ≠ 0 := by
    have hp0 : p ≠ 0 := by rintro rfl; simp at h2
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three h2.ge (by omega),
      Multiset.eq_zero_iff_forall_notMem]
    simp [mem_roots hp0, IsRoot]
  constructor
  · intro h
    have := h.natDegree_pos
    have := p.natDegree_le_two_of_irreducible h
    obtain h1 | h2 : p.natDegree = 1 ∨ p.natDegree = 2 := by omega
    · exact .inl h1
    · exact .inr ⟨h2, (key h2).1 h⟩
  · rintro (h1 | ⟨h2, h⟩)
    · exact irreducible_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos one_pos).2 h1)
    · exact (key h2).2 h

end Polynomial
