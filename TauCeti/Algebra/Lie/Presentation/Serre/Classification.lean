/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.Algebra.Lie.Presentation.Serre
import TauCeti.Algebra.Lie.Basis.Map
import TauCeti.Algebra.Lie.Basis.Reindex
import TauCeti.Algebra.Lie.Basis.Uniqueness
import TauCeti.Algebra.Lie.Presentation.Serre.FiniteType
import TauCeti.Algebra.Lie.Presentation.Serre.Injective

/-!
# The classification of the Lie algebras presented by Serre's relations

Let `K` be a field of characteristic zero. The Lie algebras presented by Serre's relations for two
Cartan matrices of finite type are isomorphic exactly when the matrices agree up to a renumbering of
the nodes. These are the split semisimple Lie algebras over `K`, so they are classified by their
Dynkin diagrams.

## Main results

* `Matrix.IsFiniteCartan.nonempty_toLieAlgebra_lieEquiv_iff`: the classification.

## References

* [J.P. Serre, *Complex Semisimple Lie Algebras*][serre1965], chapter VI
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972], §16
  and §18.4
-/

public section

/-- **Split semisimple Lie algebras are classified by their Cartan matrices**, over any field of
characteristic zero: the Lie algebras presented by Serre's relations for two Cartan matrices of
finite type are isomorphic exactly when a bijection of the nodes matches the entries. -/
theorem Matrix.IsFiniteCartan.nonempty_toLieAlgebra_lieEquiv_iff {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] (K : Type*) [Field K] [CharZero K]
    {A : Matrix m m ℤ} {B : Matrix n n ℤ} (hA : A.IsFiniteCartan) (hB : B.IsFiniteCartan) :
    Nonempty (A.ToLieAlgebra K ≃ₗ⁅K⁆ B.ToLieAlgebra K) ↔
      ∃ σ : m ≃ n, ∀ i j, B (σ i) (σ j) = A i j := by
  have := hA.isKilling_toLieAlgebra K
  have := hA.finite_toLieAlgebra K
  have := hB.isKilling_toLieAlgebra K
  have := hB.finite_toLieAlgebra K
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := ((hA.toLieAlgebraBasis K).map e).exists_equiv_A_eq (hB.toLieAlgebraBasis K)
    exact ⟨σ, fun i j ↦ by simpa using hσ j i⟩
  · exact ⟨((hA.toLieAlgebraBasis K).reindex σ).lieEquivOfCartanMatrixEq (hB.toLieAlgebraBasis K)
      (by ext i j; simp [← hσ])⟩
