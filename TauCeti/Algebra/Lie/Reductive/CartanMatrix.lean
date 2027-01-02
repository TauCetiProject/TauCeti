/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Pinning
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import TauCeti.Algebra.Lie.Basis.Map
import TauCeti.Algebra.Lie.Basis.Uniqueness
import TauCeti.Algebra.Lie.Presentation.Serre.FiniteType
import TauCeti.Algebra.Lie.Reductive.Pinning
import TauCeti.Algebra.Lie.Solvable.Basic

/-!
# The Cartan matrix is an invariant of a split reductive Lie algebra

Let `K` be a field of characteristic zero. The Lie algebras presented by Serre's relations for two
Cartan matrices of finite type are isomorphic exactly when the matrices agree up to a renumbering of
the nodes (`Matrix.IsFiniteCartan.nonempty_toLieAlgebra_lieEquiv_iff`). These are the split
semisimple Lie algebras over `K`, so they are classified by their Dynkin diagrams.

Let now `L` be a finite-dimensional Lie algebra with a pinning (`TauCeti.KacMoody.IsPinning`) whose
matrix has diagonal entries `2`, that is a split reductive Lie algebra. Its derived algebra is the
one presented by Serre's relations for this matrix, and the dimension of its centre is that of the
Cartan space minus the number of nodes (`TauCeti.KacMoody.IsPinning.finrank_center_add_card`). So
the matrix, up to a renumbering of the nodes, and the dimension of the Cartan space are the same for
all pinnings of `L` with diagonal entries `2`
(`TauCeti.KacMoody.IsPinning.finrank_eq_and_exists_equiv_of_lieEquiv`).

The condition on the diagonal is necessary, because the definition of a pinning does not normalize
the simple coroots. If `h`, `e`, `f` is the standard basis of `sl₂`, then `h`, `e`, `f` give a
pinning with matrix `(2)`, and `h / 2`, `e`, `f / 2` give one with matrix `(1)`.

## Main results

* `Matrix.IsFiniteCartan.nonempty_toLieAlgebra_lieEquiv_iff`: split semisimple Lie algebras are
  classified by their Cartan matrices.
* `TauCeti.KacMoody.IsPinning.nonempty_toLieAlgebra_lieEquiv_derivedSeries`: the derived algebra of
  a Lie algebra with a pinning of finite type is presented by Serre's relations.
* `TauCeti.KacMoody.IsPinning.finrank_eq_and_exists_equiv_of_lieEquiv`: isomorphic split reductive
  Lie algebras have the same rank and the same Cartan matrix, for pinnings whose matrices have
  diagonal entries `2`.

## References

* [J.P. Serre, *Complex Semisimple Lie Algebras*][serre1965], chapter VI
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972], §16
  and §18.4
-/

public section

open LieAlgebra Module

/-- **Split semisimple Lie algebras are classified by their Cartan matrices**, over any field of
characteristic zero: the Lie algebras presented by Serre's relations for two Cartan matrices of
finite type are isomorphic exactly when a bijection of the nodes matches the entries. -/
theorem Matrix.IsFiniteCartan.nonempty_toLieAlgebra_lieEquiv_iff {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] (K : Type*) [Field K] [CharZero K]
    {A : Matrix m m ℤ} {B : Matrix n n ℤ} (hA : A.IsFiniteCartan) (hB : B.IsFiniteCartan) :
    Nonempty (A.ToLieAlgebra K ≃ₗ⁅K⁆ B.ToLieAlgebra K) ↔
      ∃ σ : m ≃ n, ∀ i j, B (σ i) (σ j) = A i j := by
  have := hB.isKilling_toLieAlgebra K
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := ((hA.toLieAlgebraBasis K).map e).exists_equiv_A_eq (hB.toLieAlgebraBasis K)
    exact ⟨σ, fun i j ↦ by simpa using hσ j i⟩
  · have hs := (TauCeti.isSerreSystem_serre K B).submatrix σ.injective
    rw [show B.submatrix σ σ = A from Matrix.ext hσ] at hs
    refine ⟨.ofBijective (TauCeti.serreLift hs) ⟨hA.serreLift_injective hs fun i ↦
      (hB.linearIndependent_serreH K).ne_zero (σ i), TauCeti.serreLift_surjective hs ?_⟩⟩
    rw [σ.surjective.range_comp, σ.surjective.range_comp,
      TauCeti.lieSpan_serreE_union_serreF_eq_top]

namespace TauCeti.KacMoody.IsPinning

variable {I J K H H' L L' : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  [AddCommGroup H'] [Module K H'] [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
  {A : Matrix I I ℤ} {B : Matrix J J ℤ} {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}
  {S : CartanRealization (B.map (Int.cast : ℤ → K)) H'}
  {φ : H →ₗ[K] L} {E F : I → L} {φ' : H' →ₗ[K] L'} {E' F' : J → L'}

section FiniteType

variable [Fintype I] [DecidableEq I]

/-- The derived algebra of a Lie algebra with a pinning of finite type is presented by Serre's
relations. -/
theorem nonempty_toLieAlgebra_lieEquiv_derivedSeries (h : IsPinning R φ E F)
    (hA : A.IsFiniteCartan) : Nonempty (A.ToLieAlgebra K ≃ₗ⁅K⁆ derivedSeries K L 1) := by
  have e := LieHom.equivRangeOfInjective _ (hA.serreLift_injective h.isSerreSystem fun i ↦
    (map_ne_zero_iff φ h.injective).2 (R.coroot_linearIndependent.ne_zero i))
  rw [h.range_serreLift_eq_derivedSeries] at e
  exact ⟨e⟩

end FiniteType

/-- **The Cartan matrix and the rank are invariants of a split reductive Lie algebra.** Let two
finite-dimensional Lie algebras have pinnings whose matrices have diagonal entries `2`. If the Lie
algebras are isomorphic, by an isomorphism which need not match the pinnings, then their Cartan
spaces have the same dimension, and a bijection of the nodes matches the two matrices. Without the
condition on the diagonal this fails: `sl₂` has pinnings with the matrices `(2)` and `(1)`. -/
theorem finrank_eq_and_exists_equiv_of_lieEquiv [FiniteDimensional K L]
    (h : IsPinning R φ E F) (h' : IsPinning S φ' E' F') (hA : ∀ i, A i i = 2)
    (hB : ∀ j, B j j = 2) (θ : L ≃ₗ⁅K⁆ L') :
    finrank K H = finrank K H' ∧ ∃ σ : I ≃ J, ∀ i j, B (σ i) (σ j) = A i j := by
  classical
  have : FiniteDimensional K L' := .equiv θ.toLinearEquiv
  have : FiniteDimensional K H := .of_injective φ h.injective
  have : FiniteDimensional K H' := .of_injective φ' h'.injective
  have := R.coroot_linearIndependent.finite
  have := S.coroot_linearIndependent.finite
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  replace hA := h.isFiniteCartan hA
  replace hB := h'.isFiniteCartan hB
  obtain ⟨e⟩ := h.nonempty_toLieAlgebra_lieEquiv_derivedSeries hA
  obtain ⟨e'⟩ := h'.nonempty_toLieAlgebra_lieEquiv_derivedSeries hB
  obtain ⟨σ, hσ⟩ := (hA.nonempty_toLieAlgebra_lieEquiv_iff K hB).1
    ⟨(e.trans (θ.derivedSeriesCongr 1)).trans e'.symm⟩
  refine ⟨?_, σ, hσ⟩
  rw [← h.finrank_center_add_card, ← h'.finrank_center_add_card, Fintype.card_congr σ,
    θ.centerCongr.toLinearEquiv.finrank_eq]

end TauCeti.KacMoody.IsPinning
