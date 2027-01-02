/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Pinning
import TauCeti.Algebra.Lie.Presentation.Serre.Classification
import TauCeti.Algebra.Lie.Reductive.Pinning
import TauCeti.Algebra.Lie.Solvable.Basic

/-!
# The Cartan matrix is an invariant of a split reductive Lie algebra

Let `L` be a finite-dimensional Lie algebra over a field of characteristic zero with a pinning
(`TauCeti.KacMoody.IsPinning`) whose matrix has diagonal entries `2`, that is a split reductive Lie
algebra. Its derived algebra is the one presented by Serre's relations for this matrix
(`TauCeti.KacMoody.IsPinning.derivedSeriesEquiv`), which determines the matrix up to a renumbering
of the nodes (`Matrix.IsFiniteCartan.nonempty_toLieAlgebra_lieEquiv_iff`). The dimension of its
centre is that of the Cartan space minus the number of nodes
(`TauCeti.KacMoody.IsPinning.finrank_center_add_card`). So the matrix, up to a renumbering of the
nodes, and the dimension of the Cartan space are the same for all pinnings of `L` with diagonal
entries `2`
(`TauCeti.KacMoody.IsPinning.finrank_eq_and_exists_equiv_of_lieEquiv`).

The condition on the diagonal is necessary, because the definition of a pinning does not normalize
the simple coroots. If `h`, `e`, `f` is the standard basis of `sl₂`, then `h`, `e`, `f` give a
pinning with matrix `(2)`, and `h / 2`, `e`, `f / 2` give one with matrix `(1)`.

## Main results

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

namespace TauCeti.KacMoody.IsPinning

variable {I J K H H' L L' : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  [AddCommGroup H'] [Module K H'] [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
  {A : Matrix I I ℤ} {B : Matrix J J ℤ} {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}
  {S : CartanRealization (B.map (Int.cast : ℤ → K)) H'}
  {φ : H →ₗ[K] L} {E F : I → L} {φ' : H' →ₗ[K] L'} {E' F' : J → L'}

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
  obtain ⟨σ, hσ⟩ := (hA.nonempty_toLieAlgebra_lieEquiv_iff K hB).1
    ⟨((h.derivedSeriesEquiv hA).trans (θ.derivedSeriesCongr 1)).trans
      (h'.derivedSeriesEquiv hB).symm⟩
  refine ⟨?_, σ, hσ⟩
  rw [← h.finrank_center_add_card, ← h'.finrank_center_add_card, Fintype.card_congr σ,
    θ.centerCongr.toLinearEquiv.finrank_eq]

end TauCeti.KacMoody.IsPinning
