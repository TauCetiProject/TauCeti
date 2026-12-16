/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base

/-!
# The Cartan matrix of the diagonal base of `GL_(n+1)`

The simple roots `e_k - e_(k+1)` of the diagonal base of `GL_(n+1)`
(`TauCeti.GeneralLinear.diagonalRootBase`) are labelled by the nodes `k : Fin n` of the Dynkin
diagram `A_n`, and in this labelling the Cartan matrix of the base is `CartanMatrix.A n`. This is
the labelling that marks the identification of the Weyl group of `GL_(n+1)` with the symmetric
group, `RootPairing.typeAWeylGroupEquiv`, so that the reflection in `e_k - e_(k+1)` is the
transposition of `k` and `k + 1`.

## Main definitions

* `TauCeti.GeneralLinear.diagonalSupportEquiv`: the labelling of the simple roots
  `e_k - e_(k+1)` by the nodes `k` of the Dynkin diagram `A_n`.

## Main results

* `TauCeti.GeneralLinear.cartanMatrix_diagonalRootBase`: in this labelling the Cartan matrix of
  the diagonal base is `CartanMatrix.A n`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Plate I.
-/

public section

namespace TauCeti.GeneralLinear

universe u

variable (n : ℕ)

/-- The labelling of the simple roots `e_k - e_(k+1)` of the diagonal base of `GL_(n+1)` by the
nodes `k : Fin n` of the Dynkin diagram `A_n`: the inverse of the bijection
`TauCeti.GeneralLinear.bijOn_diagonalSimpleRootIndex`. -/
noncomputable def diagonalSupportEquiv : (diagonalRootBase.{u} n).support ≃ Fin n :=
  ((bijOn_diagonalSimpleRootIndex.{u} n).equiv _).symm.trans (Equiv.Set.univ (Fin n))

/-- The simple root labelled `k` is `e_k - e_(k+1)`. -/
@[simp]
theorem coe_diagonalSupportEquiv_symm (k : Fin n) :
    ((diagonalSupportEquiv.{u} n).symm k : DiagonalRootIndex.{u} (n + 1)) =
      diagonalSimpleRootIndex n k := by
  simp [diagonalSupportEquiv, Set.BijOn.equiv]

/-- **The Cartan matrix of the diagonal base of `GL_(n+1)` is that of `A_n`** in the labelling
`diagonalSupportEquiv`. -/
theorem cartanMatrix_diagonalRootBase (i j : (diagonalRootBase.{u} n).support) :
    (diagonalRootBase.{u} n).cartanMatrix i j =
      CartanMatrix.A n (diagonalSupportEquiv n i) (diagonalSupportEquiv n j) := by
  obtain ⟨k, rfl⟩ := (diagonalSupportEquiv.{u} n).symm.surjective i
  obtain ⟨l, rfl⟩ := (diagonalSupportEquiv.{u} n).symm.surjective j
  have h := (diagonalRootBase.{u} n).algebraMap_cartanMatrixIn_apply ℤ
    ((diagonalSupportEquiv n).symm k) ((diagonalSupportEquiv n).symm l)
  rw [Algebra.algebraMap_self_apply, coe_diagonalSupportEquiv_symm, coe_diagonalSupportEquiv_symm,
    diagonalRootDatum_pairing_diagonalSimpleRootIndex] at h
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h

end TauCeti.GeneralLinear
