/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Reachable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.FiniteType
import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion

/-!
# Similarity of controllable single-input pairs

A state-space equivalence between two pairs `(A, B)` and `(A', B')` is an invertible matrix `g`
with `g * A = A' * g` and `g * B = B'`. If `(A, B)` is controllable, a matrix with these two
properties is determined by them (`Matrix.IsControllable.eq_of_mul_eq_mul`).

For a single input, the characteristic polynomial is the only invariant: two controllable pairs
`(A, b)` and `(A', b')` with the same characteristic polynomial are related by exactly one
invertible `g` (`Matrix.IsControllable.existsUnique_units_conj_eq_and_mulVec_eq`). It sends the
basis `b, A b, …, A ^ (N - 1) b` to `b', A' b', …, A' ^ (N - 1) b'`. Every monic polynomial of
degree `N` occurs as this invariant
(`Polynomial.Monic.exists_charpoly_eq_and_isControllable`). Everything holds over an arbitrary
commutative ring.

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998: §5.1, the controller form of a single-input controllable pair.
-/

public section

open Module Polynomial

namespace Matrix

variable {R n m p : Type*} [Fintype n] [DecidableEq n]

section CommSemiring

variable [CommSemiring R] [Fintype m] [Fintype p]

/-- Two matrices intertwining `A` with the same `A'` and agreeing on the columns of `B` are equal
when the pair `(A, B)` is controllable. -/
theorem IsControllable.eq_of_mul_eq_mul {A : Matrix n n R} {B : Matrix n m R}
    (hc : IsControllable A B) {A' : Matrix p p R} {M N : Matrix p n R} (hM : M * A = A' * M)
    (hN : N * A = A' * N) (hB : M * B = N * B) : M = N := by
  have h : reachableSubspace A B ≤ LinearMap.eqLocus M.mulVecLin N.mulVecLin := by
    refine reachableSubspace_le (fun v => ?_) fun x hx => ?_
    · simp [hB]
    · simp only [LinearMap.mem_eqLocus, mulVecLin_apply] at hx ⊢
      have hMx : M *ᵥ (A *ᵥ x) = A' *ᵥ (M *ᵥ x) := by simp only [mulVec_mulVec, hM]
      have hNx : N *ᵥ (A *ᵥ x) = A' *ᵥ (N *ᵥ x) := by simp only [mulVec_mulVec, hN]
      rw [hMx, hNx, hx]
  rw [(isControllable_iff A B).1 hc, top_le_iff, LinearMap.eqLocus_eq_top] at h
  exact mulVecLin_injective h

end CommSemiring

section CommRing

variable [CommRing R] {A A' : Matrix n n R} {b b' : n → R}

/-- **Similarity of controllable single-input pairs.** If the pairs `(A, b)` and `(A', b')` are
controllable and `A`, `A'` have the same characteristic polynomial, then exactly one invertible
matrix `g` conjugates `A` to `A'` and sends `b` to `b'`. -/
theorem IsControllable.existsUnique_units_conj_eq_and_mulVec_eq
    (hc : IsControllable A (replicateCol Unit b)) (hc' : IsControllable A' (replicateCol Unit b'))
    (hA : A.charpoly = A'.charpoly) :
    ∃! g : GL n R, (g : Matrix n n R) * A * (g⁻¹ : GL n R) = A' ∧
      (g : Matrix n n R) *ᵥ b = b' := by
  nontriviality R
  have hspan {A : Matrix n n R} {b : n → R} (hc : IsControllable A (replicateCol Unit b)) :
      ⊤ ≤ Submodule.span R (Set.range fun j : Fin (Fintype.card n) => A ^ (j : ℕ) *ᵥ b) := by
    rw [← reachableSubspace_replicateCol, (isControllable_iff A _).1 hc]
  let B := basisOfTopLeSpanOfCardEqFinrank _ (hspan hc) (by simp)
  let B' := basisOfTopLeSpanOfCardEqFinrank _ (hspan hc') (by simp)
  have hdeg (A : Matrix n n R) : A.mulVecLin.charpoly.natDegree = Fintype.card n := by
    rw [charpoly_mulVecLin, charpoly_natDegree_eq_dim]
  -- In the bases `A ^ j b` and `A' ^ j b'` both matrices are the companion matrix of the common
  -- characteristic polynomial.
  have hcompanion : A.mulVecLin.toMatrix B B = A'.mulVecLin.toMatrix B' B' := by
    rw [A.mulVecLin.toMatrix_eq_companion_of_basis_shift B (hdeg A)
        fun j hj => by simp [B, pow_succ', mulVec_mulVec],
      A'.mulVecLin.toMatrix_eq_companion_of_basis_shift B' (hdeg A')
        fun j hj => by simp [B', pow_succ', mulVec_mulVec],
      reindex_companion_eq _ (hdeg A') (by rw [charpoly_mulVecLin, charpoly_mulVecLin, hA])]
  let e : (n → R) ≃ₗ[R] (n → R) := B.equiv B' (Equiv.refl _)
  have heA : (e : (n → R) →ₗ[R] n → R) ∘ₗ A.mulVecLin = A'.mulVecLin ∘ₗ e := by
    refine (LinearMap.toMatrix B B').injective ?_
    rw [LinearMap.toMatrix_comp B B B', LinearMap.toMatrix_comp B B' B',
      LinearMap.toMatrix_basis_equiv, hcompanion, Matrix.one_mul, Matrix.mul_one]
  have heb : e b = b' := by
    cases isEmpty_or_nonempty n with
    | inl _ => exact Subsingleton.elim _ _
    | inr _ => simpa [B, B'] using B.equiv_apply ⟨0, Fintype.card_pos⟩ B' (Equiv.refl _)
  obtain ⟨g, hg⟩ : ∃ g : GL n R, ∀ v, (g : Matrix n n R) *ᵥ v = e v := by
    obtain ⟨g, hg⟩ := GeneralLinearGroup.toLin.surjective (.ofLinearEquiv e)
    exact ⟨g, fun v => by simpa using congr(($hg : (n → R) →ₗ[R] n → R) v)⟩
  have hgb : (g : Matrix n n R) *ᵥ b = b' := (hg b).trans heb
  have hgA : (g : Matrix n n R) * A = A' * g := by
    refine ext_iff_mulVec.2 fun v => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, hg, hg]
    simpa using LinearMap.congr_fun heA v
  refine ⟨g, ⟨?_, hgb⟩, fun g' ⟨hA', hb'⟩ => Units.ext ?_⟩
  · rw [hgA, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · refine hc.eq_of_mul_eq_mul ?_ hgA ?_
    · rw [← hA', Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    · rw [← replicateCol_mulVec, ← replicateCol_mulVec, hb', hgb]

/-- **Realization of a characteristic polynomial by a controllable single-input pair.** Every monic
polynomial of degree `Fintype.card n` is the characteristic polynomial of the state matrix of a
controllable single-input pair with states indexed by `n`. -/
theorem _root_.Polynomial.Monic.exists_charpoly_eq_and_isControllable {q : R[X]} (hq : q.Monic)
    (hqd : q.natDegree = Fintype.card n) :
    ∃ (A : Matrix n n R) (b : n → R),
      A.charpoly = q ∧ IsControllable A (replicateCol Unit b) := by
  -- Take the endomorphism with characteristic polynomial `q` shifting the standard basis.
  let B := (Pi.basisFun R n).reindex (Fintype.equivFin n)
  obtain ⟨T, hT, hTB⟩ := B.exists_charpoly_eq_and_apply_basis_eq hq hqd
  have hT' : T.toMatrix'.charpoly = q := by
    rw [← hT, ← LinearMap.charpoly_toMatrix T (Pi.basisFun R n), LinearMap.toMatrix_eq_toMatrix']
  cases isEmpty_or_nonempty n with
  | inl _ => exact ⟨T.toMatrix', 0, hT', isControllable_of_isEmpty⟩
  | inr _ =>
    refine ⟨T.toMatrix', B ⟨0, Fintype.card_pos⟩, hT', ?_⟩
    have hpow (k : ℕ) (hk : k < Fintype.card n) :
        T.toMatrix' ^ k *ᵥ B ⟨0, Fintype.card_pos⟩ = B ⟨k, hk⟩ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, ih (by omega), LinearMap.toMatrix'_mulVec]
        exact hTB ⟨k, by omega⟩ hk
    rw [isControllable_iff, reachableSubspace_replicateCol, ← B.span_eq]
    exact congrArg _ (congrArg _ (funext fun j => hpow j j.isLt))

end CommRing

end Matrix
