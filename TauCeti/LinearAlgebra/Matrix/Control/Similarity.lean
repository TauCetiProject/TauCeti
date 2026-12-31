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

/-!
# Similarity of controllable single-input pairs

A state-space equivalence between two pairs `(A, B)` and `(A', B')` is an invertible matrix `g`
with `g * A = A' * g` and `g * B = B'`. If `(A, B)` is controllable, a matrix with these two
properties is determined by them (`Matrix.IsControllable.eq_of_mul_eq_mul`).

For a single input, the characteristic polynomial is the only invariant: two controllable pairs
`(A, b)` and `(A', b')` with the same characteristic polynomial are related by exactly one
invertible `g` (`Matrix.IsControllable.existsUnique_units_conj_eq_and_mulVec_eq`). It sends the
basis `b, A b, …, A ^ (N - 1) b` to `b', A' b', …, A' ^ (N - 1) b'`. Everything holds over an
arbitrary commutative ring.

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
      rw [mulVec_mulVec, mulVec_mulVec, hM, hN, ← mulVec_mulVec, ← mulVec_mulVec, hx]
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
  have hli {A : Matrix n n R} {b : n → R} (hc : IsControllable A (replicateCol Unit b)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (hspan hc) (by simp)
  let B := Basis.mk (hli hc) (hspan hc)
  let e : (n → R) ≃ₗ[R] (n → R) :=
    B.equiv (Basis.mk (hli hc') (hspan hc')) (Equiv.refl _)
  have heB (j : Fin (Fintype.card n)) : e (A ^ (j : ℕ) *ᵥ b) = A' ^ (j : ℕ) *ᵥ b' := by
    simpa [B] using B.equiv_apply j (Basis.mk (hli hc') (hspan hc')) (Equiv.refl _)
  -- By the Cayley–Hamilton theorem `e` sends `f(A) b` to `f(A') b'` for every polynomial `f`.
  have he (k : ℕ) : e (A ^ k *ᵥ b) = A' ^ k *ᵥ b' := by
    have hdeg : (X ^ k %ₘ A.charpoly : R[X]).degree < Fintype.card n := by
      simpa [charpoly_degree_eq_dim] using degree_modByMonic_lt (X ^ k) A.charpoly_monic
    rw [pow_eq_aeval_mod_charpoly A k, pow_eq_aeval_mod_charpoly A' k, ← hA, aeval_def,
      aeval_def, eval₂_eq_sum, eval₂_eq_sum, sum_def, sum_def, sum_mulVec, sum_mulVec, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Algebra.smul_def, ← Algebra.smul_def, smul_mulVec, smul_mulVec, map_smul]
    exact congrArg _ (heB ⟨i, WithBot.coe_lt_coe.1 ((le_degree_of_mem_supp i hi).trans_lt hdeg)⟩)
  obtain ⟨g, hg⟩ : ∃ g : GL n R, ∀ v, (g : Matrix n n R) *ᵥ v = e v := by
    obtain ⟨g, hg⟩ := GeneralLinearGroup.toLin.surjective (.ofLinearEquiv e)
    exact ⟨g, fun v => by simpa using congr(($hg : (n → R) →ₗ[R] n → R) v)⟩
  have hgb : (g : Matrix n n R) *ᵥ b = b' := by simpa [hg] using he 0
  have hgA : (g : Matrix n n R) * A = A' * g := by
    refine mulVecLin_injective (B.ext fun j => ?_)
    have h := he (j + 1)
    rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, ← heB j] at h
    simpa [B, ← mulVec_mulVec, hg] using h
  refine ⟨g, ⟨?_, hgb⟩, fun g' ⟨hA', hb'⟩ => Units.ext ?_⟩
  · rw [hgA, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · refine hc.eq_of_mul_eq_mul ?_ hgA ?_
    · rw [← hA', Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    · rw [← replicateCol_mulVec, ← replicateCol_mulVec, hb', hgb]

end CommRing

end Matrix
