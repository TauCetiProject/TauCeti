/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.Rank.Corner
import TauCeti.LinearAlgebra.Matrix.Rank.Idempotent

/-!
# Corner ranks and Bruhat double cosets

Let `B` be the group of invertible upper triangular `n × n` matrices. The ranks of the lower left
corners of a matrix (`Matrix.cornerRank`) are constant on the double cosets of `B`. On the double
coset `B P_w B` of a permutation matrix they count the values of `w⁻¹` below a bound, and so they
determine `w`.

Over a field, `TauCeti.mem_doubleCoset_permutationGL_iff_finrank` characterises the same double
coset by the dimensions of the intersections of two flags. Corner ranks are algebraic expressions in
the entries of the matrix, and so they are suited to topological arguments.

## Main results

* `TauCeti.cornerRank_mul_mul`: corner ranks are invariant under multiplication on both sides by
  invertible upper triangular matrices.
* `TauCeti.cornerRank_permutationGL`: the corner ranks of a permutation matrix.
* `TauCeti.perm_eq_of_cornerRank_eq`: the corner ranks determine the permutation `w`.
-/

public section

open Finset Matrix

namespace TauCeti

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The corner ranks are constant on the double cosets of the group of invertible upper triangular
matrices. -/
theorem cornerRank_mul_mul {b b' : GL (Fin n) k} (hb : b ∈ upperTriangularGroup (Fin n) k)
    (hb' : b' ∈ upperTriangularGroup (Fin n) k) (g : GL (Fin n) k) (i j : Fin (n + 1)) :
    ((b * g * b' : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).cornerRank i j =
      (g : Matrix (Fin n) (Fin n) k).cornerRank i j := by
  have hB {b : GL (Fin n) k} (hb : b ∈ upperTriangularGroup (Fin n) k) :=
    UpperTriangularGroup.mem_iff.1 hb
  refine le_antisymm ?_ ?_
  · simpa only [Units.val_mul] using cornerRank_mul_mul_le (hB hb) (hB hb') i j
  · have := cornerRank_mul_mul_le (A := ((b * g * b' : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))
      (hB (inv_mem hb)) (hB (inv_mem hb')) i j
    simpa only [← Units.val_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using this

/-- The corner ranks of the permutation matrix `P_w` count the `a ≥ i` with `w⁻¹ a < j`. -/
theorem cornerRank_permutationGL [Nontrivial k] (w : Equiv.Perm (Fin n)) (i j : Fin (n + 1)) :
    (permutationGL (k := k) w : Matrix (Fin n) (Fin n) k).cornerRank i j =
      #{a : Fin n | i ≤ a.castSucc ∧ (w.symm a).castSucc < j} := by
  classical
  have h : (of fun a b : Fin n ↦ if i ≤ a.castSucc ∧ b.castSucc < j then
      (permutationGL (k := k) w : Matrix (Fin n) (Fin n) k) a b else 0) =
      diagonal (fun a ↦ if i ≤ a.castSucc ∧ (w.symm a).castSucc < j then (1 : k) else 0) *
        (permutationGL (k := k) w : Matrix (Fin n) (Fin n) k) := by
    ext a b
    by_cases hab : w.symm a = b <;> simp [diagonal_mul, PEquiv.toMatrix_apply, hab]
  rw [cornerRank_def, h,
    rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 (permutationGL w).isUnit)]
  refine Eq.trans ?_ ((rank_diagonal_indicator_one (K := k)
    {a : Fin n | i ≤ a.castSucc ∧ (w.symm a).castSucc < j}).trans (Fintype.card_subtype _))
  congr 2
  ext a
  simp [Set.indicator_apply]

/-- A permutation `w` is determined by the numbers of `a ≥ i` with `w⁻¹ a < j`. -/
private theorem perm_eq_of_card_eq {w w' : Equiv.Perm (Fin n)}
    (h : ∀ i j : Fin (n + 1), #{a : Fin n | i ≤ a.castSucc ∧ (w.symm a).castSucc < j} =
      #{a : Fin n | i ≤ a.castSucc ∧ (w'.symm a).castSucc < j}) : w = w' := by
  -- `w⁻¹ a < j` says that the count drops when the threshold `i` passes `a`
  have key (w : Equiv.Perm (Fin n)) (a : Fin n) (j : Fin (n + 1)) :
      #{b : Fin n | a.castSucc ≤ b.castSucc ∧ (w.symm b).castSucc < j} =
        #{b : Fin n | a.succ ≤ b.castSucc ∧ (w.symm b).castSucc < j} +
          if (w.symm a).castSucc < j then 1 else 0 := by
    have hite := Finset.sum_ite_eq' univ a fun b ↦ if (w.symm b).castSucc < j then 1 else 0
    rw [ite_eq_left (mem_univ a)] at hite
    rw [card_filter, card_filter, ← hite, ← sum_add_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp [hab, hab.le, hab.ne']
    · simp
    · simp [hab.not_ge, hab.not_gt, hab.ne]
  have hiff (a : Fin n) (j : Fin (n + 1)) :
      (w.symm a).castSucc < j ↔ (w'.symm a).castSucc < j := by
    have := h a.castSucc j
    rw [key w, key w', h a.succ j] at this
    split_ifs at this <;> omega
  refine Equiv.symm_bijective.injective (Equiv.ext fun a ↦ le_antisymm ?_ ?_)
  · exact Fin.castSucc_lt_succ_iff.1 ((hiff a _).2 Fin.castSucc_lt_succ)
  · exact Fin.castSucc_lt_succ_iff.1 ((hiff a _).1 Fin.castSucc_lt_succ)

/-- If `b₁ P_w b₂` and `b₁' P_w' b₂'`, with upper triangular `b₁, b₂, b₁', b₂'`, have the same
corner ranks, then `w = w'`. -/
theorem perm_eq_of_cornerRank_eq [Nontrivial k] {w w' : Equiv.Perm (Fin n)}
    {b₁ b₂ b₁' b₂' : GL (Fin n) k}
    (hb₁ : b₁ ∈ upperTriangularGroup (Fin n) k) (hb₂ : b₂ ∈ upperTriangularGroup (Fin n) k)
    (hb₁' : b₁' ∈ upperTriangularGroup (Fin n) k) (hb₂' : b₂' ∈ upperTriangularGroup (Fin n) k)
    (h : ∀ i j, ((b₁ * permutationGL w * b₂ : GL (Fin n) k) :
        Matrix (Fin n) (Fin n) k).cornerRank i j =
      ((b₁' * permutationGL w' * b₂' : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).cornerRank i j) :
    w = w' :=
  perm_eq_of_card_eq fun i j ↦ by
    simpa only [cornerRank_mul_mul hb₁ hb₂, cornerRank_mul_mul hb₁' hb₂',
      cornerRank_permutationGL] using h i j

end TauCeti
