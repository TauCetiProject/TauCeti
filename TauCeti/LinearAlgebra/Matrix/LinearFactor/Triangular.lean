/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.LinearFactor.Reorder
import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Solution
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Triangular linear matrix factors and factor reordering

`Matrix.factorSwap`, adjacent factor swaps, words of swaps, and permutation reorderings
preserve `BlockTriangular r` for any ranking `r` into a linear order. With an injective ranking
and pairwise disjoint diagonals, these operations are admissible and permute the diagonals.

The proofs use `Matrix.BlockTriangular.isCoprime_charpoly_of_disjoint_diag` from
`TauCeti.LinearAlgebra.Matrix.Charpoly.Block` through the Sylvester determinant criterion,
and `Matrix.blockTriangular_sylvesterSol` and `Matrix.sylvesterSol_diag_of_blockTriangular`
from `TauCeti.LinearAlgebra.Matrix.SylvesterMap.Solution`.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), §4(c) and Proposition 4.8.
-/

public section

open Matrix TauCeti.BraidGroup TauCeti Fin List

namespace Matrix

section BlockTriangularSwap
variable {K n α : Type*} [Field K] [Fintype n] [DecidableEq n] [LinearOrder α]
variable {r : n → α} {X Y : Matrix n n K}

/-- For an injective ranking `r`, two `BlockTriangular r` matrices with disjoint diagonals
lie in `CanSwap`. -/
theorem canSwap_of_blockTriangular (hr : Function.Injective r)
    (hX : X.BlockTriangular r) (hY : Y.BlockTriangular r) (hdisj : ∀ i j, X i i ≠ Y j j) :
    CanSwap X Y := by
  have hdet := sylvesterDet_ne_zero_of_blockTriangular hr hX hY hdisj
  refine (canSwap_iff_det_sylvesterSol_ne_zero X Y).mpr ⟨hdet, ?_⟩
  rw [(blockTriangular_sylvesterSol hX hY).det_eq_prod_diag hr, Finset.prod_ne_zero_iff]
  intro i _; rw [sylvesterSol_diag_of_blockTriangular hr hX hY hdisj i]
  exact inv_ne_zero (sub_ne_zero.mpr (hdisj i i).symm)

private theorem blockTriangular_inv_sylvesterSol (hX : X.BlockTriangular r)
    (hY : Y.BlockTriangular r) : ((sylvesterSol Y X)⁻¹).BlockTriangular r := by
  by_cases hdet : IsUnit (sylvesterSol Y X).det
  · let : Invertible (sylvesterSol Y X) := invertibleOfIsUnitDet _ hdet
    exact blockTriangular_inv_of_blockTriangular (blockTriangular_sylvesterSol hX hY)
  · rw [nonsing_inv_apply_not_isUnit _ hdet]
    exact BlockTriangular.zero

/-- The first output of `factorSwap` of two block triangular matrices is block triangular. -/
theorem blockTriangular_factorSwap_fst (hX : X.BlockTriangular r) (hY : Y.BlockTriangular r) :
    (factorSwap X Y).1.BlockTriangular r := by
  rw [factorSwap_fst]
  exact hX.add (blockTriangular_inv_sylvesterSol hX hY)

/-- The second output of `factorSwap` of two block triangular matrices is block triangular. -/
theorem blockTriangular_factorSwap_snd (hX : X.BlockTriangular r) (hY : Y.BlockTriangular r) :
    (factorSwap X Y).2.BlockTriangular r := by
  rw [factorSwap_snd]
  exact hY.sub (blockTriangular_inv_sylvesterSol hX hY)

/-- For an injective ranking `r` and `BlockTriangular r` inputs with disjoint diagonals,
`(factorSwap X Y).1` has the diagonal of `Y`. -/
theorem factorSwap_fst_diag_of_blockTriangular (hr : Function.Injective r)
    (hX : X.BlockTriangular r) (hY : Y.BlockTriangular r) (hdisj : ∀ i j, X i i ≠ Y j j) (i : n) :
    (factorSwap X Y).1 i i = Y i i := by
  have hcan := canSwap_of_blockTriangular hr hX hY hdisj
  have hΛ := blockTriangular_sylvesterSol hX hY
  have hinv := congrFun (hΛ.diag_inv_mul_diag hr
    (isUnit_iff_ne_zero.mpr hcan.det_sylvesterSol_ne_zero)) i
  simp only [Pi.mul_apply, diag_apply, Pi.one_apply,
    sylvesterSol_diag_of_blockTriangular hr hX hY hdisj i] at hinv
  have hne : Y i i - X i i ≠ 0 := sub_ne_zero.mpr (hdisj i i).symm
  have hinv' := (mul_inv_eq_one₀ hne).mp hinv
  rw [factorSwap_fst, Matrix.add_apply, hinv', add_sub_cancel]

/-- For an injective ranking `r` and `BlockTriangular r` inputs with disjoint diagonals,
`(factorSwap X Y).2` has the diagonal of `X`. -/
theorem factorSwap_snd_diag_of_blockTriangular (hr : Function.Injective r)
    (hX : X.BlockTriangular r) (hY : Y.BlockTriangular r) (hdisj : ∀ i j, X i i ≠ Y j j) (i : n) :
    (factorSwap X Y).2 i i = X i i := by
  have h1 := factorSwap_fst_diag_of_blockTriangular hr hX hY hdisj i
  rw [factorSwap_fst, Matrix.add_apply] at h1; rw [factorSwap_snd, Matrix.sub_apply]
  linear_combination -h1

end BlockTriangularSwap

end Matrix

namespace Fin
variable {K n α : Type*} [Field K] [Fintype n] [DecidableEq n] [LinearOrder α] {d : ℕ}
variable {r : n → α} {X : Fin d → Matrix n n K}

/-- For an injective ranking `r`, an adjacent swap is admissible on `BlockTriangular r`
tuples when the two swapped factors have disjoint diagonals. -/
theorem canAdjFactorSwap_of_blockTriangular (hr : Function.Injective r) (i : Fin (d - 1))
    (hX : ∀ k, (X k).BlockTriangular r) (hdisj : ∀ a b, X (strand i) a a ≠ X (strandSucc i) b b) :
    CanAdjFactorSwap i X :=
  (canAdjFactorSwap_iff i X).mpr (Matrix.canSwap_of_blockTriangular hr (hX _) (hX _) hdisj)
/-- An adjacent factor swap preserves block triangularity. -/
theorem blockTriangular_adjFactorSwap (i : Fin (d - 1))
    (hX : ∀ k, (X k).BlockTriangular r) (k : Fin d) : (adjFactorSwap i X k).BlockTriangular r := by
  by_cases h1 : k = strand i
  · subst h1
    rw [adjFactorSwap_strand]
    exact Matrix.blockTriangular_factorSwap_fst (hX _) (hX _)
  · by_cases h2 : k = strandSucc i
    · subst h2
      rw [adjFactorSwap_strandSucc]
      exact Matrix.blockTriangular_factorSwap_snd (hX _) (hX _)
    · rw [adjFactorSwap_of_ne i X h1 h2]
      exact hX k
/-- For an injective ranking and block triangular factors with disjoint swapped diagonals,
an adjacent swap permutes the diagonals by `transposition i`. -/
theorem adjFactorSwap_diag_of_blockTriangular (hr : Function.Injective r) (i : Fin (d - 1))
    (hX : ∀ k, (X k).BlockTriangular r) (hdisj : ∀ a b, X (strand i) a a ≠ X (strandSucc i) b b)
    (k : Fin d) (a : n) : adjFactorSwap i X k a a = X (transposition i k) a a := by
  by_cases h1 : k = strand i
  · subst h1; rw [adjFactorSwap_strand, transposition_apply_strand]
    exact Matrix.factorSwap_fst_diag_of_blockTriangular hr (hX _) (hX _) hdisj a
  · by_cases h2 : k = strandSucc i
    · subst h2; rw [adjFactorSwap_strandSucc, transposition_apply_strandSucc]
      exact Matrix.factorSwap_snd_diag_of_blockTriangular hr (hX _) (hX _) hdisj a
    · rw [adjFactorSwap_of_ne i X h1 h2, transposition_eq_swap,
        Equiv.swap_apply_of_ne_of_ne h1 h2]

end Fin

namespace List
variable {K n α : Type*} [Field K] [Fintype n] [DecidableEq n] [LinearOrder α] {d : ℕ}
variable {r : n → α} {X : Fin d → Matrix n n K}

private theorem wordFactorSwap_blockTriangular_spec (hr : Function.Injective r)
    (ω : List (Fin (d - 1))) (hX : ∀ k, (X k).BlockTriangular r)
    (hdisj : _root_.Pairwise fun i j ↦ ∀ a b, X i a a ≠ X j b b) :
    CanWordFactorSwap ω X ∧
      (∀ k a, wordFactorSwap ω X k a a = X ((permCoxeterSystem d).wordProd ω k) a a) := by
  induction ω generalizing X with
  | nil => exact ⟨by simp, fun k a ↦ by simp⟩
  | cons i ω ih =>
    have hpair := hdisj (strand_ne_strandSucc i)
    have h1 := Fin.canAdjFactorSwap_of_blockTriangular hr i hX hpair
    have hX' := Fin.blockTriangular_adjFactorSwap i hX
    have hdiag := Fin.adjFactorSwap_diag_of_blockTriangular hr i hX hpair
    have hdisj' : _root_.Pairwise fun j k ↦ ∀ a b,
        adjFactorSwap i X j a a ≠ adjFactorSwap i X k b b := fun j k hjk a b ↦ by
      rw [hdiag j a, hdiag k b]; exact hdisj ((transposition i).injective.ne hjk) a b
    obtain ⟨hcan, hd⟩ := ih hX' hdisj'
    refine ⟨(canWordFactorSwap_cons i ω X).mpr ⟨h1, hcan⟩, fun k a ↦ ?_⟩
    rw [wordFactorSwap_cons, hd k a, hdiag]
    simp [permCoxeterSystem_wordProd, Equiv.Perm.mul_apply]

/-- For an injective ranking `r`, any word of adjacent swaps is admissible on a
`BlockTriangular r` tuple with pairwise disjoint diagonals. -/
theorem canWordFactorSwap_of_blockTriangular (hr : Function.Injective r) (ω : List (Fin (d - 1)))
    (hX : ∀ k, (X k).BlockTriangular r)
    (hdisj : _root_.Pairwise fun i j ↦ ∀ a b, X i a a ≠ X j b b) : CanWordFactorSwap ω X :=
  (wordFactorSwap_blockTriangular_spec hr ω hX hdisj).1
/-- A word of adjacent swaps preserves block triangularity. -/
theorem blockTriangular_wordFactorSwap (ω : List (Fin (d - 1)))
    (hX : ∀ k, (X k).BlockTriangular r) (k : Fin d) : (wordFactorSwap ω X k).BlockTriangular r := by
  induction ω generalizing X with
  | nil => simpa only [wordFactorSwap_nil] using hX k
  | cons i ω ih =>
    rw [wordFactorSwap_cons]
    exact ih (Fin.blockTriangular_adjFactorSwap i hX)
/-- For an injective ranking and block triangular factors with pairwise disjoint diagonals,
a word of adjacent swaps permutes the diagonals by `(permCoxeterSystem d).wordProd ω`. -/
theorem wordFactorSwap_diag_of_blockTriangular (hr : Function.Injective r) (ω : List (Fin (d - 1)))
    (hX : ∀ k, (X k).BlockTriangular r)
    (hdisj : _root_.Pairwise fun i j ↦ ∀ a b, X i a a ≠ X j b b) (k : Fin d) (a : n) :
    wordFactorSwap ω X k a a = X ((permCoxeterSystem d).wordProd ω k) a a :=
  (wordFactorSwap_blockTriangular_spec hr ω hX hdisj).2 k a

end List

namespace Equiv.Perm
variable {K n α : Type*} [Field K] [Fintype n] [DecidableEq n] [LinearOrder α] {d : ℕ}
variable {r : n → α} {X : Fin d → Matrix n n K}

/-- For an injective ranking `r`, every permutation reorder is admissible on a
`BlockTriangular r` tuple with pairwise disjoint diagonals. -/
theorem canReorder_of_blockTriangular (hr : Function.Injective r) (σ : Equiv.Perm (Fin d))
    (hX : ∀ k, (X k).BlockTriangular r)
    (hdisj : _root_.Pairwise fun i j ↦ ∀ a b, X i a a ≠ X j b b) : CanReorder σ X :=
  (canReorder_iff σ X).mpr (List.canWordFactorSwap_of_blockTriangular hr _ hX hdisj)
/-- Reordering factors by a permutation preserves block triangularity. -/
theorem blockTriangular_factorReorder (σ : Equiv.Perm (Fin d))
    (hX : ∀ k, (X k).BlockTriangular r) (k : Fin d) :
    (factorReorder σ X k).BlockTriangular r := by
  rw [factorReorder_def]
  exact List.blockTriangular_wordFactorSwap _ hX k
/-- For an injective ranking and block triangular factors with pairwise disjoint diagonals,
`factorReorder σ` permutes the diagonals by `σ`. -/
theorem factorReorder_diag_of_blockTriangular (hr : Function.Injective r) (σ : Equiv.Perm (Fin d))
    (hX : ∀ k, (X k).BlockTriangular r)
    (hdisj : _root_.Pairwise fun i j ↦ ∀ a b, X i a a ≠ X j b b) (k : Fin d) (a : n) :
    factorReorder σ X k a a = X (σ k) a a := by
  rw [factorReorder_def]
  simpa only [CoxeterSystem.wordProd_reducedWord] using
    List.wordFactorSwap_diag_of_blockTriangular hr ((permCoxeterSystem d).reducedWord σ)
      hX hdisj k a

end Equiv.Perm
