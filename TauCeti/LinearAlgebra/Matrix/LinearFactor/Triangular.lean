/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.LinearFactor.Reorder
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Triangular linear matrix factors and factor reordering

For an injective ranking `r : n → α` into a linear order `α`, the Sylvester operator
`M ↦ Y * M - M * X` preserves `BlockTriangular r` matrices when `X` and `Y` are
`BlockTriangular r`. Consequently, when their diagonals are disjoint, their characteristic
polynomials are coprime, `sylvesterSol Y X` is `BlockTriangular r` with diagonal entries
`(Y i i - X i i)⁻¹`, `Matrix.CanSwap X Y` holds, and `Matrix.factorSwap X Y` preserves
`BlockTriangular r` while swapping the diagonals.

By induction, tuples of `BlockTriangular r` matrices with pairwise disjoint diagonals lie in
`Fin.CanAdjFactorSwap`, `List.CanWordFactorSwap`, and `Equiv.Perm.CanReorder`, and each
operation preserves `BlockTriangular r` and permutes the diagonals accordingly.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), §4(c) and Proposition 4.8.
-/

public section

open Polynomial Matrix TauCeti.BraidGroup TauCeti Fin List

namespace Matrix

section BlockTriangularSwap
variable {K n α : Type*} [Field K] [Fintype n] [DecidableEq n] [LinearOrder α]
variable {r : n → α} {X Y : Matrix n n K}

private theorem charpoly_eq_prod_of_blockTriangular (hr : Function.Injective r)
    (hX : X.BlockTriangular r) : X.charpoly = ∏ i : n, (Polynomial.X - Polynomial.C (X i i)) := by
  have hcm : X.charmatrix.BlockTriangular r := fun i j hij ↦ by
    have hne : i ≠ j := fun h ↦ hij.ne (congrArg r h).symm
    simp [charmatrix_apply_ne _ _ _ hne, hX hij]
  rw [charpoly, hcm.det_eq_prod_diag hr]; simp [charmatrix_apply_eq]

private theorem isCoprime_charpoly_of_blockTriangular (hr : Function.Injective r)
    (hX : X.BlockTriangular r) (hY : Y.BlockTriangular r) (hdisj : ∀ i j, X i i ≠ Y j j) :
    IsCoprime X.charpoly Y.charpoly := by
  rw [charpoly_eq_prod_of_blockTriangular hr hX, charpoly_eq_prod_of_blockTriangular hr hY]
  exact IsCoprime.prod_left fun i _ ↦ IsCoprime.prod_right fun j _ ↦
    isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hdisj i j)))

/-- `BlockTriangular r` matrices with disjoint diagonals have `BlockTriangular r` Sylvester
solution `sylvesterSol Y X`. -/
theorem blockTriangular_sylvesterSol (hr : Function.Injective r)
    (hX : X.BlockTriangular r) (hY : Y.BlockTriangular r) (hdisj : ∀ i j, X i i ≠ Y j j) :
    (sylvesterSol Y X).BlockTriangular r := by
  have hdet : sylvesterDet Y X ≠ 0 := (isUnit_sylvesterDet_of_isCoprime
    (isCoprime_charpoly_of_blockTriangular hr hX hY hdisj)).ne_zero
  let U : Submodule K (Matrix n n K) :=
    { carrier := {M | M.BlockTriangular r}, add_mem' := fun ha hb ↦ ha.add hb
      zero_mem' := BlockTriangular.zero, smul_mem' := fun c _ ha ↦ ha.smul c }
  have hmaps : ∀ M ∈ U, sylvesterMap Y X M ∈ U := fun M hM ↦ by
    rw [sylvesterMap_apply]; exact (hY.mul hM).sub (hM.mul hX)
  have hunit := (isUnit_sylvesterDet_iff_isUnit_mulLeft_sub_mulRight Y X).mp
    (isUnit_iff_ne_zero.mpr hdet)
  rw [← sylvesterMap_eq_mulLeft_sub_mulRight] at hunit
  have hinj : Function.Injective ((sylvesterMap Y X).restrict hmaps) := fun a b hab ↦ Subtype.ext <|
    ((Module.End.isUnit_iff _).mp hunit).1 (congrArg Subtype.val hab)
  obtain ⟨⟨M, hM⟩, hMf⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨1, blockTriangular_one⟩
  exact (eq_sylvesterSol_of_mul_sub_mul_eq hdet
    (by simpa [sylvesterMap_apply] using congrArg Subtype.val hMf)) ▸ hM

/-- For `BlockTriangular r` matrices with disjoint diagonals, the diagonal entries of
`sylvesterSol Y X` are `(Y i i - X i i)⁻¹`. -/
theorem sylvesterSol_diag_of_blockTriangular (hr : Function.Injective r)
    (hX : X.BlockTriangular r) (hY : Y.BlockTriangular r) (hdisj : ∀ i j, X i i ≠ Y j j) (i : n) :
    sylvesterSol Y X i i = (Y i i - X i i)⁻¹ := by
  have hdet : sylvesterDet Y X ≠ 0 := (isUnit_sylvesterDet_of_isCoprime
    (isCoprime_charpoly_of_blockTriangular hr hX hY hdisj)).ne_zero
  have hΛ := blockTriangular_sylvesterSol hr hX hY hdisj
  have heq := congrFun (congrFun (sylvesterSol_spec hdet) i) i
  have h1 : (Y * sylvesterSol Y X) i i = Y i i * sylvesterSol Y X i i :=
    congrFun (BlockTriangular.diag_mul hr hY hΛ) i
  have h2 : (sylvesterSol Y X * X) i i = sylvesterSol Y X i i * X i i :=
    congrFun (BlockTriangular.diag_mul hr hΛ hX) i
  rw [Matrix.sub_apply, h1, h2, one_apply_eq] at heq
  exact eq_inv_of_mul_eq_one_right (by linear_combination heq)

/-- Two `BlockTriangular r` matrices with disjoint diagonals lie in `CanSwap`. -/
theorem canSwap_of_blockTriangular (hr : Function.Injective r)
    (hX : X.BlockTriangular r) (hY : Y.BlockTriangular r) (hdisj : ∀ i j, X i i ≠ Y j j) :
    CanSwap X Y := by
  have hdet : sylvesterDet Y X ≠ 0 := (isUnit_sylvesterDet_of_isCoprime
    (isCoprime_charpoly_of_blockTriangular hr hX hY hdisj)).ne_zero
  refine (canSwap_iff_det_sylvesterSol_ne_zero X Y).mpr ⟨hdet, ?_⟩
  rw [(blockTriangular_sylvesterSol hr hX hY hdisj).det_eq_prod_diag hr, Finset.prod_ne_zero_iff]
  intro i _; rw [sylvesterSol_diag_of_blockTriangular hr hX hY hdisj i]
  exact inv_ne_zero (sub_ne_zero.mpr (hdisj i i).symm)

/-- `factorSwap` preserves `BlockTriangular r` on the first output. -/
theorem blockTriangular_factorSwap_fst (hr : Function.Injective r)
    (hX : X.BlockTriangular r) (hY : Y.BlockTriangular r) (hdisj : ∀ i j, X i i ≠ Y j j) :
    (factorSwap X Y).1.BlockTriangular r := by
  let _ := invertibleOfIsUnitDet (sylvesterSol Y X) (isUnit_iff_ne_zero.mpr
    (canSwap_of_blockTriangular hr hX hY hdisj).det_sylvesterSol_ne_zero)
  rw [factorSwap_fst]; exact hX.add (blockTriangular_inv_of_blockTriangular
    (blockTriangular_sylvesterSol hr hX hY hdisj))

/-- `factorSwap` preserves `BlockTriangular r` on the second output. -/
theorem blockTriangular_factorSwap_snd (hr : Function.Injective r)
    (hX : X.BlockTriangular r) (hY : Y.BlockTriangular r) (hdisj : ∀ i j, X i i ≠ Y j j) :
    (factorSwap X Y).2.BlockTriangular r := by
  let _ := invertibleOfIsUnitDet (sylvesterSol Y X) (isUnit_iff_ne_zero.mpr
    (canSwap_of_blockTriangular hr hX hY hdisj).det_sylvesterSol_ne_zero)
  rw [factorSwap_snd]; exact hY.sub (blockTriangular_inv_of_blockTriangular
    (blockTriangular_sylvesterSol hr hX hY hdisj))

/-- On `BlockTriangular r` matrices with disjoint diagonals, `(factorSwap X Y).1` has the diagonal
of `Y`. -/
theorem factorSwap_fst_diag_of_blockTriangular (hr : Function.Injective r)
    (hX : X.BlockTriangular r) (hY : Y.BlockTriangular r) (hdisj : ∀ i j, X i i ≠ Y j j) (i : n) :
    (factorSwap X Y).1 i i = Y i i := by
  have hcan := canSwap_of_blockTriangular hr hX hY hdisj
  have hΛ := blockTriangular_sylvesterSol hr hX hY hdisj
  have hinv := congrFun (hΛ.diag_inv_mul_diag hr
    (isUnit_iff_ne_zero.mpr hcan.det_sylvesterSol_ne_zero)) i
  simp only [Pi.mul_apply, diag_apply, Pi.one_apply,
    sylvesterSol_diag_of_blockTriangular hr hX hY hdisj i] at hinv
  have hne : Y i i - X i i ≠ 0 := sub_ne_zero.mpr (hdisj i i).symm
  have hinv' : (sylvesterSol Y X)⁻¹ i i = Y i i - X i i := calc
    (sylvesterSol Y X)⁻¹ i i = ((sylvesterSol Y X)⁻¹ i i * (Y i i - X i i)⁻¹) *
        (Y i i - X i i) := by rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    _ = Y i i - X i i := by rw [hinv, one_mul]
  rw [factorSwap_fst, Matrix.add_apply, hinv', add_sub_cancel]

/-- On `BlockTriangular r` matrices with disjoint diagonals, `(factorSwap X Y).2` has the diagonal
of `X`. -/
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

/-- Adjacent swap domain holds for `BlockTriangular r` tuples with disjoint adjacent diagonals. -/
theorem canAdjFactorSwap_of_blockTriangular (hr : Function.Injective r) (i : Fin (d - 1))
    (hX : ∀ k, (X k).BlockTriangular r) (hdisj : ∀ a b, X (strand i) a a ≠ X (strandSucc i) b b) :
    CanAdjFactorSwap i X :=
  (canAdjFactorSwap_iff i X).mpr (Matrix.canSwap_of_blockTriangular hr (hX _) (hX _) hdisj)
/-- Adjacent swap preserves `BlockTriangular r`. -/
theorem blockTriangular_adjFactorSwap (hr : Function.Injective r) (i : Fin (d - 1))
    (hX : ∀ k, (X k).BlockTriangular r) (hdisj : ∀ a b, X (strand i) a a ≠ X (strandSucc i) b b)
    (k : Fin d) : (adjFactorSwap i X k).BlockTriangular r := by
  by_cases h1 : k = strand i
  · subst h1; rw [adjFactorSwap_strand]
    exact Matrix.blockTriangular_factorSwap_fst hr (hX _) (hX _) hdisj
  · by_cases h2 : k = strandSucc i
    · subst h2; rw [adjFactorSwap_strandSucc]
      exact Matrix.blockTriangular_factorSwap_snd hr (hX _) (hX _) hdisj
    · rw [adjFactorSwap_of_ne i X h1 h2]; exact hX k
/-- Adjacent swap permutes the diagonal entries by `transposition i`. -/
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
    CanWordFactorSwap ω X ∧ (∀ k, (wordFactorSwap ω X k).BlockTriangular r) ∧
      (∀ k a, wordFactorSwap ω X k a a = X ((permCoxeterSystem d).wordProd ω k) a a) := by
  induction ω generalizing X with
  | nil => exact ⟨by simp, by simpa using hX, fun k a ↦ by simp⟩
  | cons i ω ih =>
    have hpair := hdisj (strand_ne_strandSucc i)
    have h1 := Fin.canAdjFactorSwap_of_blockTriangular hr i hX hpair
    have hX' := Fin.blockTriangular_adjFactorSwap hr i hX hpair
    have hdiag := Fin.adjFactorSwap_diag_of_blockTriangular hr i hX hpair
    have hdisj' : _root_.Pairwise fun j k ↦ ∀ a b,
        adjFactorSwap i X j a a ≠ adjFactorSwap i X k b b := fun j k hjk a b ↦ by
      rw [hdiag j a, hdiag k b]; exact hdisj ((transposition i).injective.ne hjk) a b
    obtain ⟨hcan, hbt, hd⟩ := ih hX' hdisj'
    refine ⟨(canWordFactorSwap_cons i ω X).mpr ⟨h1, hcan⟩,
      fun k ↦ by simpa only [wordFactorSwap_cons] using hbt k, fun k a ↦ ?_⟩
    rw [wordFactorSwap_cons, hd k a, hdiag]
    simp [permCoxeterSystem_wordProd, Equiv.Perm.mul_apply]

/-- Any word of adjacent swaps applies validly to a `BlockTriangular r` tuple with pairwise
disjoint diagonals. -/
theorem canWordFactorSwap_of_blockTriangular (hr : Function.Injective r) (ω : List (Fin (d - 1)))
    (hX : ∀ k, (X k).BlockTriangular r)
    (hdisj : _root_.Pairwise fun i j ↦ ∀ a b, X i a a ≠ X j b b) : CanWordFactorSwap ω X :=
  (wordFactorSwap_blockTriangular_spec hr ω hX hdisj).1
/-- Any word of adjacent swaps preserves `BlockTriangular r`. -/
theorem blockTriangular_wordFactorSwap (hr : Function.Injective r) (ω : List (Fin (d - 1)))
    (hX : ∀ k, (X k).BlockTriangular r)
    (hdisj : _root_.Pairwise fun i j ↦ ∀ a b, X i a a ≠ X j b b) (k : Fin d) :
    (wordFactorSwap ω X k).BlockTriangular r :=
  (wordFactorSwap_blockTriangular_spec hr ω hX hdisj).2.1 k
/-- Any word of adjacent swaps permutes diagonal entries by `(permCoxeterSystem d).wordProd ω`. -/
theorem wordFactorSwap_diag_of_blockTriangular (hr : Function.Injective r) (ω : List (Fin (d - 1)))
    (hX : ∀ k, (X k).BlockTriangular r)
    (hdisj : _root_.Pairwise fun i j ↦ ∀ a b, X i a a ≠ X j b b) (k : Fin d) (a : n) :
    wordFactorSwap ω X k a a = X ((permCoxeterSystem d).wordProd ω k) a a :=
  (wordFactorSwap_blockTriangular_spec hr ω hX hdisj).2.2 k a

end List

namespace Equiv.Perm
variable {K n α : Type*} [Field K] [Fintype n] [DecidableEq n] [LinearOrder α] {d : ℕ}
variable {r : n → α} {X : Fin d → Matrix n n K}

/-- Every permutation applies validly to a `BlockTriangular r` tuple with pairwise disjoint
diagonals. -/
theorem canReorder_of_blockTriangular (hr : Function.Injective r) (σ : Equiv.Perm (Fin d))
    (hX : ∀ k, (X k).BlockTriangular r)
    (hdisj : _root_.Pairwise fun i j ↦ ∀ a b, X i a a ≠ X j b b) : CanReorder σ X :=
  (canReorder_iff σ X).mpr (List.canWordFactorSwap_of_blockTriangular hr _ hX hdisj)
/-- `factorReorder σ` preserves `BlockTriangular r`. -/
theorem blockTriangular_factorReorder (hr : Function.Injective r) (σ : Equiv.Perm (Fin d))
    (hX : ∀ k, (X k).BlockTriangular r)
    (hdisj : _root_.Pairwise fun i j ↦ ∀ a b, X i a a ≠ X j b b) (k : Fin d) :
    (factorReorder σ X k).BlockTriangular r := by
  rw [factorReorder_def]; exact List.blockTriangular_wordFactorSwap hr _ hX hdisj k
/-- `factorReorder σ` permutes the diagonal entries by `σ`. -/
theorem factorReorder_diag_of_blockTriangular (hr : Function.Injective r) (σ : Equiv.Perm (Fin d))
    (hX : ∀ k, (X k).BlockTriangular r)
    (hdisj : _root_.Pairwise fun i j ↦ ∀ a b, X i a a ≠ X j b b) (k : Fin d) (a : n) :
    factorReorder σ X k a a = X (σ k) a a := by
  rw [factorReorder_def]
  simpa only [CoxeterSystem.wordProd_reducedWord] using
    List.wordFactorSwap_diag_of_blockTriangular hr ((permCoxeterSystem d).reducedWord σ)
      hX hdisj k a

end Equiv.Perm
