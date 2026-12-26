/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Matrix.Hermitian.FiniteField
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Embedding counts of hermitian lines over the field with four elements

Let `F` be a field with four elements and involution `star x = x ^ 2`. The unit line embeds in the
unit hermitian spaces of dimensions `1`, `2` and `3` in `3`, `6` and `36` ways. The zero line does
not embed in the unit line, which has no nonzero isotropic vector, and embeds in the unit plane
in `9` ways: three isotropic lines with three generators each.
-/

open Matrix

variable {F : Type*} [Field F] [StarRing F]

/-- The unit line has three embeddings into itself, the elements of norm one. -/
example (hF : Nat.card F = 2 ^ 2) (hstar : ∀ x : F, star x = x ^ 2) :
    hermitianEmbeddingCount (1 : Matrix (Fin 1) (Fin 1) F) (1 : Matrix (Fin 1) (Fin 1) F) = 3 := by
  have h := hermitianEmbeddingCount_of_star_eq_pow (G := (1 : Matrix (Fin 1) (Fin 1) F))
    hF hstar isHermitian_one (by simp) (B := (1 : Matrix (Fin 1) (Fin 1) F)) isHermitian_one
  rw [finrank_ker_mulVecLin, rank_one] at h
  norm_num [Finset.prod_range_succ, _root_.zpow_neg] at h
  exact_mod_cast h

/-- The unit line has six embeddings into the unit plane. -/
example (hF : Nat.card F = 2 ^ 2) (hstar : ∀ x : F, star x = x ^ 2) :
    hermitianEmbeddingCount (1 : Matrix (Fin 2) (Fin 2) F) (1 : Matrix (Fin 1) (Fin 1) F) = 6 := by
  have h := hermitianEmbeddingCount_of_star_eq_pow (G := (1 : Matrix (Fin 2) (Fin 2) F))
    hF hstar isHermitian_one (by simp) (B := (1 : Matrix (Fin 1) (Fin 1) F)) isHermitian_one
  rw [finrank_ker_mulVecLin, rank_one] at h
  norm_num [Finset.prod_range_succ, _root_.zpow_neg] at h
  exact_mod_cast h

/-- The unit line has 36 embeddings into the unit space of dimension three. -/
example (hF : Nat.card F = 2 ^ 2) (hstar : ∀ x : F, star x = x ^ 2) :
    hermitianEmbeddingCount (1 : Matrix (Fin 3) (Fin 3) F) (1 : Matrix (Fin 1) (Fin 1) F) = 36 := by
  have h := hermitianEmbeddingCount_of_star_eq_pow (G := (1 : Matrix (Fin 3) (Fin 3) F))
    hF hstar isHermitian_one (by simp) (B := (1 : Matrix (Fin 1) (Fin 1) F)) isHermitian_one
  rw [finrank_ker_mulVecLin, rank_one] at h
  norm_num [Finset.prod_range_succ, _root_.zpow_neg] at h
  exact_mod_cast h

/-- The zero line has no embedding into the unit line. -/
example (hF : Nat.card F = 2 ^ 2) (hstar : ∀ x : F, star x = x ^ 2) :
    hermitianEmbeddingCount (1 : Matrix (Fin 1) (Fin 1) F) (0 : Matrix (Fin 1) (Fin 1) F) = 0 := by
  have h := hermitianEmbeddingCount_of_star_eq_pow (G := (1 : Matrix (Fin 1) (Fin 1) F))
    hF hstar isHermitian_one (by simp) (B := (0 : Matrix (Fin 1) (Fin 1) F)) isHermitian_zero
  rw [finrank_ker_mulVecLin, rank_zero] at h
  norm_num [Finset.prod_range_succ, _root_.zpow_neg] at h
  exact_mod_cast h

/-- The zero line has nine embeddings into the unit plane. -/
example (hF : Nat.card F = 2 ^ 2) (hstar : ∀ x : F, star x = x ^ 2) :
    hermitianEmbeddingCount (1 : Matrix (Fin 2) (Fin 2) F) (0 : Matrix (Fin 1) (Fin 1) F) = 9 := by
  have h := hermitianEmbeddingCount_of_star_eq_pow (G := (1 : Matrix (Fin 2) (Fin 2) F))
    hF hstar isHermitian_one (by simp) (B := (0 : Matrix (Fin 1) (Fin 1) F)) isHermitian_zero
  rw [finrank_ker_mulVecLin, rank_zero] at h
  norm_num [Finset.prod_range_succ, _root_.zpow_neg] at h
  exact_mod_cast h
