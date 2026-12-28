/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Enumerative.MagicSquare

/-!
# Regression examples: small magic squares

The numbers `H_3(r)` and `S_3(r)` of magic squares, and of symmetric magic squares, of size `3` for
line sums `1` and `2`, and the numbers of magic squares of size `2` with positive entries for line
sums `1` and `2`. The values `H_3(2)` and `S_3(2)` are computed by listing the matrices. The values
`H_3(1)` and `S_3(1)` come from `H_n(1) = n!` and from counting the permutations that are their own
inverse.
-/

open Finset TauCeti

-- `H_3(1) = 6`, the permutation matrices.
example : magicCount 3 1 = 6 := by
  rw [magicCount_one_right]
  decide

-- `H_3(2) = 21`.
example : magicCount 3 2 = 21 := by
  rw [← card_marginMatrices_const (Fintype.card_fin 3) (Fintype.card_fin 3), marginMatrices_def]
  decide +kernel

-- `S_3(1) = 4`, the identity and the three transpositions.
example : symmetricMagicCount 3 1 = 4 := by
  rw [symmetricMagicCount_one_right]
  decide

-- `S_3(2) = 11`.
example : symmetricMagicCount 3 2 = 11 := by
  rw [← card_filter_isSymm_marginMatrices_const (Fintype.card_fin 3), marginMatrices_def]
  decide +kernel

-- With line sum `2`, only the all-ones matrix of size `2` has positive entries.
example : positiveMagicCount 2 2 = 1 := by simp [positiveMagicCount_eq]

-- With line sum `1`, no matrix of size `2` has positive entries.
example : positiveMagicCount 2 1 = 0 := by simp [positiveMagicCount_eq]
