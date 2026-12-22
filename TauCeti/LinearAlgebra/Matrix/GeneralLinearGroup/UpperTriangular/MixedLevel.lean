/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.LevelIndex
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ChineseRemainder

/-!
# Principal and block triangular conditions at coprime moduli

In a quotient by a product of coprime ideals, impose identity reduction at the first
ideal and a block upper triangular condition at the second. The Chinese remainder
theorem separates the two contributions to the index. For a chain of flags with one
initial block and repeated later blocks, the normalized index retains a fixed principal
factor and an inverse power of the size of the second quotient. The exponent counts the
entries between pairs of later blocks.

This is the finite-quotient calculation in `New.Data.exists_stdLevelIndex_lastLevel_eq`
in `New/Determinant/Chain/ChainNorms.lean` of [grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/ChainNorms.lean
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- For one initial block `N` and `m` later blocks `T`, let `L j` be the mixed-level index
at stage `j`, and `G j` the full general linear group order at that stage. The ratio
`L m * G 0 * (G 1)^m / G m` is the fixed principal rank-`N` order times the normalized
first-lift cost to the `m`th power, divided by `#(R / J)^(m.choose 2 * #T²)`. -/
theorem principalBlockTriangularGroup_index_ratio
    (N T : Type*) [Fintype N] [DecidableEq N] [Fintype T] [DecidableEq T]
    (m : ℕ) {I J : Ideal R} (hIJ : IsCoprime I J) [Finite (R ⧸ I)] [Finite (R ⧸ J)] :
    let G (j : ℕ) := (Nat.card (GL (N ⊕ Fin j × T) (R ⧸ I * J)) : ℚ)
    let L (j : ℕ) :=
      (((blockTriangularGroup (R ⧸ J) (Sum.elim (fun _ ↦ 0) (·.1.succ) :
        N ⊕ Fin j × T → Fin (j + 1))).comapWithPrincipalLevel I).index : ℚ)
    L m * Nat.card (GL N (R ⧸ I * J)) * G 1 ^ m / G m =
      Nat.card (GL N (R ⧸ I)) * (L 1 * Nat.card (GL N (R ⧸ J))) ^ m /
        (Nat.card (R ⧸ J) : ℚ) ^ (m.choose 2 * Nat.card T ^ 2) := by
  intro G L
  let A (j : ℕ) := (Nat.card (GL (N ⊕ Fin j × T) (R ⧸ I)) : ℚ)
  let B (j : ℕ) := (Nat.card (GL (N ⊕ Fin j × T) (R ⧸ J)) : ℚ)
  let K (j : ℕ) := ((blockTriangularGroup (R ⧸ J)
    (Sum.elim (fun _ ↦ 0) (·.1.succ) : N ⊕ Fin j × T → Fin (j + 1))).index : ℚ)
  have hG (j : ℕ) : G j = A j * B j := by
    rw [← Nat.cast_mul, ← natCard_quotient_mul _ hIJ]
  have hL (j : ℕ) : L j = A j * K j := by
    simp only [L, A, K, Subgroup.index_comapWithPrincipalLevel _ hIJ, Nat.cast_mul]
  have h₀ : (Nat.card (GL N (R ⧸ I * J)) : ℚ) =
      Nat.card (GL N (R ⧸ I)) * Nat.card (GL N (R ⧸ J)) := by
    rw [natCard_quotient_mul N hIJ, Nat.cast_mul]
  have ha : A m ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hB : B m ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hlocal := blockTriangularGroup_index_ratio N T m (R ⧸ J)
  dsimp only at hlocal
  rw [hL m, h₀, hG 1, hG m, hL 1, mul_pow, mul_pow]
  calc
    _ = (Nat.card (GL N (R ⧸ I)) : ℚ) * A 1 ^ m *
        (K m * Nat.card (GL N (R ⧸ J)) * B 1 ^ m / B m) := by field_simp
    _ = _ := by rw [hlocal]; ring

end TauCeti
