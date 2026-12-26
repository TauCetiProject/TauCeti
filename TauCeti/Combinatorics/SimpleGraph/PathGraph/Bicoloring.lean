/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.ColoringSignGap
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum

/-!
# The bicolouring of the path graph

For odd `n` the middle sine vector `pathSinVec n ((n + 1) / 2)` lies in the kernel of `A(Pₙ)` and
is negated by the sign matrix `S` of Mathlib's bicolouring `pathGraph.bicoloring n`, so it is an
eigenvector of `a • S - b • A(Pₙ)` with eigenvalue `-a`.
Hence the bound `|a| ≤ |E|` of `SimpleGraph.abs_le_abs_of_coloringSign_sub_adjMatrix_mulVec` is
attained for odd `n`.

## Main results

* `TauCeti.exists_coloringSign_sub_adjMatrix_pathGraph_mulVec_eq_smul`: for odd `n`, `-a` is an
  eigenvalue of `a • S - b • A(Pₙ)`.
-/

public section

open Matrix Real SimpleGraph

namespace TauCeti

variable {n : ℕ}

/-- The Mathlib bicolouring of the path graph `Pₙ` takes the value `decide (x % 2 = 0)`. -/
theorem pathGraph_bicoloring_apply (n : ℕ) (x : Fin n) :
    pathGraph.bicoloring n x = decide ((x : ℕ) % 2 = 0) :=
  rfl

/-- For odd `n`, the middle index `(n + 1) / 2` satisfies
`x * ((n + 1) / 2) / (n + 1) = x / 2`. -/
theorem mul_div_two_div_succ_of_odd (x : ℝ) (hn : Odd n) :
    x * ((n + 1) / 2 : ℕ) / ((n : ℝ) + 1) = x / 2 := by
  have h : (2 * ((n + 1) / 2 : ℕ) : ℝ) = n + 1 := mod_cast Nat.two_mul_div_two_of_even hn.add_one
  have hk : (((n + 1) / 2 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.div_pos (by have := hn.pos; omega) two_pos).ne'
  rw [← h]
  field_simp

/-- For odd `n` the middle sine vector lies in the kernel of `A(Pₙ)`. -/
theorem adjMatrix_pathGraph_mulVec_pathSinVec_half (hn : Odd n) :
    (pathGraph n).adjMatrix ℝ *ᵥ pathSinVec n ((n + 1) / 2) = 0 := by
  rw [adjMatrix_pathGraph_mulVec_pathSinVec, mul_div_two_div_succ_of_odd π hn,
    cos_pi_div_two, mul_zero, zero_smul]

/-- For odd `n` the middle sine vector is an eigenvector of the sign matrix of the bicolouring
with eigenvalue `-1`: it lives on the even sites, where the bicolouring is `true`. -/
theorem coloringSign_pathGraph_bicoloring_mulVec_pathSinVec_half (hn : Odd n) :
    coloringSign ℝ (pathGraph.bicoloring n) *ᵥ pathSinVec n ((n + 1) / 2) =
      -pathSinVec n ((n + 1) / 2) := by
  ext x
  rw [coloringSign_mulVec, Pi.neg_apply, pathSinVec_apply, mul_div_two_div_succ_of_odd π hn,
    pathGraph_bicoloring_apply]
  rcases Nat.even_or_odd (x : ℕ) with he | ho
  · simp [Nat.even_iff.mp he]
  · have h : (2 * (((x : ℕ) + 1) / 2 : ℕ) : ℝ) = (x : ℕ) + 1 :=
      mod_cast Nat.two_mul_div_two_of_even ho.add_one
    rw [← h, show π / 2 * (2 * ((((x : ℕ) + 1) / 2 : ℕ) : ℝ)) =
      ((((x : ℕ) + 1) / 2 : ℕ) : ℝ) * π by ring, sin_nat_mul_pi]
    simp

/-- For odd `n`, `-a` is an eigenvalue of `a • S - b • A(Pₙ)`, with eigenvector the middle sine
vector, so the bound `|a| ≤ |E|` is attained. -/
theorem exists_coloringSign_sub_adjMatrix_pathGraph_mulVec_eq_smul (hn : Odd n) (a b : ℝ) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧
      (a • coloringSign ℝ (pathGraph.bicoloring n) - b • (pathGraph n).adjMatrix ℝ) *ᵥ v =
        (-a) • v :=
  ⟨pathSinVec n ((n + 1) / 2), pathSinVec_ne_zero (by obtain ⟨k, rfl⟩ := hn; omega)
    (by obtain ⟨k, rfl⟩ := hn; omega), by
      rw [sub_mulVec, smul_mulVec, smul_mulVec,
        coloringSign_pathGraph_bicoloring_mulVec_pathSinVec_half hn,
        adjMatrix_pathGraph_mulVec_pathSinVec_half hn, smul_zero, sub_zero, smul_neg, neg_smul]⟩

end TauCeti
