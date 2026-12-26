/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.InformationTheory.Hamming

/-!
# The `ℓ¹` and Hamming distances on binary vectors

Each differing coordinate contributes one to the `ℓ¹` distance between two binary vectors, so
this distance is their Hamming distance, and scaling both vectors by `t` multiplies it by `|t|`.
The squared Euclidean distance satisfies the analogous identity
`TauCeti.norm_smul_toLp_sub_sq_eq_mul_hammingDist_of_binary`.
-/

public section

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The `ℓ¹` norm of a multiple `t • (x - y)` of the difference of two binary vectors is `|t|`
times their Hamming distance. -/
theorem norm_toLp_one_smul_sub_eq_mul_hammingDist_of_binary {x y : ι → ℝ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) (hy : ∀ i, y i = 0 ∨ y i = 1) (t : ℝ) :
    ‖WithLp.toLp 1 (t • (x - y))‖ = |t| * (hammingDist x y : ℝ) := by
  rw [PiLp.norm_eq_of_L1, hammingDist, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hx i with h | h <;> rcases hy i with h' | h' <;> simp [h, h']

end TauCeti
