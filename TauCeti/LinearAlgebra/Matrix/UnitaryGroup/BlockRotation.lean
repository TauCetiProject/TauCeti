/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Block rotations of a unitary matrix

Let `1 + b` be a unitary matrix over a star algebra. For self-adjoint scalars `s` and `c` with
`s² + c² = 1`, the block matrix `[[1 + s² b, -sc b⋆], [sc b, 1 + s² b⋆]]` is unitary
(`Matrix.fromBlocks_rotation_mem_unitary`). For `s = sin θ` and `c = cos θ` these matrices lead from
`1` at `θ = 0` to `diag(1 + b, 1 + b⋆)` at `θ = π/2`.

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*, London
  Mathematical Society Student Texts 49, Cambridge University Press (2000), Section 9.1.
-/

public section

namespace Matrix

/-- **Rotation of a unitary.** Let `1 + b` be a unitary matrix, and let `s` and `c` be self-adjoint
scalars with `s² + c² = 1`. Then the block matrix `[[1 + s² b, -sc b⋆], [sc b, 1 + s² b⋆]]` is
unitary. It is `1` for `s = 0`, and `diag(1 + b, 1 + b⋆)` for `s = 1` and `c = 0`. -/
theorem fromBlocks_rotation_mem_unitary {𝕜 R n : Type*} [CommRing 𝕜] [StarRing 𝕜] [Ring R]
    [StarRing R] [Algebra 𝕜 R] [StarModule 𝕜 R] [Fintype n] [DecidableEq n] {s c : 𝕜}
    (hs : IsSelfAdjoint s) (hc : IsSelfAdjoint c) (h : s ^ 2 + c ^ 2 = 1) {b : Matrix n n R}
    (hb : 1 + b ∈ unitary (Matrix n n R)) :
    fromBlocks (1 + s ^ 2 • b) (-((s * c) • star b)) ((s * c) • b) (1 + s ^ 2 • star b) ∈
      unitary (Matrix (n ⊕ n) (n ⊕ n) R) := by
  obtain ⟨h2, h3⟩ := Unitary.mem_iff.1 hb
  simp only [star_eq_conjTranspose, conjTranspose_add, conjTranspose_one, add_mul, mul_add,
    one_mul, mul_one] at h2 h3
  -- Unitarity of `1 + b` says that `b + b⋆ + b b⋆ = 0` and that `b` is normal.
  have h2' : b + bᴴ + bᴴ * b = 0 := by rw [← sub_eq_zero.2 h2]; abel
  have h3' : b + bᴴ + b * bᴴ = 0 := by rw [← sub_eq_zero.2 h3]; abel
  have h4 : bᴴ * b = b * bᴴ := add_left_cancel (h2'.trans h3'.symm)
  rw [Unitary.mem_iff]
  constructor <;>
    rw [star_eq_conjTranspose (fromBlocks _ _ _ _), fromBlocks_conjTranspose, fromBlocks_multiply,
      ← fromBlocks_one] <;>
    congr 1 <;>
    simp only [star_eq_conjTranspose, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      conjTranspose_neg, conjTranspose_conjTranspose, star_pow, star_mul', hs.star_eq, hc.star_eq,
      add_mul, mul_add, neg_mul, mul_neg, one_mul, mul_one, h4, smul_mul_assoc, mul_smul_comm,
      smul_smul] <;>
    -- The off-diagonal blocks cancel; the diagonal ones use unitarity and `s² + c² = 1`.
    first
    | module
    | linear_combination (norm := module) s ^ 2 • h3' + h • (s ^ 2 • (b * bᴴ))

end Matrix
