/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The commutator map of a Hermitian matrix is diagonalizable

For a square matrix `X` over `𝕜 = ℝ` or `ℂ`, the commutator map `ad X : Y ↦ X * Y - Y * X`
is the linear map `LinearMap.mulLeft 𝕜 X - LinearMap.mulRight 𝕜 X` on the matrices. When `X` is
Hermitian (symmetric when `𝕜 = ℝ`), `ad X` is symmetric for the Frobenius inner product
`⟪A, B⟫ = trace (Aᴴ * B)`, since `⟪X * A, B⟫ = ⟪A, X * B⟫` and `⟪A * X, B⟫ = ⟪A, B * X⟫`
(`Matrix.IsHermitian.isSymmetric_mulLeft_sub_mulRight`). By the spectral theorem its eigenspaces
then span all matrices (`Matrix.IsHermitian.iSup_eigenspace_mulLeft_sub_mulRight_eq_top`): `ad X`
is diagonalizable on the whole matrix algebra.

For a real symmetric `X` in the Lie algebra of a closed matrix group stable under transposition,
this is the diagonalizability of `ad X` used to decompose the Lie algebra into the restricted root
spaces of a maximal abelian subspace of symmetric matrices.

The statements are purely algebraic; the inner product, from `open scoped Matrix.Norms.Frobenius`,
appears only in the symmetry statement and in the proofs.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Ch. VI §2 and Ch. VII §2.
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Matrix.IsHermitian

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] {X : Matrix n n 𝕜}

/-- **The commutator map of a Hermitian matrix is symmetric for the Frobenius inner product**:
`⟪X * A - A * X, B⟫ = ⟪A, X * B - B * X⟫`. -/
theorem isSymmetric_mulLeft_sub_mulRight (hX : X.IsHermitian) :
    (LinearMap.mulLeft 𝕜 X - LinearMap.mulRight 𝕜 X).IsSymmetric := by
  intro A B
  have hl := frobenius_inner_conjTranspose_mul_left X A B
  have hr := frobenius_inner_mul_conjTranspose_left X A B
  rw [hX.eq] at hl hr
  simp [inner_sub_left, inner_sub_right, hl, hr]

/-- **The commutator map of a Hermitian matrix is diagonalizable**: the eigenspaces of
`Y ↦ X * Y - Y * X` span all matrices. -/
theorem iSup_eigenspace_mulLeft_sub_mulRight_eq_top (hX : X.IsHermitian) :
    ⨆ μ : 𝕜, Module.End.eigenspace (LinearMap.mulLeft 𝕜 X - LinearMap.mulRight 𝕜 X) μ = ⊤ :=
  Submodule.orthogonal_eq_bot_iff.1
    hX.isSymmetric_mulLeft_sub_mulRight.orthogonalComplement_iSup_eigenspaces_eq_bot

end Matrix.IsHermitian
