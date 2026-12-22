/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The commutator map of a Hermitian matrix is diagonalizable

For a square matrix `X` over `𝕜 = ℝ` or `ℂ`, the commutator map `ad X : Y ↦ X * Y - Y * X`
is the linear map `LinearMap.mulLeft 𝕜 X - LinearMap.mulRight 𝕜 X` on the matrices. When `X` is
Hermitian (symmetric when `𝕜 = ℝ`), `ad X` is symmetric for the Frobenius inner product
`⟪A, B⟫ = trace (Aᴴ * B)`, since `⟪X * A, B⟫ = ⟪A, X * B⟫` and `⟪A * X, B⟫ = ⟪A, B * X⟫`
(`Matrix.IsHermitian.isSymmetric_mulLeft_sub_mulRight`). By the spectral theorem its eigenspaces
then span all matrices (`Matrix.IsHermitian.iSup_eigenspace_mulLeft_sub_mulRight_eq_top`): `ad X`
is diagonalizable on the whole matrix algebra.

The same holds on any Lie subalgebra `L` of the matrices containing `X`
(`LieSubalgebra.iSup_eigenspace_ad_eq_top`), since `L` is invariant under `ad X`. For a real
symmetric `X` in the Lie algebra of a closed matrix group stable under transposition, this is the
diagonalizability of `ad X` used to decompose the Lie algebra into the restricted root spaces of a
maximal abelian subspace of symmetric matrices.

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

namespace LieSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {L : LieSubalgebra 𝕜 (Matrix n n 𝕜)}

/-- **The adjoint action of a Hermitian element of a Lie algebra of matrices is diagonalizable**:
for `X ∈ L` Hermitian, the eigenspaces of `ad X` span `L`. On all matrices this is
`Matrix.IsHermitian.iSup_eigenspace_mulLeft_sub_mulRight_eq_top`. -/
theorem iSup_eigenspace_ad_eq_top {X : L} (hX : (X : Matrix n n 𝕜).IsHermitian) :
    ⨆ μ : 𝕜, Module.End.eigenspace (LieAlgebra.ad 𝕜 L X) μ = ⊤ := by
  have hmem (Y) (hY : Y ∈ L.toSubmodule) :
      (LinearMap.mulLeft 𝕜 (X : Matrix n n 𝕜) - LinearMap.mulRight 𝕜 (X : Matrix n n 𝕜)) Y ∈
        L.toSubmodule := by
    rw [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ← Ring.lie_def]
    exact L.lie_mem X.property hY
  have had : LieAlgebra.ad 𝕜 L X = LinearMap.restrict _ hmem := by
    refine LinearMap.ext fun Y ↦ Subtype.ext ?_
    rw [LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, Ring.lie_def]
    -- `L` and `L.toSubmodule` have the same elements, so `Y` is an element of the latter.
    exact (LinearMap.coe_restrict_apply (p := L.toSubmodule) hmem Y).symm
  rw [had]
  exact Module.End.genEigenspace_restrict_eq_top (k := 1) hmem
    hX.iSup_eigenspace_mulLeft_sub_mulRight_eq_top

end LieSubalgebra
