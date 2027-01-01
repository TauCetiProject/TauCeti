/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Conjugation
public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Components
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Classical
public import TauCeti.Topology.Algebra.Matrix.Realify

/-!
# The general linear group as a global matrix-cover model

The general linear group `GL(n, ℝ)` has finitely many connected components
(`Matrix.GeneralLinearGroup.instFiniteConnectedComponents`), so `G = H = GL(n, ℝ)` with `π` the
identity is a global matrix-cover model (`TauCeti.FiniteCartanMatrixModel.generalLinear`), the
orthogonal–symmetric polar example of the Cartan datum. For it:

* the compact subgroup `K = π⁻¹(H ∩ O(n))` is the orthogonal group `O(n)`
  (`TauCeti.FiniteCartanMatrixModel.generalLinear_compactSubgroup`);
* `𝔭_H` is the space of symmetric matrices
  (`TauCeti.FiniteCartanMatrixModel.generalLinear_hermitianLieSubmodule`);
* the lifted exponential is the matrix exponential
  (`TauCeti.FiniteCartanMatrixModel.val_generalLinear_coverExp`), so the Cartan decomposition
  `K × 𝔭_H ≃ₜ G` is the polar decomposition `(k, X) ↦ k * exp X`
  (`TauCeti.FiniteCartanMatrixModel.val_generalLinear_cartanHomeomorph_apply`);
* the Cartan automorphism is the transpose-inverse `g ↦ (gᵀ)⁻¹`
  (`TauCeti.FiniteCartanMatrixModel.generalLinear_cartanInvolution_apply`).

The realification is a global matrix-cover model of `GL(n, 𝕜)` for `𝕜 = ℝ` or `ℂ` and any finite
index type `n` (`TauCeti.FiniteCartanMatrixModel.generalLinearRealify`). Its covering homomorphism
is injective (`TauCeti.FiniteCartanMatrixModel.generalLinearRealify_ker`), its compact subgroup is
the unitary group (`TauCeti.FiniteCartanMatrixModel.generalLinearRealify_compactSubgroup`), and its
Cartan automorphism is the conjugate transpose-inverse
(`TauCeti.FiniteCartanMatrixModel.generalLinearRealify_cartanInvolution_apply`).

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI (the Cartan decomposition on the group level).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.FiniteCartanMatrixModel

/-- **`GL(N, ℝ)` is a global matrix-cover model of itself**: `H = GL(N, ℝ)`, closed, stable under
the transpose and with finitely many components, and `π : GL(N, ℝ) → H` the identity. It is
reducible so that `(generalLinear N).N` is `N` for instance search and coercions. -/
@[expose, reducible]
def generalLinear (N : ℕ) : FiniteCartanMatrixModel (GL (Fin N) ℝ) :=
  ofContinuousMulEquiv Subgroup.topContinuousMulEquiv.symm isClosed_univ
    (fun _ _ ↦ Subgroup.mem_top _)
    (Finite.of_surjective _ <| Subgroup.topContinuousMulEquiv.symm.continuous
      |>.connectedComponentsMap_surjective Subgroup.topContinuousMulEquiv.symm.surjective)

variable (N : ℕ)

/-- The covering homomorphism of the model `GL(N, ℝ)` is the identity on matrices. -/
theorem val_generalLinear_π (g : GL (Fin N) ℝ) :
    ((generalLinear N).π g : GL (Fin N) ℝ) = g :=
  Subgroup.coe_topContinuousMulEquiv_symm_apply g

/-- **The compact subgroup of the model `GL(N, ℝ)` is the orthogonal group `O(N)`.** -/
@[simp]
theorem generalLinear_compactSubgroup :
    (generalLinear N).compactSubgroup = unitarySubgroup (GL (Fin N) ℝ) := by
  ext g
  rw [mem_compactSubgroup_iff, val_generalLinear_π]

/-- **`𝔭_H` for the model `GL(N, ℝ)` is the space of symmetric matrices.** -/
theorem generalLinear_hermitianLieSubmodule :
    (generalLinear N).H.hermitianLieSubmodule =
      selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) :=
  Subgroup.hermitianLieSubmodule_top

/-- The identity matrix lies in `𝔭_H` for the model `GL(N, ℝ)`, whose `𝔭_H` consists of all
symmetric matrices. -/
theorem one_mem_generalLinear_hermitianLieSubmodule :
    (1 : Matrix (Fin N) (Fin N) ℝ) ∈ (generalLinear N).H.hermitianLieSubmodule := by
  rw [generalLinear_hermitianLieSubmodule]
  exact IsSelfAdjoint.one _

/-- **The lifted exponential of the model `GL(N, ℝ)` is the matrix exponential.** -/
@[simp]
theorem val_generalLinear_coverExp (X : (generalLinear N).H.hermitianLieSubmodule) :
    (((generalLinear N).coverExp X : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
      NormedSpace.exp
        (X : Matrix (Fin N) (Fin N) ℝ) :=
  (congrArg Units.val (val_generalLinear_π N _)).symm.trans ((generalLinear N).val_map_coverExp X)

/-- **The Cartan decomposition of the model `GL(N, ℝ)` is the polar decomposition**
`(k, X) ↦ k * exp X`, with `k` orthogonal and `X` symmetric. -/
@[simp]
theorem val_generalLinear_cartanHomeomorph_apply
    (p : (generalLinear N).compactSubgroup × (generalLinear N).H.hermitianLieSubmodule) :
    (((generalLinear N).cartanHomeomorph p : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
      ((p.1 : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) *
        NormedSpace.exp
          (p.2 : Matrix (Fin N) (Fin N) ℝ) := by
  rw [cartanHomeomorph_apply, Units.val_mul, val_generalLinear_coverExp]

/-- **The Cartan automorphism of the model `GL(N, ℝ)` is the transpose-inverse** `g ↦ (gᵀ)⁻¹`. -/
theorem generalLinear_cartanInvolution_apply (g : GL (Fin N) ℝ) :
    (generalLinear N).cartanInvolution g = (star g)⁻¹ := by
  have := congrArg Subtype.val ((generalLinear N).map_cartanInvolution g)
  rwa [val_generalLinear_π, Subgroup.coe_restrictStarInv_apply, val_generalLinear_π] at this

/-- The Cartan automorphism of the model `GL(N, ℝ)` on matrices: `g ↦ (gᵀ)⁻¹`. -/
@[simp]
theorem val_generalLinear_cartanInvolution_apply (g : GL (Fin N) ℝ) :
    (((generalLinear N).cartanInvolution g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
      ((g : Matrix (Fin N) (Fin N) ℝ)ᵀ)⁻¹ := by
  rw [generalLinear_cartanInvolution_apply, Matrix.coe_units_inv, Units.coe_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

/-! ### The realification -/

section Realify

variable (n 𝕜 : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **The realification is a global matrix-cover model of `GL(n, 𝕜)`**, for `𝕜 = ℝ` or `ℂ`: it is an
isomorphism of `GL(n, 𝕜)` onto a self-adjoint linear group. The size of the matrices and the
numbering of their coordinates are not part of the API. -/
def generalLinearRealify : FiniteCartanMatrixModel (GL n 𝕜) :=
  (Subgroup.isSelfAdjointLinearGroup_range_realify n 𝕜).finiteCartanMatrixModel.congr
    (realifyEquivRange n 𝕜).symm

/-- The covering homomorphism of the model `generalLinearRealify n 𝕜` is the realification, with the
coordinates numbered by `Fintype.equivFin (n ⊕ n)`. The statement needs that
`(generalLinearRealify n 𝕜).N` reduces to `Fintype.card (n ⊕ n)`, by unfolding the model. -/
private theorem val_generalLinearRealify_π (g : GL n 𝕜) :
    ((generalLinearRealify n 𝕜).π g).val =
      (Fintype.equivFin (n ⊕ n)).reindexGL ℝ (realify n 𝕜 g) := by
  rw [← realifyEquivRange_apply]
  -- `congr_π_apply` gives this equation, but cannot be used to rewrite, since the size of the
  -- matrices on the left side is a field of the model
  exact (congrArg Subtype.val (congr_π_apply _ (realifyEquivRange n 𝕜).symm g)).trans
    ((Subgroup.isSelfAdjointLinearGroup_range_realify n 𝕜).coe_finiteCartanMatrixModel_π_apply _)

/-- The covering homomorphism of the realification model of `GL(n, 𝕜)` is injective. -/
@[simp]
theorem generalLinearRealify_ker : (generalLinearRealify n 𝕜).π.ker = ⊥ := by
  refine (MonoidHom.ker_eq_bot_iff _).2 fun g h hgh ↦ GeneralLinearGroup.realify_injective
    (((Fintype.equivFin (n ⊕ n)).reindexGL ℝ).injective ?_)
  rw [← val_generalLinearRealify_π, ← val_generalLinearRealify_π, hgh]

/-- **The Cartan automorphism of the realification model of `GL(n, 𝕜)` is the conjugate
transpose-inverse** `g ↦ (gᴴ)⁻¹`. -/
@[simp]
theorem generalLinearRealify_cartanInvolution_apply (g : GL n 𝕜) :
    (generalLinearRealify n 𝕜).cartanInvolution g = (star g)⁻¹ := by
  apply GeneralLinearGroup.realify_injective
  apply ((Fintype.equivFin (n ⊕ n)).reindexGL ℝ).injective
  rw [map_inv, map_inv, GeneralLinearGroup.realify_star, ← Equiv.star_reindexGL,
    ← val_generalLinearRealify_π, ← val_generalLinearRealify_π]
  -- the two sides differ only in the size of the matrices, see `val_generalLinearRealify_π`. The
  -- type of the matrices depends on the size, so `map_cartanInvolution` cannot be used to rewrite
  exact (congrArg Subtype.val ((generalLinearRealify n 𝕜).map_cartanInvolution g)).trans
    (Subgroup.coe_restrictStarInv_apply _ _)

/-- **The compact subgroup of the realification model of `GL(n, 𝕜)` is the unitary group**: `O(n)`
for `𝕜 = ℝ` and `U(n)` for `𝕜 = ℂ`. -/
@[simp]
theorem generalLinearRealify_compactSubgroup :
    (generalLinearRealify n 𝕜).compactSubgroup = unitarySubgroup (GL n 𝕜) := by
  ext g
  rw [← cartanInvolution_eq_self_iff, generalLinearRealify_cartanInvolution_apply,
    mem_unitarySubgroup_iff_starInv_eq, starInv_apply]

end Realify

end TauCeti.FiniteCartanMatrixModel
