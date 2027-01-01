/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Components
import TauCeti.Analysis.Matrix.Cartan.Closed.Conjugation
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Classical
import TauCeti.Topology.Algebra.Matrix.Realify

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

Through its realification, `GL(n, ℂ)` has a global matrix-cover model as well
(`TauCeti.FiniteCartanMatrixModel.nonempty_generalLinearGroup`).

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

/-- `GL(n, ℝ)` and `GL(n, ℂ)` have a global matrix-cover model: the realification, an isomorphism
onto a self-adjoint linear group. -/
theorem nonempty_generalLinearGroup (𝕜 : Type*) [RCLike 𝕜] (n : Type*) [Fintype n]
    [DecidableEq n] : Nonempty (FiniteCartanMatrixModel (GL n 𝕜)) :=
  ⟨(Subgroup.isSelfAdjointLinearGroup_range_realify n 𝕜).finiteCartanMatrixModel.congr
    (realifyEquivRange n 𝕜).symm⟩

end TauCeti.FiniteCartanMatrixModel
