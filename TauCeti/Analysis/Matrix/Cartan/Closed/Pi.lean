/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Block
import TauCeti.Topology.Connected.Pi
import TauCeti.Topology.Covering.Pi

/-!
# Global matrix-cover models of finite products

Let `G i`, for `i` in a finite type, be topological groups with global matrix-cover models
`π i : G i → H i`, `H i ≤ GL(N i, ℝ)`. The product of the `π i`, followed by the block-diagonal
embedding of `∏ i, H i` into `GL(∑ i, N i, ℝ)`, is a global matrix-cover model of `∏ i, G i`
(`TauCeti.FiniteCartanMatrixModel.pi`).

Its compact subgroup is the product of the compact subgroups of the factors
(`TauCeti.FiniteCartanMatrixModel.pi_compactSubgroup`), and its Cartan automorphism acts
coordinatewise (`TauCeti.FiniteCartanMatrixModel.pi_cartanInvolution_apply`). The kernel of its
covering homomorphism is the product of the kernels (`TauCeti.FiniteCartanMatrixModel.pi_ker`). The
size of the matrices and the numbering of their coordinates are not part of the API.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.FiniteCartanMatrixModel

variable {ι : Type*} [Fintype ι]

/-- The size of the block-diagonal matrices with blocks of sizes `N i`. -/
private abbrev blockSize (N : ι → ℕ) : ℕ := Fintype.card (Σ i, Fin (N i))

/-- The block-diagonal embedding of `∏ᵢ GL (Fin (N i)) ℝ`, with the coordinates numbered. -/
private def blockHom [DecidableEq ι] (N : ι → ℕ) :
    (∀ i, GL (Fin (N i)) ℝ) →* GL (Fin (blockSize N)) ℝ :=
  ((Fintype.equivFin (Σ i, Fin (N i))).reindexGL ℝ : _ →* _).comp
    (blockDiagonal'GL ℝ fun i ↦ Fin (N i))

private theorem blockHom_apply [DecidableEq ι] (N : ι → ℕ) (g : ∀ i, GL (Fin (N i)) ℝ) :
    blockHom N g = (Fintype.equivFin (Σ i, Fin (N i))).reindexGL ℝ (blockDiagonal'GL ℝ _ g) :=
  (rfl)

private theorem isClosedEmbedding_blockHom [DecidableEq ι] (N : ι → ℕ) :
    Topology.IsClosedEmbedding (blockHom N) := by
  have h : Topology.IsClosedEmbedding ((Fintype.equivFin (Σ i, Fin (N i))).reindexGL ℝ) := by
    rw [← coe_reindexContinuousMulEquiv]
    exact (reindexContinuousMulEquiv ℝ (Fintype.equivFin (Σ i, Fin (N i)))).isClosedEmbedding
  rw [funext (blockHom_apply N)]
  exact h.comp isClosedEmbedding_blockDiagonal'GL

private theorem star_blockHom [DecidableEq ι] (N : ι → ℕ) (g : ∀ i, GL (Fin (N i)) ℝ) :
    star (blockHom N g) = blockHom N (star g) := by
  rw [blockHom_apply, Equiv.star_reindexGL, star_blockDiagonal'GL, blockHom_apply]

private theorem blockHom_mem_unitarySubgroup_iff [DecidableEq ι] {N : ι → ℕ}
    {g : ∀ i, GL (Fin (N i)) ℝ} :
    blockHom N g ∈ unitarySubgroup (GL (Fin (blockSize N)) ℝ) ↔
      ∀ i, g i ∈ unitarySubgroup (GL (Fin (N i)) ℝ) := by
  rw [blockHom_apply, ← Equiv.map_reindexGL_unitarySubgroup (Fintype.equivFin _),
    Equiv.mem_map_reindexGL_iff, Equiv.reindexGL_symm_apply_reindexGL,
    blockDiagonal'GL_mem_unitarySubgroup_iff]

variable {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  (M : ∀ i, FiniteCartanMatrixModel (G i))

/-- The block-diagonal embedding of the product of the matrix groups of the models. -/
private def piHom [DecidableEq ι] :
    (∀ i, (M i).H) →ₜ* GL (Fin (blockSize fun i ↦ (M i).N)) ℝ where
  toMonoidHom := (blockHom fun i ↦ (M i).N).comp (MonoidHom.piMap fun i ↦ (M i).H.subtype)
  continuous_toFun := (isClosedEmbedding_blockHom _).continuous.comp
    (.piMap fun _ ↦ continuous_subtypeVal)

private theorem piHom_apply [DecidableEq ι] (h : ∀ i, (M i).H) :
    piHom M h = blockHom (fun i ↦ (M i).N) fun i ↦ (h i).val :=
  (rfl)

private theorem isClosedEmbedding_piHom [DecidableEq ι] : Topology.IsClosedEmbedding (piHom M) := by
  rw [funext (piHom_apply M)]
  exact (isClosedEmbedding_blockHom _).comp
    (.piMap fun i ↦ (M i).isClosed.isClosedEmbedding_subtypeVal)

private theorem star_piHom [DecidableEq ι] (h : ∀ i, (M i).H) :
    star (piHom M h) = piHom M fun i ↦ ⟨star (h i).val, (M i).star_mem _ (h i).property⟩ := by
  rw [piHom_apply, star_blockHom, piHom_apply]
  exact congrArg _ (funext fun i ↦ Pi.star_apply _ i)

/-- The covering homomorphism of the product of the models. -/
private def piCover [DecidableEq ι] : (∀ i, G i) →* (piHom M).toMonoidHom.range :=
  ((piHom M).equivRangeOfIsEmbedding
    (isClosedEmbedding_piHom M).isEmbedding).toMulEquiv.toMonoidHom.comp
      (MonoidHom.piMap fun i ↦ (M i).π)

private theorem coe_piCover [DecidableEq ι] (g : ∀ i, G i) :
    (piCover M g : GL (Fin (blockSize fun i ↦ (M i).N)) ℝ) =
      blockHom (fun i ↦ (M i).N) fun i ↦ ((M i).π (g i) : GL (Fin (M i).N) ℝ) :=
  congrArg Subtype.val ((piHom M).equivRangeOfIsEmbedding_apply
    (isClosedEmbedding_piHom M).isEmbedding fun i ↦ (M i).π (g i))

private theorem ker_piCover [DecidableEq ι] :
    (piCover M).ker = Subgroup.pi Set.univ fun i ↦ (M i).π.ker := by
  ext g
  rw [MonoidHom.mem_ker, ← OneMemClass.coe_eq_one, coe_piCover,
    map_eq_one_iff _ (isClosedEmbedding_blockHom _).injective, funext_iff]
  simp [Subgroup.mem_pi, MonoidHom.mem_ker]

/-- **The product of global matrix-cover models** of finitely many topological groups: the product
of the covering homomorphisms, followed by the block-diagonal embedding of the matrix groups. -/
def pi [DecidableEq ι] : FiniteCartanMatrixModel (∀ i, G i) where
  N := blockSize fun i ↦ (M i).N
  H := (piHom M).toMonoidHom.range
  isClosed := (isClosedEmbedding_piHom M).isClosed_range
  star_mem := by
    rintro _ ⟨h, rfl⟩
    exact ⟨_, (star_piHom M h).symm⟩
  finite_connectedComponents := by
    have (i : ι) := (M i).finite_connectedComponents
    have : Finite (ConnectedComponents (∀ i, (M i).H)) :=
      .of_equiv _ ConnectedComponents.piEquiv.symm
    let e := (piHom M).equivRangeOfIsEmbedding (isClosedEmbedding_piHom M).isEmbedding
    exact e.continuous.finite_connectedComponents_of_surjective e.surjective
  π := piCover M
  isCoveringMap := (IsCoveringMap.piMap fun i ↦ (M i).isCoveringMap).homeomorph_comp
    ((piHom M).equivRangeOfIsEmbedding (isClosedEmbedding_piHom M).isEmbedding).toHomeomorph
  surjective := (ContinuousMulEquiv.surjective _).comp
    (Function.Surjective.piMap fun i ↦ (M i).surjective)
  finite_ker := by
    have (i : ι) := (M i).finite_ker
    rw [ker_piCover]
    exact (Set.Finite.pi' fun i ↦ Set.toFinite ((M i).π.ker : Set (G i))).subset
      fun g hg i ↦ hg i trivial
  ker_le_center := by
    rw [ker_piCover, Subgroup.center_pi]
    exact fun g hg i hi ↦ (M i).ker_le_center (hg i hi)

/-- The statement needs that `(pi M).N` reduces to `blockSize fun i ↦ (M i).N`, by unfolding `pi`:
the two sides are matrices of these two sizes. Below, a goal about `GL (Fin (pi M).N) ℝ` is closed
in the same way by a term about `GL (Fin (blockSize fun i ↦ (M i).N)) ℝ`. The type of the matrices
depends on the size, so rewriting with the lemma in question is not possible there. -/
private theorem coe_pi_π [DecidableEq ι] (g : ∀ i, G i) :
    ((pi M).π g).val =
      blockHom (fun i ↦ (M i).N) fun i ↦ ((M i).π (g i) : GL (Fin (M i).N) ℝ) :=
  coe_piCover M g

/-- The kernel of the covering homomorphism of a product of models is the product of the kernels of
the covering homomorphisms. -/
@[simp]
theorem pi_ker [DecidableEq ι] :
    (pi M).π.ker = Subgroup.pi Set.univ fun i ↦ (M i).π.ker :=
  ker_piCover M

/-- The compact subgroup of a product of models is the product of their compact subgroups. -/
@[simp]
theorem pi_compactSubgroup [DecidableEq ι] :
    (pi M).compactSubgroup = Subgroup.pi Set.univ fun i ↦ (M i).compactSubgroup := by
  ext g
  have h : g ∈ (pi M).compactSubgroup ↔
      ∀ i, ((M i).π (g i)).val ∈ unitarySubgroup (GL (Fin (M i).N) ℝ) := by
    rw [(pi M).mem_compactSubgroup_iff, coe_pi_π]
    -- up to the size of the matrices, see `coe_pi_π`
    exact blockHom_mem_unitarySubgroup_iff
  rw [h, Subgroup.mem_pi]
  simp only [Set.mem_univ, forall_const, mem_compactSubgroup_iff]

/-- The Cartan automorphism of a product of models acts coordinatewise, by the Cartan automorphisms
of the factors. -/
@[simp]
theorem pi_cartanInvolution_apply [DecidableEq ι] [∀ i, IsTopologicalGroup (G i)] (g : ∀ i, G i)
    (i : ι) : (pi M).cartanInvolution g i = (M i).cartanInvolution (g i) := by
  suffices h : (fun g i ↦ (M i).cartanInvolution (g i)) = ⇑(pi M).cartanInvolution from
    (congrFun (congrFun h g) i).symm
  refine (pi M).eq_cartanInvolution
    (.piMap fun i ↦ (M i).continuous_cartanInvolution) (fun g ↦ Subtype.ext ?_) fun k hk ↦ ?_
  · have h : blockHom (fun i ↦ (M i).N) (fun i ↦ ((M i).π ((M i).cartanInvolution (g i))).val) =
        (star (blockHom (fun i ↦ (M i).N) fun i ↦ ((M i).π (g i)).val))⁻¹ := by
      rw [star_blockHom, ← map_inv]
      refine congrArg _ (funext fun i ↦ ?_)
      rw [map_cartanInvolution, Subgroup.coe_restrictStarInv_apply, Pi.inv_apply, Pi.star_apply]
    rw [Subgroup.coe_restrictStarInv_apply]
    -- up to the size of the matrices, see `coe_pi_π`
    exact (coe_pi_π M _).trans (h.trans (congrArg (fun x ↦ (star x)⁻¹) (coe_pi_π M g)).symm)
  · rw [pi_compactSubgroup, Subgroup.mem_pi] at hk
    exact funext fun i ↦ (M i).cartanInvolution_of_mem (hk i trivial)

end TauCeti.FiniteCartanMatrixModel
