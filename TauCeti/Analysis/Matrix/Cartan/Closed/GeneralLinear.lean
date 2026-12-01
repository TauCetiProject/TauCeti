/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.IdentityComponent
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MaximalCompact

/-!
# The general linear group as a global matrix-cover model

For `𝕜 = ℝ` or `ℂ` the general linear group `GL(n, 𝕜)` has finitely many connected components
(`Matrix.GeneralLinearGroup.instFiniteConnectedComponents`). Indeed it is locally path connected,
so its connected components are open and form a discrete space, and every `g = k * exp X` of the
Cartan decomposition is joined to its unitary factor `k` by the path `t ↦ k * exp (t X)`; so the
components are the images of the points of the compact unitary group, and there are finitely many.

Hence `G = H = GL(n, ℝ)` with `π` the identity is a global matrix-cover model
(`TauCeti.FiniteCartanMatrixModel.generalLinear`), the orthogonal–symmetric polar example of the
Cartan datum. For it:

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

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI (the Cartan decomposition on the group level).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace Matrix.GeneralLinearGroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- An invertible matrix lies in the connected component of its unitary polar factor: the Cartan
decomposition `k * exp X` is joined to `k` by the path `t ↦ k * exp (t X)`. -/
theorem mem_connectedComponent_unitaryCartanHomeomorph
    (p : unitarySubgroup (GL n 𝕜) × selfAdjoint (Matrix n n 𝕜)) :
    unitaryCartanHomeomorph n 𝕜 p ∈ connectedComponent (p.1 : GL n 𝕜) := by
  have hc : Continuous fun t : ℝ ↦ unitaryCartanHomeomorph n 𝕜 (p.1, t • p.2) :=
    (unitaryCartanHomeomorph n 𝕜).continuous.comp
      (continuous_const.prodMk (continuous_induced_rng.2
        (continuous_id.smul continuous_const : Continuous fun t : ℝ ↦ t • (p.2 : Matrix n n 𝕜))))
  have h₀ : unitaryCartanHomeomorph n 𝕜 (p.1, (0 : ℝ) • p.2) = p.1 := by
    ext : 1
    simp [val_unitaryCartanHomeomorph_apply]
  have h₁ : unitaryCartanHomeomorph n 𝕜 (p.1, (1 : ℝ) • p.2) = unitaryCartanHomeomorph n 𝕜 p := by
    rw [one_smul]
  rw [← h₁, ← h₀]
  exact (isPreconnected_range hc).subset_connectedComponent (Set.mem_range_self 0)
    (Set.mem_range_self 1)

/-- **`GL(n, 𝕜)` has finitely many connected components**, for `𝕜 = ℝ` or `ℂ`: its components are
open, and each one contains a point of the compact unitary group. -/
instance instFiniteConnectedComponents : Finite (ConnectedComponents (GL n 𝕜)) := by
  have hK : IsCompact (unitarySubgroup (GL n 𝕜) : Set (GL n 𝕜)) :=
    maximal_isCompact_unitarySubgroup.prop
  have himage : ConnectedComponents.mk '' (unitarySubgroup (GL n 𝕜) : Set (GL n 𝕜)) =
      Set.univ := by
    refine Set.eq_univ_of_forall fun c ↦ ?_
    obtain ⟨g, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨p, rfl⟩ := (unitaryCartanHomeomorph n 𝕜).surjective g
    exact ⟨p.1, p.1.property, (ConnectedComponents.coe_eq_coe'.mpr
      (mem_connectedComponent_unitaryCartanHomeomorph p)).symm⟩
  exact Set.finite_univ_iff.mp
    (himage ▸ (hK.image ConnectedComponents.continuous_coe).finite_of_discrete)

end Matrix.GeneralLinearGroup

/-- The identification of a topological group with its top subgroup, as a homeomorphism. Used to
make `GL(N, ℝ)` a model of itself. -/
@[expose] def Subgroup.topHomeomorph (G : Type*) [Group G] [TopologicalSpace G] :
    G ≃ₜ (⊤ : Subgroup G) where
  toEquiv := (Subgroup.topEquiv (G := G)).symm.toEquiv
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtypeVal

/-- A topological group with finitely many connected components has finitely many as its top
subgroup. -/
theorem Subgroup.finite_connectedComponents_top (G : Type*) [Group G] [TopologicalSpace G]
    [Finite (ConnectedComponents G)] : Finite (ConnectedComponents (⊤ : Subgroup G)) :=
  let e := Subgroup.topHomeomorph G
  have he : Continuous (ConnectedComponents.mk ∘ e) :=
    ConnectedComponents.continuous_coe.comp e.continuous
  Finite.of_surjective he.connectedComponentsLift fun c ↦ by
    obtain ⟨g, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨e.symm g, by
      rw [Continuous.connectedComponentsLift_apply_coe, Function.comp_apply,
        Homeomorph.apply_symm_apply]⟩

namespace TauCeti.FiniteCartanMatrixModel

/-- **`GL(N, ℝ)` is a global matrix-cover model of itself**: `H = GL(N, ℝ)`, closed, stable under
the transpose and with finitely many components, and `π : GL(N, ℝ) → H` the identity. It is
reducible so that `(generalLinear N).N` is `N` for instance search and coercions. -/
@[expose, reducible]
def generalLinear (N : ℕ) : FiniteCartanMatrixModel (GL (Fin N) ℝ) where
  N := N
  H := ⊤
  isClosed := isClosed_univ
  star_mem _ _ := Subgroup.mem_top _
  finite_connectedComponents := Subgroup.finite_connectedComponents_top _
  π := (Subgroup.topEquiv.symm : GL (Fin N) ℝ ≃* (⊤ : Subgroup (GL (Fin N) ℝ))).toMonoidHom
  isCoveringMap := (Subgroup.topHomeomorph (GL (Fin N) ℝ)).isCoveringMap
  surjective := Subgroup.topEquiv.symm.surjective
  finite_ker := by
    rw [MonoidHom.ker_eq_bot_iff _ |>.mpr Subgroup.topEquiv.symm.injective]
    infer_instance
  ker_le_center := by
    rw [MonoidHom.ker_eq_bot_iff _ |>.mpr Subgroup.topEquiv.symm.injective]
    exact bot_le

variable (N : ℕ)

/-- The covering homomorphism of the model `GL(N, ℝ)` is the identity on matrices. -/
theorem val_generalLinear_π (g : GL (Fin N) ℝ) :
    ((generalLinear N).π g : GL (Fin N) ℝ) = g :=
  rfl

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

/-- **The lifted exponential of the model `GL(N, ℝ)` is the matrix exponential.** -/
@[simp]
theorem val_generalLinear_coverExp (X : (generalLinear N).H.hermitianLieSubmodule) :
    (((generalLinear N).coverExp X : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
      NormedSpace.exp
        (X : Matrix (Fin N) (Fin N) ℝ) :=
  (generalLinear N).val_map_coverExp X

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
  have h := (generalLinear N).eq_cartanInvolution (θ := fun g ↦ (star g)⁻¹)
    (by fun_prop) (fun g ↦ by ext1; rw [Subgroup.coe_restrictStarInv_apply]; rfl) fun k hk ↦ by
      rw [generalLinear_compactSubgroup] at hk
      rw [← TauCeti.starInv_apply]
      exact (TauCeti.mem_unitarySubgroup_iff_starInv_eq _).1 hk
  exact (congrFun h g).symm

/-- The Cartan automorphism of the model `GL(N, ℝ)` on matrices: `g ↦ (gᵀ)⁻¹`. -/
@[simp]
theorem val_generalLinear_cartanInvolution_apply (g : GL (Fin N) ℝ) :
    (((generalLinear N).cartanInvolution g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
      ((g : Matrix (Fin N) (Fin N) ℝ)ᵀ)⁻¹ := by
  rw [generalLinear_cartanInvolution_apply, Matrix.coe_units_inv, Units.coe_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

end TauCeti.FiniteCartanMatrixModel
