/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Topology.Algebra.Group.Covering
import TauCeti.Topology.ConnectedComponents

/-!
# Restricting a global matrix-cover model to an open subgroup

Let `π : G → H` be a global matrix-cover model of a topological group `G`
(`TauCeti.FiniteCartanMatrixModel`), with Cartan automorphism `θ` and Cartan decomposition
`K × 𝔭_H ≃ₜ G`, `(k, X) ↦ k * exp~ X`. The elements `exp~ X` lie in the identity component `G⁰`, so
`θ (k * exp~ X) = k * (exp~ X)⁻¹` differs from `k * exp~ X` by an element of `G⁰`. Hence every
subgroup `U` containing `G⁰`, in particular every open subgroup, is stable under `θ`. If `U` is
open, then `π(U)` is an open subgroup of `H`, so it is closed in `GL(N, ℝ)` with finitely many
components, it is stable under the transpose because `U` is stable under `θ`, and `U → π(U)` is a
model of `U`, whose Cartan automorphism is the restriction of `θ`.

The Cartan decomposition also shows that `G⁰ = K⁰ exp~ 𝔭_H`, so that `G⁰ ∩ K = K⁰`.

## Main definitions

* `TauCeti.FiniteCartanMatrixModel.restrict`: the model `U → π(U)` of an open subgroup `U`.

## Main results

* `TauCeti.FiniteCartanMatrixModel.cartanInvolution_mem_iff`: a subgroup containing the identity
  component is stable under the Cartan automorphism.
* `TauCeti.FiniteCartanMatrixModel.mul_coverExp_mem_connectedComponentOfOne_iff`:
  `k * exp~ X ∈ G⁰` exactly when `k ∈ K⁰`.
* `TauCeti.FiniteCartanMatrixModel.connectedComponentOfOne_inf_compactSubgroup`: `G⁰ ∩ K = K⁰`.
* `TauCeti.FiniteCartanMatrixModel.coe_restrict_cartanInvolution_apply`: the Cartan automorphism of
  the restricted model is the restriction of that of the model.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VII, Section 2.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.FiniteCartanMatrixModel

variable {G : Type*} [Group G] [TopologicalSpace G] (M : FiniteCartanMatrixModel G)
  {U : Subgroup G}

/-! ### The image of an open subgroup -/

section Image

private theorem ker_subgroupMap :
    ((M.H.subtype.comp M.π).subgroupMap U).ker = M.π.ker.subgroupOf U := by
  rw [Subgroup.ker_subgroupMap, MonoidHom.ker_comp_of_injective _ _ M.H.subtype_injective]

variable (hU : IsOpen (U : Set G))
include hU

/-- The image in `H` of an open subgroup of `G` is clopen. -/
private theorem isClopen_map_π : IsClopen (U.map M.π : Set M.H) := by
  have h : IsOpen (U.map M.π : Set M.H) := by
    rw [Subgroup.coe_map]
    exact M.isCoveringMap.isLocalHomeomorph.isOpenMap _ hU
  exact ⟨Subgroup.isClosed_of_isOpen _ h, h⟩

private theorem isClosed_map : IsClosed (U.map (M.H.subtype.comp M.π) : Set (GL (Fin M.N) ℝ)) := by
  rw [← Subgroup.map_map, Subgroup.coe_map]
  exact M.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ (M.isClopen_map_π hU).isClosed

private theorem finite_connectedComponents_map :
    Finite (ConnectedComponents (U.map (M.H.subtype.comp M.π))) := by
  have := M.finite_connectedComponents
  have := (M.isClopen_map_π hU).finite_connectedComponents
  rw [← Subgroup.map_map]
  exact (continuous_subtypeVal.restrict fun _ ↦ Subgroup.mem_map_of_mem M.H.subtype)
    |>.finite_connectedComponents_of_surjective (M.H.subtype.subgroupMap_surjective (U.map M.π))

end Image

/-! ### The identity component -/

variable [IsTopologicalGroup G]

/-- The lifted exponential takes values in the identity component. -/
theorem coverExp_mem_connectedComponentOfOne (X : M.H.hermitianLieSubmodule) :
    M.coverExp X ∈ Subgroup.connectedComponentOfOne G :=
  (isPreconnected_range M.continuous_coverExp).subset_connectedComponent
    ⟨0, M.coverExp_zero⟩ ⟨X, rfl⟩

/-- **The identity component in Cartan coordinates**: for `k ∈ K`, the element `k * exp~ X` lies in
the identity component `G⁰` exactly when `k` lies in the identity component `K⁰`. -/
theorem mul_coverExp_mem_connectedComponentOfOne_iff (k : M.compactSubgroup)
    (X : M.H.hermitianLieSubmodule) :
    k * M.coverExp X ∈ Subgroup.connectedComponentOfOne G ↔
      (k : G) ∈ M.compactSubgroup.ambientConnectedComponentOfOne := by
  rw [Subgroup.mul_mem_cancel_right _ (M.coverExp_mem_connectedComponentOfOne X)]
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · -- the `K`-coordinate is a continuous map `G⁰ → K` with value `1` at `1`
    have h1 : ((M.cartanHomeomorph.symm 1).1 : G) = 1 := by
      rw [← M.compactSubgroup.coe_one, cartanHomeomorph_symm_coe]
    have h := Subgroup.mem_ambientConnectedComponentOfOne_of_continuous
      (X := Subgroup.connectedComponentOfOne G)
      (f := fun g ↦ ((M.cartanHomeomorph.symm g).1 : G))
      (continuous_subtypeVal.comp (continuous_fst.comp
        (M.cartanHomeomorph.symm.continuous.comp continuous_subtypeVal)))
      (fun g ↦ (M.cartanHomeomorph.symm g).1.property) (x₀ := 1) h1 ⟨k, hk⟩
    simpa only [cartanHomeomorph_symm_coe] using h
  · rw [Subgroup.ambientConnectedComponentOfOne_eq_map] at hk
    exact Subgroup.map_connectedComponentOfOne_le (f := M.compactSubgroup.subtype)
      continuous_subtypeVal hk

/-- **`G⁰ ∩ K = K⁰`**: the elements of the compact subgroup `K` of a model in the identity component
of `G` form the identity component of `K`. -/
theorem connectedComponentOfOne_inf_compactSubgroup :
    Subgroup.connectedComponentOfOne G ⊓ M.compactSubgroup =
      M.compactSubgroup.ambientConnectedComponentOfOne := by
  ext k
  refine ⟨fun ⟨hk, hkK⟩ ↦ ?_, fun hk ↦ ?_⟩
  · exact (M.mul_coverExp_mem_connectedComponentOfOne_iff ⟨k, hkK⟩ 0).1 (by simpa using hk)
  · have hkK := Subgroup.ambientConnectedComponentOfOne_le _ hk
    exact ⟨by simpa using (M.mul_coverExp_mem_connectedComponentOfOne_iff ⟨k, hkK⟩ 0).2 hk, hkK⟩

/-- **A subgroup containing the identity component is stable under the Cartan automorphism.** -/
theorem cartanInvolution_mem_iff (hU : Subgroup.connectedComponentOfOne G ≤ U) {g : G} :
    M.cartanInvolution g ∈ U ↔ g ∈ U := by
  obtain ⟨⟨k, X⟩, rfl⟩ := M.cartanHomeomorph.surjective g
  have hX := hU (M.coverExp_mem_connectedComponentOfOne X)
  rw [cartanHomeomorph_apply, cartanInvolution_mul_coverExp, U.mul_mem_cancel_right hX,
    U.mul_mem_cancel_right (inv_mem hX)]

/-! ### The restricted model -/

section Restrict

variable (hU : IsOpen (U : Set G))
include hU

private theorem star_mem_map {h : GL (Fin M.N) ℝ} (hh : h ∈ U.map (M.H.subtype.comp M.π)) :
    star h ∈ U.map (M.H.subtype.comp M.π) := by
  obtain ⟨u, hu, rfl⟩ := hh
  refine ⟨(M.cartanInvolution u)⁻¹, inv_mem ((M.cartanInvolution_mem_iff
    (Subgroup.connectedComponentOfOne_le_of_isOpen hU)).2 hu), ?_⟩
  simp

private theorem isCoveringMap_subgroupMap :
    IsCoveringMap ((M.H.subtype.comp M.π).subgroupMap U) := by
  have hle : U.map (M.H.subtype.comp M.π) ≤ M.H := by
    rw [← Subgroup.map_map]
    exact Subgroup.map_subtype_le _
  -- the inclusion `π(U) → H` is an open embedding
  have hopen : Topology.IsOpenEmbedding (Subgroup.inclusion hle) := by
    have hrange : (Subgroup.inclusion hle).range = U.map M.π := by
      rw [Subgroup.inclusion_range, Subgroup.subgroupOf, ← Subgroup.map_map,
        Subgroup.comap_map_eq_self_of_injective M.H.subtype_injective]
    refine ⟨.inclusion hle, ?_⟩
    rw [← MonoidHom.coe_range, hrange]
    exact (M.isClopen_map_π hU).isOpen
  -- `U → π(U) → H` is `U → G → H`, a composite of local homeomorphisms
  refine MonoidHom.isCoveringMap_of_isLocalHomeomorph_of_surjective _
    (.of_comp (g := Subgroup.inclusion hle)
      (M.isCoveringMap.isLocalHomeomorph.comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      hopen.isLocalHomeomorph ?_) (MonoidHom.subgroupMap_surjective _ _)
  exact (continuous_subtypeVal.comp (M.continuous_π.comp continuous_subtypeVal)).subtype_mk _

end Restrict

/-- **The restriction of a model `π : G → H` to an open subgroup `U` of `G`**: the finite central
covering `U → π(U)`. The body is exposed so that the matrix size of the restricted model reduces to
that of the model. -/
@[expose]
def restrict (hU : IsOpen (U : Set G)) : FiniteCartanMatrixModel U where
  N := M.N
  H := U.map (M.H.subtype.comp M.π)
  isClosed := by exact M.isClosed_map hU
  star_mem := by exact fun _ ↦ M.star_mem_map hU
  finite_connectedComponents := by exact M.finite_connectedComponents_map hU
  π := (M.H.subtype.comp M.π).subgroupMap U
  isCoveringMap := by exact M.isCoveringMap_subgroupMap hU
  surjective := MonoidHom.subgroupMap_surjective _ _
  finite_ker := by
    have := M.finite_ker
    rw [ker_subgroupMap]
    exact .of_injective (fun u ↦ (⟨u, Subgroup.mem_subgroupOf.1 u.property⟩ : M.π.ker))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  ker_le_center := by
    rw [ker_subgroupMap]
    exact (Subgroup.comap_mono M.ker_le_center).trans
      (Subgroup.comap_center_le_center U.subtype_injective)

variable (hU : IsOpen (U : Set G))

@[simp]
theorem restrict_N : (M.restrict hU).N = M.N :=
  (rfl)

@[simp]
theorem restrict_H : (M.restrict hU).H = U.map (M.H.subtype.comp M.π) :=
  (rfl)

@[simp]
theorem coe_restrict_π_apply (u : U) :
    Subtype.val ((M.restrict hU).π u) = (M.π u : GL (Fin M.N) ℝ) :=
  (rfl)

/-- The compact subgroup of the restricted model is `U ∩ K`. -/
@[simp]
theorem restrict_compactSubgroup :
    (M.restrict hU).compactSubgroup = M.compactSubgroup.subgroupOf U :=
  Subgroup.ext fun u ↦ by
    rw [Subgroup.mem_subgroupOf, mem_compactSubgroup_iff, mem_compactSubgroup_iff,
      coe_restrict_π_apply]
    -- The two sides differ only in the matrix size: `(M.restrict hU).N` reduces to `M.N`, since
    -- `restrict` is exposed. The type of the matrices depends on it, so `restrict_N` cannot
    -- rewrite it.
    rfl

/-- **The Cartan automorphism of the restricted model** is the restriction of that of the model. -/
@[simp]
theorem coe_restrict_cartanInvolution_apply (u : U) :
    ((M.restrict hU).cartanInvolution u : G) = M.cartanInvolution u := by
  have hmem (u : U) : M.cartanInvolution u ∈ U :=
    (M.cartanInvolution_mem_iff (Subgroup.connectedComponentOfOne_le_of_isOpen hU)).2 u.property
  have h := (M.restrict hU).eq_cartanInvolution (θ := fun u ↦ ⟨M.cartanInvolution u, hmem u⟩)
    ((M.continuous_cartanInvolution.comp continuous_subtypeVal).subtype_mk _)
    (fun u ↦ Subtype.ext (by
      rw [Subgroup.coe_restrictStarInv_apply, coe_restrict_π_apply, coe_restrict_π_apply,
        map_cartanInvolution, Subgroup.coe_restrictStarInv_apply]
      -- as in `restrict_compactSubgroup`, the sides differ only in the matrix size
      rfl))
    fun u hu ↦ Subtype.ext (M.cartanInvolution_of_mem (by
      rwa [restrict_compactSubgroup, Subgroup.mem_subgroupOf] at hu))
  exact (congrArg Subtype.val (congrFun h u)).symm

end TauCeti.FiniteCartanMatrixModel
