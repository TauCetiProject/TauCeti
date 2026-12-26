/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-!
# Transporting a finite Cartan matrix model

Transport along a topological group isomorphism keeps the same matrix subgroup and
precomposes the covering with the inverse isomorphism. In particular, conjugating in
the covering group preserves the kernel and conjugates the compact preimage.
-/

public section

namespace TauCeti.FiniteCartanMatrixModel

variable {G : Type*} [Group G] [TopologicalSpace G]
  {G' : Type*} [Group G'] [TopologicalSpace G'] (M : FiniteCartanMatrixModel G)

/-- Transport a finite central matrix cover along a topological group isomorphism.
The body is exposed so the codomain of `π` reduces to the original matrix group. -/
@[expose]
def congr (e : G ≃ₜ* G') : FiniteCartanMatrixModel G' :=
  { M with
    π := M.π.comp e.symm
    isCoveringMap := M.isCoveringMap.comp_homeomorph e.symm.toHomeomorph
    surjective := M.surjective.comp e.symm.surjective
    finite_ker :=
      ((Set.finite_coe_iff.mp M.finite_ker).preimage e.symm.injective.injOn).to_subtype
    ker_le_center := (Subgroup.comap_mono M.ker_le_center).trans
      (Subgroup.comap_center_le_center e.symm.injective) }

@[simp]
theorem congr_N (e : G ≃ₜ* G') : (M.congr e).N = M.N :=
  (rfl)

@[simp]
theorem congr_H (e : G ≃ₜ* G') : (M.congr e).H = M.H :=
  (rfl)

@[simp]
theorem congr_π_apply (e : G ≃ₜ* G') (x : G') : (M.congr e).π x = M.π (e.symm x) :=
  (rfl)

/-- Transport carries the compact preimage along the isomorphism. -/
theorem mem_congr_compactSubgroup {e : G ≃ₜ* G'} {x : G'} :
    x ∈ (M.congr e).compactSubgroup ↔ e.symm x ∈ M.compactSubgroup := by
  rw [mem_compactSubgroup_iff, mem_compactSubgroup_iff, congr_π_apply]
  rfl

@[simp]
theorem congr_refl : M.congr (ContinuousMulEquiv.refl G) = M :=
  (rfl)

/-- Successive transports compose. -/
theorem congr_trans {G'' : Type*} [Group G''] [TopologicalSpace G'']
    (e : G ≃ₜ* G') (e' : G' ≃ₜ* G'') :
    M.congr (e.trans e') = (M.congr e).congr e' :=
  (rfl)

variable [SeparatelyContinuousMul G]

/-- Transport by conjugation by `g`, retaining the same matrix group as codomain. -/
@[expose]
def conj (g : G) : FiniteCartanMatrixModel G :=
  M.congr (ContinuousAut.conj g)

@[simp]
theorem conj_N (g : G) : (M.conj g).N = M.N :=
  (rfl)

@[simp]
theorem conj_H (g : G) : (M.conj g).H = M.H :=
  (rfl)

@[simp]
theorem conj_π_apply (g x : G) : (M.conj g).π x = M.π (g⁻¹ * x * g) :=
  (M.congr_π_apply (ContinuousAut.conj g) x).trans
    (congrArg M.π (ContinuousAut.conj_symm_apply g x))

/-- The compact preimage for the transported cover is the conjugate of the old one. -/
theorem mem_conj_compactSubgroup {g x : G} :
    x ∈ (M.conj g).compactSubgroup ↔ g⁻¹ * x * g ∈ M.compactSubgroup := by
  rw [conj, mem_congr_compactSubgroup, ContinuousAut.conj_symm_apply]

@[simp]
theorem conj_one : M.conj 1 = M := by
  rw [conj, map_one]
  exact M.congr_refl

/-- Successive transports compose in the order of a left action. -/
theorem conj_conj (g h : G) : (M.conj h).conj g = M.conj (g * h) := by
  rw [conj, conj, conj, map_mul]
  exact (M.congr_trans (ContinuousAut.conj h) (ContinuousAut.conj g)).symm

end TauCeti.FiniteCartanMatrixModel
