/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-!
# Conjugating a finite Cartan matrix model

To transport a Cartan involution by conjugation in the covering group, keep the same
matrix subgroup and precompose the covering with the inverse conjugation. This preserves
the kernel and moves the compact preimage by the original conjugation.
-/

public section

namespace TauCeti.FiniteCartanMatrixModel

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  (M : FiniteCartanMatrixModel G)

/-- Transport a finite central matrix cover by conjugation by `g`. The body is exposed
so the dependent codomain of `π` reduces to the original matrix group. -/
@[expose]
def conj (g : G) : FiniteCartanMatrixModel G :=
  have hker : (M.π.comp (MulAut.conj g).symm).ker = M.π.ker := by
    rw [MonoidHom.ker_comp_mulEquiv, MulEquiv.symm_symm]
    exact Subgroup.normal_iff_map_conj_eq.mp inferInstance g
  { M with
    π := M.π.comp (MulAut.conj g).symm
    isCoveringMap := by
      convert M.isCoveringMap.comp_homeomorph (ContinuousAut.conj g).symm.toHomeomorph using 1
      funext x
      simp
    surjective := M.surjective.comp (MulAut.conj g).symm.surjective
    finite_ker := hker.symm ▸ M.finite_ker
    ker_le_center := hker.le.trans M.ker_le_center }

@[simp]
theorem conj_N (g : G) : (M.conj g).N = M.N :=
  (rfl)

@[simp]
theorem conj_H (g : G) : (M.conj g).H = M.H :=
  (rfl)

@[simp]
theorem conj_π_apply (g x : G) : (M.conj g).π x = M.π (g⁻¹ * x * g) :=
  (rfl)

/-- The compact preimage for the transported cover is the conjugate of the old one. -/
theorem mem_conj_compactSubgroup {g x : G} :
    x ∈ (M.conj g).compactSubgroup ↔ g⁻¹ * x * g ∈ M.compactSubgroup := by
  rw [mem_compactSubgroup_iff, mem_compactSubgroup_iff, conj_π_apply]
  rfl

@[simp]
theorem conj_one : M.conj 1 = M := by
  dsimp only [conj]
  congr 1
  ext x : 1
  simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, MulAut.conj_symm_apply,
    inv_one, one_mul, mul_one]

/-- Successive transports compose in the order of a left action. -/
theorem conj_conj (g h : G) : (M.conj h).conj g = M.conj (g * h) := by
  dsimp only [conj]
  congr 1
  ext x : 1
  simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, MulAut.conj_symm_apply,
    mul_inv_rev, mul_assoc]

end TauCeti.FiniteCartanMatrixModel
