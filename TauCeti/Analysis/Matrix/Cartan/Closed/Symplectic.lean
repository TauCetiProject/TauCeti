/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Connected
public import TauCeti.Analysis.Matrix.SymplecticGroup.Connected
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Reindex
public import TauCeti.Topology.Algebra.Matrix.Realify
public import TauCeti.Topology.Algebra.SymplecticGroup

/-!
# The real symplectic group and the realified `GL(n, ℂ)` as global matrix-cover models

Two closed subgroups of `GL(2n, ℝ)`, written on the index type `Fin (n + n)`, are global
matrix-cover models of themselves (`TauCeti.FiniteCartanMatrixModel.ofSubgroup`, `π` the
identity):

* the real symplectic group `Sp(2n, ℝ)`, `TauCeti.GLSymplecticFin n ℝ`
  (`TauCeti.FiniteCartanMatrixModel.symplectic`);
* the realification `C_ℝ` of `GL(n, ℂ)`, the invertible real matrices commuting with the
  transported `J` (`TauCeti.realifyFin`, `TauCeti.FiniteCartanMatrixModel.realifiedGL`).

Both are closed, stable under the transpose and connected, so they have finitely many components.
Their maximal compact subgroup `K_H = H ∩ O(2n)` is the standard realification of `U(n)`
(`TauCeti.FiniteCartanMatrixModel.map_subtype_symplectic_compactSubgroup`,
`TauCeti.FiniteCartanMatrixModel.map_subtype_realify_compactSubgroup`). These are the two matrix
applications of the Cartan decomposition of a global model.

On the way, reindexing an invertible matrix along an equivalence of index types is a
homeomorphism (`Equiv.reindexGLHomeomorph`), so it carries closed and path connected subgroups to
closed and path connected subgroups.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI (the Cartan decomposition on the group level).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace Equiv

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  (e : n ≃ p) (R : Type*) [Semiring R] [TopologicalSpace R]

/-- Reindexing invertible matrices is continuous. -/
theorem continuous_reindexGL : Continuous (e.reindexGL R) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · simp only [Function.comp_def, coe_reindexGL]
    exact Units.continuous_val.matrix_submatrix _ _
  · simp only [← map_inv, coe_reindexGL]
    exact Units.continuous_coe_inv.matrix_submatrix _ _

/-- Reindexing invertible matrices along an equivalence of index types, as a homeomorphism. -/
@[expose]
def reindexGLHomeomorph : GL n R ≃ₜ GL p R where
  toFun := e.reindexGL R
  invFun := e.symm.reindexGL R
  left_inv := e.reindexGL_symm_apply_reindexGL R
  right_inv := e.reindexGL_apply_symm_reindexGL R
  continuous_toFun := e.continuous_reindexGL R
  continuous_invFun := e.symm.continuous_reindexGL R

/-- The homeomorphism is reindexing. -/
@[simp]
theorem coe_reindexGLHomeomorph : ⇑(e.reindexGLHomeomorph R) = e.reindexGL R :=
  rfl

variable {e R}

/-- The reindexed image of a closed subgroup is closed. -/
theorem isClosed_map_reindexGL {H : Subgroup (GL n R)} (hH : IsClosed (H : Set (GL n R))) :
    IsClosed ((H.map (e.reindexGL R : GL n R →* GL p R) : Subgroup (GL p R)) : Set (GL p R)) := by
  rw [Subgroup.coe_map]
  exact (e.reindexGLHomeomorph R).isClosedMap _ hH

/-- The reindexed image of a path connected subgroup is path connected. -/
theorem pathConnectedSpace_map_reindexGL {H : Subgroup (GL n R)} [PathConnectedSpace H] :
    PathConnectedSpace (H.map (e.reindexGL R : GL n R →* GL p R)) := by
  refine Function.Surjective.pathConnectedSpace
    (f := fun h : H ↦ (⟨e.reindexGL R h, h, h.property, rfl⟩ :
      H.map (e.reindexGL R : GL n R →* GL p R)))
    ?_ (((e.continuous_reindexGL R).comp continuous_subtypeVal).subtype_mk _)
  rintro ⟨_, h, hh, rfl⟩
  exact ⟨⟨h, hh⟩, rfl⟩

end Equiv

namespace TauCeti

variable (n : ℕ)

/-- **The real symplectic group `Sp(2n, ℝ)` on `Fin (n + n)` is closed.** -/
theorem isClosed_GLSymplecticFin : IsClosed (GLSymplecticFin n ℝ : Set (GL (Fin (n + n)) ℝ)) := by
  rw [GLSymplecticFin_eq_map_reindexGL]
  exact Equiv.isClosed_map_reindexGL (isClosed_GLSymplectic (Fin n) ℝ)

/-- **The real symplectic group `Sp(2n, ℝ)` on `Fin (n + n)` is stable under the transpose.** -/
theorem star_mem_GLSymplecticFin {g : GL (Fin (n + n)) ℝ} (hg : g ∈ GLSymplecticFin n ℝ) :
    star g ∈ GLSymplecticFin n ℝ := by
  rw [GLSymplecticFin_eq_map_reindexGL] at hg ⊢
  exact GLSymplectic.star_mem_map_reindexGL hg

/-- **The real symplectic group `Sp(2n, ℝ)` on `Fin (n + n)` is path connected.** -/
instance instPathConnectedSpaceGLSymplecticFin : PathConnectedSpace (GLSymplecticFin n ℝ) := by
  have := Equiv.pathConnectedSpace_map_reindexGL (e := finSumFinEquiv (m := n) (n := n))
    (R := ℝ) (H := GLSymplectic (Fin n) ℝ)
  rw [← GLSymplecticFin_eq_map_reindexGL] at this
  exact this

/-- **The realification `C_ℝ` of `GL(n, ℂ)` on `Fin (n + n)`**: the realified complex general
linear group, reindexed along `Fin n ⊕ Fin n ≃ Fin (n + n)`; its elements are the invertible
real matrices commuting with the transported `J`
(`Matrix.GeneralLinearGroup.mem_map_reindexGL_range_realify_iff`). -/
def realifyFin : Subgroup (GL (Fin (n + n)) ℝ) :=
  (Matrix.GeneralLinearGroup.realify (Fin n) ℂ).range.map
    ((finSumFinEquiv (m := n) (n := n)).reindexGL ℝ : GL (Fin n ⊕ Fin n) ℝ →* GL (Fin (n + n)) ℝ)

/-- `C_ℝ` on `Fin (n + n)` is closed. -/
theorem isClosed_realifyFin : IsClosed (realifyFin n : Set (GL (Fin (n + n)) ℝ)) :=
  Equiv.isClosed_map_reindexGL (isClosed_range_realify (Fin n) ℂ)

/-- `C_ℝ` on `Fin (n + n)` is stable under the transpose. -/
theorem star_mem_realifyFin {g : GL (Fin (n + n)) ℝ} (hg : g ∈ realifyFin n) :
    star g ∈ realifyFin n :=
  star_mem_map_reindexGL_range_realify hg

/-- `C_ℝ` on `Fin (n + n)` is path connected. -/
instance instPathConnectedSpaceRealifyFin : PathConnectedSpace (realifyFin n) :=
  Equiv.pathConnectedSpace_map_reindexGL

namespace FiniteCartanMatrixModel

/-- **The real symplectic group `Sp(2n, ℝ)` is a global matrix-cover model of itself**, with `π`
the identity. -/
def symplectic : FiniteCartanMatrixModel (GLSymplecticFin n ℝ) :=
  ofSubgroup _ (isClosed_GLSymplecticFin n) (fun _ ↦ star_mem_GLSymplecticFin n) inferInstance

/-- **The realified `GL(n, ℂ)` is a global matrix-cover model of itself**, with `π` the
identity. -/
def realifiedGL : FiniteCartanMatrixModel (realifyFin n) :=
  ofSubgroup _ (isClosed_realifyFin n) (fun _ ↦ star_mem_realifyFin n) inferInstance

/-- **The maximal compact subgroup of `Sp(2n, ℝ)` is `U(n)`**: as a subgroup of `GL(2n, ℝ)`, the
compact subgroup `K = Sp(2n, ℝ) ∩ O(2n)` of the model is the reindexed realification of `U(n)`. -/
theorem map_subtype_symplectic_compactSubgroup :
    (symplectic n).compactSubgroup.map (GLSymplecticFin n ℝ).subtype =
      ((unitarySubgroup (GL (Fin n) ℂ)).map (Matrix.GeneralLinearGroup.realify (Fin n) ℂ)).map
        ((finSumFinEquiv (m := n) (n := n)).reindexGL ℝ :
          GL (Fin n ⊕ Fin n) ℝ →* GL (Fin (n + n)) ℝ) := by
  rw [← GLSymplectic.map_reindexGL_inf_unitarySubgroup, ← GLSymplecticFin_eq_map_reindexGL,
    inf_comm, ← Subgroup.subgroupOf_map_subtype]
  congr 1
  ext g
  rw [mem_compactSubgroup_iff, Subgroup.mem_subgroupOf]
  rfl

/-- **The maximal compact subgroup of the realified `GL(n, ℂ)` is `U(n)`**: as a subgroup of
`GL(2n, ℝ)`, the compact subgroup `K = C_ℝ ∩ O(2n)` of the model is the reindexed realification of
`U(n)`. -/
theorem map_subtype_realify_compactSubgroup :
    (realifiedGL n).compactSubgroup.map (realifyFin n).subtype =
      ((unitarySubgroup (GL (Fin n) ℂ)).map (Matrix.GeneralLinearGroup.realify (Fin n) ℂ)).map
        ((finSumFinEquiv (m := n) (n := n)).reindexGL ℝ :
          GL (Fin n ⊕ Fin n) ℝ →* GL (Fin (n + n)) ℝ) := by
  rw [← unitarySubgroup_inf_map_reindexGL_range_realify, ← Subgroup.subgroupOf_map_subtype]
  congr 1
  ext g
  rw [mem_compactSubgroup_iff]
  exact Iff.rfl

end FiniteCartanMatrixModel

end TauCeti
