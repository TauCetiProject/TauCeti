/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Connected
public import TauCeti.Analysis.Matrix.SymplecticGroup.Connected
public import TauCeti.Topology.Algebra.SymplecticGroup

/-!
# The real symplectic group and the realified `GL(n, ℂ)` as global matrix-cover models

Two closed subgroups of `GL(2n, ℝ)`, written on the index type `Fin (n + n)`, are global
matrix-cover models of themselves (`TauCeti.FiniteCartanMatrixModel.ofSubgroup`, `π` the
identity):

* the real symplectic group `Sp(2n, ℝ)`, `TauCeti.GLSymplecticFin n ℝ`
  (`TauCeti.FiniteCartanMatrixModel.symplectic`);
* the realification `C_ℝ` of `GL(n, ℂ)`, the invertible real matrices commuting with
  `TauCeti.JFin` (`TauCeti.realifyRangeFin`, `TauCeti.FiniteCartanMatrixModel.realifiedGL`).

Both are closed (`TauCeti.isClosed_GLSymplecticFin`, `TauCeti.isClosed_realifyRangeFin`), stable
under the transpose (`TauCeti.star_mem_GLSymplecticFin`, `TauCeti.star_mem_realifyRangeFin`) and
path connected (`TauCeti.instPathConnectedSpaceGLSymplecticFin`,
`TauCeti.instPathConnectedSpaceRealifyRangeFin`), so they have finitely many components.
Their maximal compact subgroup `K_H = H ∩ O(2n)` is the standard realification of `U(n)`
(`TauCeti.FiniteCartanMatrixModel.map_subtype_compactSubgroup_symplectic`,
`TauCeti.FiniteCartanMatrixModel.map_subtype_compactSubgroup_realifiedGL`). These are the two
matrix applications of the Cartan decomposition of a global model.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI (the Cartan decomposition on the group level).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.FiniteCartanMatrixModel

variable (n : ℕ)

/-- **The real symplectic group `Sp(2n, ℝ)` is a global matrix-cover model of itself**, with `π`
the identity. The body is exposed so that the size `(symplectic n).N` reduces to `n + n`, which
lets the coordinates in `𝔭_H` be compared with `Fin (n + n)` matrices. -/
@[expose] def symplectic : FiniteCartanMatrixModel (GLSymplecticFin n ℝ) :=
  ofSubgroup _ (isClosed_GLSymplecticFin ℝ n) (fun _ ↦ star_mem_GLSymplecticFin) inferInstance

/-- Unfolding `TauCeti.FiniteCartanMatrixModel.symplectic`. -/
theorem symplectic_def :
    symplectic n =
      ofSubgroup _ (isClosed_GLSymplecticFin ℝ n) (fun _ ↦ star_mem_GLSymplecticFin)
        inferInstance :=
  (rfl)

/-- **The realified `GL(n, ℂ)` is a global matrix-cover model of itself**, with `π` the
identity. The body is exposed so that the size `(realifiedGL n).N` reduces to `n + n`, which lets
the coordinates in `𝔭_H` be compared with `Fin (n + n)` matrices. -/
@[expose] def realifiedGL : FiniteCartanMatrixModel (realifyRangeFin n) :=
  ofSubgroup _ (isClosed_realifyRangeFin n) (fun _ ↦ star_mem_realifyRangeFin) inferInstance

/-- Unfolding `TauCeti.FiniteCartanMatrixModel.realifiedGL`. -/
theorem realifiedGL_def :
    realifiedGL n =
      ofSubgroup _ (isClosed_realifyRangeFin n) (fun _ ↦ star_mem_realifyRangeFin)
        inferInstance :=
  (rfl)

/-- **The maximal compact subgroup of `Sp(2n, ℝ)` is `U(n)`**: as a subgroup of `GL(2n, ℝ)`, the
compact subgroup `K = Sp(2n, ℝ) ∩ O(2n)` of the model is the reindexed realification of `U(n)`. -/
theorem map_subtype_compactSubgroup_symplectic :
    (symplectic n).compactSubgroup.map (GLSymplecticFin n ℝ).subtype =
      ((unitarySubgroup (GL (Fin n) ℂ)).map (Matrix.GeneralLinearGroup.realify (Fin n) ℂ)).map
        ((finSumFinEquiv (m := n) (n := n)).reindexGL ℝ :
          GL (Fin n ⊕ Fin n) ℝ →* GL (Fin (n + n)) ℝ) := by
  rw [symplectic_def, map_subtype_compactSubgroup_ofSubgroup, inf_comm,
    GLSymplecticFin_eq_map_reindexGL, GLSymplectic.map_reindexGL_inf_unitarySubgroup]

/-- **The maximal compact subgroup of the realified `GL(n, ℂ)` is `U(n)`**: as a subgroup of
`GL(2n, ℝ)`, the compact subgroup `K = C_ℝ ∩ O(2n)` of the model is the reindexed realification of
`U(n)`. -/
theorem map_subtype_compactSubgroup_realifiedGL :
    (realifiedGL n).compactSubgroup.map (realifyRangeFin n).subtype =
      ((unitarySubgroup (GL (Fin n) ℂ)).map (Matrix.GeneralLinearGroup.realify (Fin n) ℂ)).map
        ((finSumFinEquiv (m := n) (n := n)).reindexGL ℝ :
          GL (Fin n ⊕ Fin n) ℝ →* GL (Fin (n + n)) ℝ) := by
  rw [realifiedGL_def, map_subtype_compactSubgroup_ofSubgroup, realifyRangeFin_def,
    unitarySubgroup_inf_map_reindexGL_range_realify]

end TauCeti.FiniteCartanMatrixModel
