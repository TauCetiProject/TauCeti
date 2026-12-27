/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Geometry.Lie.SpecialLinear.RealEmbedding
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Classical
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# The special linear group as a global matrix-cover model

The inclusion of `SL(m, ℝ)` into `GL(m, ℝ)` is an isomorphism of topological groups onto a closed
transpose-stable subgroup with finitely many connected components
(`Subgroup.isSelfAdjointLinearGroup_range_toGL`). So, for any finite index type `m`, numbering the
rows and columns by `e : m ≃ Fin N` gives a global matrix-cover model of `SL(m, ℝ)`
(`TauCeti.FiniteCartanMatrixModel.specialLinearOfEquiv`). For `m = Fin n` and the identity it is the
inclusion itself (`TauCeti.FiniteCartanMatrixModel.specialLinear`).

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI (the Cartan decomposition on the group level).
-/

public section

noncomputable section

open Matrix Matrix.SpecialLinearGroup

namespace TauCeti.FiniteCartanMatrixModel

/-- **The matrix model of `SL(m, ℝ)`** given by its inclusion into `GL(m, ℝ)`, with rows and columns
numbered by `e : m ≃ Fin N`. It is reducible so that `(specialLinearOfEquiv e).N` is `N` for
instance search and coercions. -/
@[expose, reducible]
def specialLinearOfEquiv {m : Type*} [Fintype m] [DecidableEq m] {N : ℕ} (e : m ≃ Fin N) :
    FiniteCartanMatrixModel (SpecialLinearGroup m ℝ) :=
  let f : SpecialLinearGroup m ℝ →ₜ* GL (Fin N) ℝ :=
    (ContinuousMonoidHom.ofClass (GeneralLinearGroup.reindexContinuousMulEquiv ℝ e)).comp
      toGLContinuousMonoidHom
  have hf : ⇑f = e.reindexGL ℝ ∘ SpecialLinearGroup.toGL := by
    rw [← GeneralLinearGroup.coe_reindexContinuousMulEquiv, ← coe_toGLContinuousMonoidHom]
    exact ContinuousMonoidHom.coe_comp _ _
  have hemb : Topology.IsEmbedding f := by
    rw [hf, ← GeneralLinearGroup.coe_reindexContinuousMulEquiv]
    exact (GeneralLinearGroup.reindexContinuousMulEquiv ℝ e).toHomeomorph.isEmbedding.comp
      isEmbedding_toGL
  have h : (f : SpecialLinearGroup m ℝ →* GL (Fin N) ℝ).range.IsSelfAdjointLinearGroup := by
    convert (Subgroup.isSelfAdjointLinearGroup_range_toGL m).map_reindexGL e
    rw [MonoidHom.map_range]
    exact congrArg MonoidHom.range (DFunLike.coe_injective hf)
  ofContinuousMulEquiv (f.equivRangeOfIsEmbedding hemb) h.isClosed h.star_mem
    h.finite_connectedComponents

/-- The covering homomorphism of the model of `SL(m, ℝ)` is the inclusion into `GL(m, ℝ)`, followed
by the reindexing along `e`. -/
theorem coe_specialLinearOfEquiv_π {m : Type*} [Fintype m] [DecidableEq m] {N : ℕ} (e : m ≃ Fin N)
    (g : SpecialLinearGroup m ℝ) :
    ((specialLinearOfEquiv e).π g : GL (Fin N) ℝ) =
      e.reindexGL ℝ (SpecialLinearGroup.toGL g) := by
  refine (congrArg Subtype.val (ContinuousMonoidHom.equivRangeOfIsEmbedding_apply _ _ g)).trans ?_
  rw [← GeneralLinearGroup.coe_reindexContinuousMulEquiv, ← coe_toGLContinuousMonoidHom]
  exact congrFun (ContinuousMonoidHom.coe_comp _ _) g

/-- **The matrix model of `SL(n, ℝ)`** given by its inclusion into `GL(n, ℝ)`. -/
abbrev specialLinear (n : ℕ) : FiniteCartanMatrixModel (SpecialLinearGroup (Fin n) ℝ) :=
  specialLinearOfEquiv (.refl (Fin n))

/-- The covering homomorphism of the model of `SL(n, ℝ)` is the inclusion into `GL(n, ℝ)`. -/
theorem coe_specialLinear_π (n : ℕ) (g : SpecialLinearGroup (Fin n) ℝ) :
    ((specialLinear n).π g : GL (Fin n) ℝ) = SpecialLinearGroup.toGL g := by
  rw [coe_specialLinearOfEquiv_π]
  exact Units.ext (by rw [Equiv.coe_reindexGL, Equiv.refl_symm, Equiv.coe_refl, submatrix_id_id])

end TauCeti.FiniteCartanMatrixModel
