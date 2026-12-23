/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Geometry.Lie.SpecialLinear.RealEmbedding
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Classical

/-!
# The special linear group as a global matrix-cover model

The inclusion of `SL(n, ℝ)` into `GL(n, ℝ)` is an isomorphism of topological groups onto a closed
transpose-stable subgroup with finitely many connected components
(`Subgroup.isSelfAdjointLinearGroup_range_toGL`), so it is a global matrix-cover model of
`SL(n, ℝ)` (`TauCeti.FiniteCartanMatrixModel.specialLinear`).

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI (the Cartan decomposition on the group level).
-/

public section

noncomputable section

open Matrix Matrix.SpecialLinearGroup

namespace TauCeti.FiniteCartanMatrixModel

/-- **The matrix model of `SL(n, ℝ)`** given by its inclusion into `GL(n, ℝ)`. It is reducible so
that `(specialLinear n).N` is `n` for instance search and coercions. -/
@[expose, reducible]
def specialLinear (n : ℕ) : FiniteCartanMatrixModel (SpecialLinearGroup (Fin n) ℝ) :=
  have h : ((toGLContinuousMonoidHom : SpecialLinearGroup (Fin n) ℝ →ₜ* GL (Fin n) ℝ) :
      SpecialLinearGroup (Fin n) ℝ →* GL (Fin n) ℝ).range.IsSelfAdjointLinearGroup := by
    convert Subgroup.isSelfAdjointLinearGroup_range_toGL (Fin n)
    exact DFunLike.coe_injective coe_toGLContinuousMonoidHom
  have hemb : Topology.IsEmbedding
      (toGLContinuousMonoidHom : SpecialLinearGroup (Fin n) ℝ →ₜ* GL (Fin n) ℝ) := by
    rw [coe_toGLContinuousMonoidHom]
    exact isEmbedding_toGL
  ofContinuousMulEquiv (toGLContinuousMonoidHom.equivRangeOfIsEmbedding hemb)
    h.isClosed h.star_mem h.finite_connectedComponents

/-- The covering homomorphism of the model of `SL(n, ℝ)` is the inclusion into `GL(n, ℝ)`. -/
theorem coe_specialLinear_π (n : ℕ) (g : SpecialLinearGroup (Fin n) ℝ) :
    ((specialLinear n).π g : GL (Fin n) ℝ) = SpecialLinearGroup.toGL g :=
  (congrArg Subtype.val (ContinuousMonoidHom.equivRangeOfIsEmbedding_apply _ _ g)).trans
    (congrFun coe_toGLContinuousMonoidHom g)

end TauCeti.FiniteCartanMatrixModel
