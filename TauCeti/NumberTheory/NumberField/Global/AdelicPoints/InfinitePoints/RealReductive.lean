/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
public import TauCeti.Geometry.Lie.RealReductive.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Smooth
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.LieGroup
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Topology
import TauCeti.Analysis.Matrix.Cartan.Closed.Conjugation
import TauCeti.Analysis.Matrix.Cartan.Closed.GeneralLinear
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Unique

/-!
# Real reductive groups of points at the infinite places

Let `G` be a smooth affine group over a field `K`. For an infinite place `w` of `K`, the group of
points `G(K_w)` is a real Lie group (`TauCeti.AdelicPoints.instLieGroupInfiniteLocalPoints`). For
`G = GL_n` it is real reductive
(`TauCeti.AdelicPoints.isRealReductive_infiniteLocalPoints_generalLinear`): it is isomorphic to
`GL(n, ℝ)` or `GL(n, ℂ)`, since `K_w` is isomorphic to `ℝ` or `ℂ`. For `G = 𝔾ₘ` it is real reductive
as well (`TauCeti.AdelicPoints.isRealReductive_infiniteLocalPoints_multiplicativeGroup`), because
`𝔾ₘ(K_w) = K_wˣ = GL_1(K_w)`.
-/

public section

open NumberField Matrix Matrix.GeneralLinearGroup

open scoped ContDiff LaurentPolynomial Manifold NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

open PointTopology TauCeti.Lie

/-- **The points of `GL_n` at an infinite place are a real reductive group.** -/
theorem isRealReductive_infiniteLocalPoints_generalLinear {K : Type*} [Field K] (n : ℕ)
    (w : InfinitePlace K) :
    IsRealReductive 𝓘(ℝ, ModelSpace K (GeneralLinear.coordinateHopfAlgebra K n) w.Completion)
      (InfiniteLocalPoints K (GeneralLinear.coordinateHopfAlgebra K n) w) := by
  have h (𝕜 : Type) [RCLike 𝕜] (e : w.Completion ≃+* 𝕜) (he : Isometry e) :
      Nonempty (FiniteCartanMatrixModel
        (InfiniteLocalPoints K (GeneralLinear.coordinateHopfAlgebra K n) w)) :=
    ⟨(FiniteCartanMatrixModel.generalLinearRealify (Fin n) 𝕜).congr
      ((GeneralLinear.pointsContinuousMulEquiv n).trans (mapContinuousMulEquiv (Fin n) e
        he.continuous (he.right_inv e.apply_symm_apply).continuous)).symm⟩
  refine isRealReductive_iff_nonempty_finiteCartanMatrixModel.2 ?_
  obtain hw | hw := w.isReal_or_isComplex
  · refine h ℝ (InfinitePlace.Completion.ringEquivRealOfIsReal hw) ?_
    rw [funext (InfinitePlace.Completion.ringEquivRealOfIsReal_apply hw)]
    exact InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw
  · refine h ℂ (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw) ?_
    rw [funext (InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply hw)]
    exact InfinitePlace.Completion.isometry_extensionEmbedding w

/-- **The points of `𝔾ₘ` at an infinite place are a real reductive group.** -/
theorem isRealReductive_infiniteLocalPoints_multiplicativeGroup {K : Type*} [Field K]
    (w : InfinitePlace K) :
    IsRealReductive 𝓘(ℝ, ModelSpace K K[T;T⁻¹] w.Completion)
      (InfiniteLocalPoints K K[T;T⁻¹] w) := by
  obtain ⟨M⟩ := isRealReductive_iff_nonempty_finiteCartanMatrixModel.1
    (isRealReductive_infiniteLocalPoints_generalLinear 1 w)
  exact isRealReductive_iff_nonempty_finiteCartanMatrixModel.2
    ⟨M.congr (((GeneralLinear.pointsContinuousMulEquiv 1).trans
      (uniqueContinuousMulEquiv (Fin 1) w.Completion)).trans
        (MultiplicativeGroup.pointsContinuousMulEquiv K w.Completion).symm)⟩

end TauCeti.AdelicPoints
