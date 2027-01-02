/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.Geometry.Lie.RealReductive.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.LieGroup
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.LinearlyReductive.Basic
import TauCeti.Geometry.Lie.RealReductive.AlgebraicGroup
import TauCeti.Geometry.Lie.RealReductive.Conjugation
import TauCeti.Geometry.Lie.RestrictScalars
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real

/-!
# Real reductive groups of points at the infinite places

Let `G` be a smooth affine group over a field `K`. For an infinite place `w` of `K`, the group of
points `G(K_w)` is a real Lie group (`TauCeti.AdelicPoints.instLieGroupInfiniteLocalPoints`). If `G`
is linearly reductive, for instance connected and reductive
(`TauCeti.reductiveCommHopfAlgProperty.linearlyReductive`), it is real reductive
(`TauCeti.AdelicPoints.isRealReductive_infiniteLocalPoints`): the completion `K_w` is isomorphic to
`ℝ` or `ℂ`, and the real and complex points of linearly reductive groups are real reductive. In
particular this holds for `G = GL_n`
(`TauCeti.AdelicPoints.isRealReductive_infiniteLocalPoints_generalLinear`).
-/

public section

open NumberField

open scoped ContDiff Manifold NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

open PointTopology TauCeti.Lie

universe u v

/-- **The points of a linearly reductive group at an infinite place are a real reductive group.**
The group need not be connected. -/
theorem isRealReductive_infiniteLocalPoints {K : Type u} [Field K] {H : Type v} [CommRing H]
    [HopfAlgebra K H] [Algebra.Smooth K H] (hH : Coalgebra.IsLinearlyReductive.{u, v, u} K H)
    (w : InfinitePlace K) :
    IsRealReductive 𝓘(ℝ, ModelSpace K H w.Completion) (InfiniteLocalPoints K H w) := by
  obtain hw | hw := w.isReal_or_isComplex
  · let _ : Algebra K ℝ := (InfinitePlace.embedding_of_isReal hw).toAlgebra
    exact (isRealReductive_realPoints (I := 𝓘(ℝ, ModelSpace K H ℝ)) hH).congr
      (InfinitePlace.Completion.realContinuousAlgEquiv hw rfl).mapValueContinuousMulEquiv
  · let _ : Algebra K ℂ := w.embedding.toAlgebra
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
    let e' : w.Completion ≃A[K] ℂ :=
      { AlgEquiv.ofCommutes e fun x ↦ by
          rw [InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply,
            InfinitePlace.Completion.algebraMap_apply_eq_coe,
            InfinitePlace.Completion.extensionEmbedding_coe, RingHom.algebraMap_toAlgebra]
          simp with
        continuous_toFun :=
          (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).continuous
        continuous_invFun :=
          (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm.continuous }
    have : LieGroup 𝓘(ℝ, ModelSpace K H ℂ) ω (WithConv (H →ₐ[K] ℂ)) :=
      LieGroup.restrictScalars_self ℝ (𝕜 := ℂ)
    exact (isRealReductive_complexPoints (I := 𝓘(ℝ, ModelSpace K H ℂ)) hH).congr
      e'.mapValueContinuousMulEquiv.symm

/-- **The points of `GL_n` at an infinite place are a real reductive group.** -/
theorem isRealReductive_infiniteLocalPoints_generalLinear {K : Type*} [Field K] (n : ℕ)
    (w : InfinitePlace K) :
    IsRealReductive 𝓘(ℝ, ModelSpace K (GeneralLinear.coordinateHopfAlgebra K n) w.Completion)
      (InfiniteLocalPoints K (GeneralLinear.coordinateHopfAlgebra K n) w) :=
  have : CharZero K := (w.embedding.charZero_iff w.embedding.injective).2 inferInstance
  isRealReductive_infiniteLocalPoints (GeneralLinear.isLinearlyReductive_coordinateHopfAlgebra K n)
    w

end TauCeti.AdelicPoints
