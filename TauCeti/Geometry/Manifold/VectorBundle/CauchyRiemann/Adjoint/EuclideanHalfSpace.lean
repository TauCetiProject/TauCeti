/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.EuclideanHalfSpace
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Adjoint
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Green's formula in the flat upper half-plane model

The normal-first coordinates on the closed Euclidean half-plane have outward unit
normal `-e₀` on the real axis. Thus the formal-adjoint pairing equals the bulk
pairing plus the boundary pairing with the first coordinate vector.
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti.IsRealCauchyRiemannOperator

local notation "S" => EuclideanHalfSpace (1 + 1)
local notation "I₂" => 𝓡∂ (1 + 1)
local notation "E₂" => EuclideanSpace ℝ (Fin (1 + 1))

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : S → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I₂]
  [IsContMDiffRiemannianBundle I₂ ∞ G W]
  {J : SmoothAlmostComplexStructure I₂ S}
  {D : (Π x : S, W x) → Π x : S, TangentSpace I₂ x →L[ℝ] W x}
  (hD : IsRealCauchyRiemannOperator G J D) {cov : _root_.CovariantDerivative I₂ G W}
  [ContMDiffCovariantDerivative cov ∞]
  {η : Π x : S, TangentSpace I₂ x →L[ℝ] W x} {ξ : Π x : S, W x}

/-- **Green's formula on the closed Euclidean half-plane.** The outward normal is
the negative first coordinate vector. With the first coordinate increasing into
the half-plane, the formal-adjoint pairing equals the bulk pairing plus the trace
pairing with that coordinate vector. -/
theorem integral_inner_formalAdjoint_euclideanHalfSpace (hcov : cov.IsMetricCompatible)
    (hDs : ContMDiffCovariantDerivativeOn G ∞ D univ)
    (hJ : ∀ x (v w : TangentSpace I₂ x), ⟪J x v, J x w⟫ = ⟪v, w⟫)
    (hW : ∀ x (v w : W x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hη : ContMDiff I₂ ((I₂).prod 𝓘(ℝ, E₂ →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (E₂ →L[ℝ] G) (E := fun y ↦ TangentSpace I₂ y →L[ℝ] W y) x (η x)))
    (hη01 : ∀ x, J.IsZeroOneForm (η x)) (hξ : CMDiff ∞ (T% ξ))
    (hξc : IsCompact (closure {x | ξ x ≠ 0})) :
    (∫ x, ⟪hD.formalAdjoint cov η x, ξ x⟫ ∂riemannianVolume I₂ S) =
      (∫ x, (η x).hilbertSchmidtInner (D ξ x) ∂riemannianVolume I₂ S) +
        ∫ q : (I₂).boundary S, ⟪η (q : S) (EuclideanSpace.single 0 1), ξ q⟫
          ∂halfSpaceBoundaryVolume (n := 1) (M := S) := by
  have hnormal :
      (fun q : (I₂).boundary S ↦ ⟪η (q : S) (outwardUnitNormal q), ξ q⟫) =
        fun q : (I₂).boundary S ↦ -⟪η (q : S) (EuclideanSpace.single 0 1), ξ q⟫ := by
    funext q
    let e : TangentSpace I₂ (q : S) := EuclideanSpace.single 0 1
    have he : outwardUnitNormal q = -e := outwardUnitNormal_euclideanHalfSpace q
    change ⟪η (q : S) (outwardUnitNormal q), ξ q⟫ = -⟪η (q : S) e, ξ q⟫
    rw [he, map_neg, inner_neg_left]
  rw [hD.integral_inner_formalAdjoint_eq_sub_boundary hcov hDs hJ hW hη hη01 hξ hξc,
    hnormal, integral_neg, sub_neg_eq_add]

end TauCeti.IsRealCauchyRiemannOperator
