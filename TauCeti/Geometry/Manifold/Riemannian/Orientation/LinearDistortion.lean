/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearDistortion.HilbertSchmidt
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Linear distortions on the tangent spaces of a Euclidean space

The tangent spaces of a finite-dimensional real inner product space `V` are isometric to `V`, and
the isometry carries the constant orientation of `V` given by an orientation `o` to `o`. So the
outer, inner and Hilbert–Schmidt distortions of a linear map between tangent spaces of two such
spaces are its distortions as a map between the spaces. This computes the pointwise distortions of a
map of Euclidean spaces from its derivative.

## Main results

* `TauCeti.Manifold.Orientation.orientedJacobian_fromTangentSpaceₗᵢ`: the isometry of a tangent
  space of `V` with `V` has oriented Jacobian one.
* `TauCeti.Manifold.Orientation.outerDistortion_orientationAt_model`,
  `TauCeti.Manifold.Orientation.innerDistortion_orientationAt_model`,
  `TauCeti.Manifold.Orientation.hilbertSchmidtDistortion_orientationAt_model`: distortions on
  tangent spaces are distortions on the spaces.
-/

public section

open Bundle Module
open scoped Manifold

namespace TauCeti.Manifold.Orientation

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (finrank ℝ V = n)] [Fact (finrank ℝ W = n)]

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [Fact (finrank ℝ W = n)] in
/-- For a constant orientation of `V`, the isometry of a tangent space of `V` with `V` has oriented
Jacobian one. -/
theorem orientedJacobian_fromTangentSpaceₗᵢ (o : _root_.Orientation ℝ V (Fin n))
    (hV : Fintype.card (Fin n) = finrank ℝ V) (x : V) :
    letI := (model (I := 𝓘(ℝ, V)) o hV).fact_finrank_tangentSpace x
    ((model (I := 𝓘(ℝ, V)) o hV).orientationAt x).orientedJacobian o
      (fromTangentSpaceₗᵢ x : TangentSpace 𝓘(ℝ, V) x →ₗ[ℝ] V) = 1 := by
  let := (model (I := 𝓘(ℝ, V)) o hV).fact_finrank_tangentSpace x
  refine _root_.Orientation.orientedJacobian_linearIsometryEquiv_of_map_eq _ o _ ?_
  rw [fromTangentSpaceₗᵢ_toLinearEquiv]
  -- The two sides of this step differ only by the type synonym `TangentSpace 𝓘(ℝ, V) x = V`.
  exact map_orientationAt_model o hV x

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Read on tangent spaces or on the spaces themselves, a linear map has the same values. -/
private theorem fromTangentSpaceₗᵢ_comp (x : V) (y : W) (A : V →ₗ[ℝ] W) :
    (fromTangentSpaceₗᵢ y).toLinearIsometry.toLinearMap ∘ₗ
        (A : TangentSpace 𝓘(ℝ, V) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, W) y) =
      A ∘ₗ (fromTangentSpaceₗᵢ x : TangentSpace 𝓘(ℝ, V) x →ₗ[ℝ] V) :=
  -- Both isometries are the identity on vectors, because `TangentSpace` is a type synonym.
  LinearMap.ext fun v ↦ (fromTangentSpaceₗᵢ_apply y _).trans
    (congrArg A (fromTangentSpaceₗᵢ_apply x v).symm)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- A quantity of linear maps between tangent spaces agrees with a quantity of linear maps between
the spaces, if both are read from one quantity `q` of maps from a tangent space to a space by
composing with the isometries of the tangent spaces with the spaces. -/
private theorem eq_of_comp_fromTangentSpaceₗᵢ {α : Type*} {x : V} {y : W}
    {qT : (TangentSpace 𝓘(ℝ, V) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, W) y) → α}
    (q : (TangentSpace 𝓘(ℝ, V) x →ₗ[ℝ] W) → α) {qV : (V →ₗ[ℝ] W) → α}
    (hT : ∀ B, q ((fromTangentSpaceₗᵢ y).toLinearIsometry.toLinearMap ∘ₗ B) = qT B)
    (hV : ∀ B, q (B ∘ₗ (fromTangentSpaceₗᵢ x : TangentSpace 𝓘(ℝ, V) x →ₗ[ℝ] V)) = qV B)
    (A : V →ₗ[ℝ] W) : qT A = qV A :=
  (hT A).symm.trans <| (congrArg q (fromTangentSpaceₗᵢ_comp x y A)).trans (hV A)

/-- For constant orientations of two inner product spaces, the outer distortion of a linear map
between tangent spaces is its outer distortion as a map between the spaces themselves. -/
theorem outerDistortion_orientationAt_model (o : _root_.Orientation ℝ V (Fin n))
    (o' : _root_.Orientation ℝ W (Fin n)) (hV : Fintype.card (Fin n) = finrank ℝ V)
    (hW : Fintype.card (Fin n) = finrank ℝ W) (x : V) (y : W) (A : V →ₗ[ℝ] W) :
    letI := (model (I := 𝓘(ℝ, V)) o hV).fact_finrank_tangentSpace x
    letI := (model (I := 𝓘(ℝ, W)) o' hW).fact_finrank_tangentSpace y
    ((model (I := 𝓘(ℝ, V)) o hV).orientationAt x).outerDistortion
      ((model (I := 𝓘(ℝ, W)) o' hW).orientationAt y)
        (A : TangentSpace 𝓘(ℝ, V) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, W) y) = o.outerDistortion o' A := by
  let := (model (I := 𝓘(ℝ, V)) o hV).fact_finrank_tangentSpace x
  let := (model (I := 𝓘(ℝ, W)) o' hW).fact_finrank_tangentSpace y
  exact eq_of_comp_fromTangentSpaceₗᵢ
    (((model (I := 𝓘(ℝ, V)) o hV).orientationAt x).outerDistortion o')
    (_root_.Orientation.outerDistortion_linearIsometry_comp _ _ o' _
      (orientedJacobian_fromTangentSpaceₗᵢ o' hW y))
    (_root_.Orientation.outerDistortion_comp_linearIsometryEquiv _ _ _ _
      (orientedJacobian_fromTangentSpaceₗᵢ o hV x)) A

/-- For constant orientations of two inner product spaces, the inner distortion of a linear map
between tangent spaces is its inner distortion as a map between the spaces themselves. -/
theorem innerDistortion_orientationAt_model (o : _root_.Orientation ℝ V (Fin n))
    (o' : _root_.Orientation ℝ W (Fin n)) (hV : Fintype.card (Fin n) = finrank ℝ V)
    (hW : Fintype.card (Fin n) = finrank ℝ W) (x : V) (y : W) (A : V →ₗ[ℝ] W) :
    letI := (model (I := 𝓘(ℝ, V)) o hV).fact_finrank_tangentSpace x
    letI := (model (I := 𝓘(ℝ, W)) o' hW).fact_finrank_tangentSpace y
    ((model (I := 𝓘(ℝ, V)) o hV).orientationAt x).innerDistortion
      ((model (I := 𝓘(ℝ, W)) o' hW).orientationAt y)
        (A : TangentSpace 𝓘(ℝ, V) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, W) y) = o.innerDistortion o' A := by
  let := (model (I := 𝓘(ℝ, V)) o hV).fact_finrank_tangentSpace x
  let := (model (I := 𝓘(ℝ, W)) o' hW).fact_finrank_tangentSpace y
  exact eq_of_comp_fromTangentSpaceₗᵢ
    (((model (I := 𝓘(ℝ, V)) o hV).orientationAt x).innerDistortion o')
    (_root_.Orientation.innerDistortion_linearIsometry_comp _ _ o' _
      (orientedJacobian_fromTangentSpaceₗᵢ o' hW y))
    (_root_.Orientation.innerDistortion_comp_linearIsometryEquiv _ _ _ _
      (orientedJacobian_fromTangentSpaceₗᵢ o hV x)) A

/-- For constant orientations of two inner product spaces, the Hilbert–Schmidt distortion of a
linear map between tangent spaces is its Hilbert–Schmidt distortion as a map between the spaces
themselves. -/
theorem hilbertSchmidtDistortion_orientationAt_model (o : _root_.Orientation ℝ V (Fin n))
    (o' : _root_.Orientation ℝ W (Fin n)) (hV : Fintype.card (Fin n) = finrank ℝ V)
    (hW : Fintype.card (Fin n) = finrank ℝ W) (x : V) (y : W) (A : V →ₗ[ℝ] W) :
    letI := (model (I := 𝓘(ℝ, V)) o hV).fact_finrank_tangentSpace x
    letI := (model (I := 𝓘(ℝ, W)) o' hW).fact_finrank_tangentSpace y
    ((model (I := 𝓘(ℝ, V)) o hV).orientationAt x).hilbertSchmidtDistortion
      ((model (I := 𝓘(ℝ, W)) o' hW).orientationAt y)
        (A : TangentSpace 𝓘(ℝ, V) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, W) y) =
      o.hilbertSchmidtDistortion o' A := by
  let := (model (I := 𝓘(ℝ, V)) o hV).fact_finrank_tangentSpace x
  let := (model (I := 𝓘(ℝ, W)) o' hW).fact_finrank_tangentSpace y
  exact eq_of_comp_fromTangentSpaceₗᵢ
    (((model (I := 𝓘(ℝ, V)) o hV).orientationAt x).hilbertSchmidtDistortion o')
    (_root_.Orientation.hilbertSchmidtDistortion_linearIsometry_comp _ _ o' _
      (orientedJacobian_fromTangentSpaceₗᵢ o' hW y))
    (_root_.Orientation.hilbertSchmidtDistortion_comp_linearIsometryEquiv _ _ _ _
      (orientedJacobian_fromTangentSpaceₗᵢ o hV x)) A

end TauCeti.Manifold.Orientation
