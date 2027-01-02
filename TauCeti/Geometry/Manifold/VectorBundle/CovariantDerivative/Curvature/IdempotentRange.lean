/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.IdempotentRange
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Summand
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The curvature of the connection on the range of a family of projections

Let `p` be a smooth family of idempotents of a vector space `F` over a real manifold. The
connection `p ∘ d` on the range bundle of `p` (`TauCeti.rangeConnection`) is induced from the
trivial connection, which is flat, so its curvature is the commutator term of
`CovariantDerivative.curvatureTensor_summand`:

`R(u, v) a = p (dp(u) (dp(v) a) - dp(v) (dp(u) a))`.

## Main results

* `TauCeti.coe_curvatureTensor_rangeConnection`: the curvature of `p ∘ d` is `p [dp, dp]`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience,
  1969, Chapter VII, §4 (the equations of Gauss and Codazzi, for submanifolds).
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold I ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜' F]
  [IsScalarTower ℝ 𝕜' F] [CompleteSpace F] [FiniteDimensional ℝ F] {p : B → F →L[𝕜'] F}
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜' F']
  [IsScalarTower ℝ 𝕜' F'] [FiniteDimensional ℝ F']

omit [FiniteDimensional ℝ EB] [T2Space B] [FiniteDimensional ℝ F'] in
/-- The derivative of `ι ρ = p` for the connection induced on endomorphisms of the trivial bundle
is the derivative of `p`, on vectors. -/
private theorem hom_rangeInclusion_comp_rangeRetraction_apply
    (hp : ContMDiff I 𝓘(ℝ, F →L[𝕜'] F) ∞ p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) (x : B) (v : TangentSpace I x) (w : F) :
    (CovariantDerivative.trivial (I := I) (M := B) F).hom
        (CovariantDerivative.trivial (I := I) (M := B) F)
        (fun y ↦ (rangeInclusion ℝ p y).comp (rangeRetraction ℝ p y)) x v w =
      mvfderiv I (fun y ↦ p y w) x v := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
  have hP := (contMDiff_rangeInclusion hp hidem hF').clm_bundle_comp
    (contMDiff_rangeRetraction hp hidem hF')
  have : IsManifold I 1 B := .of_le (n := ∞) (by simp)
  refine (CovariantDerivative.hom_apply (CovariantDerivative.trivial (I := I) (M := B) F)
    (CovariantDerivative.trivial (I := I) (M := B) F) (hP.mdifferentiable (by simp) x)
    (Bundle.Trivial.mdifferentiableAt_mk_const w) v).trans ?_
  have hcomp : (fun y : B ↦ (rangeInclusion ℝ p y).comp (rangeRetraction ℝ p y) w) =
      fun y ↦ p y w := by
    funext y
    rw [rangeInclusion_comp_rangeRetraction, ContinuousLinearMap.coe_restrictScalars']
  rw [CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply, mvfderiv_const, hcomp]
  simp

/-- **The curvature of the connection `p ∘ d`** on the range bundle of a smooth family `p` of
idempotents is `R(u, v) a = p (dp(u) (dp(v) a) - dp(v) (dp(u) a))`, where `dp(v) w` is the
derivative of `y ↦ p y w` along `v`. -/
theorem coe_curvatureTensor_rangeConnection
    (hp : ContMDiff I 𝓘(ℝ, F →L[𝕜'] F) ∞ p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) (x : B) (u v : TangentSpace I x)
    (a : (p x).range) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
    let _ := rangeContMDiffVectorBundle hp hidem hF'
    haveI : IsManifold I 1 B := .of_le (n := ∞) (by simp)
    haveI hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    haveI : CovariantDerivative.ContMDiffCovariantDerivative (rangeConnection hp hidem hF' hn) ∞ :=
      contMDiffCovariantDerivative_rangeConnection (n := ∞) hp hidem hF'
    ((rangeConnection hp hidem hF' hn).curvatureTensor x u v a : F) =
      p x (mvfderiv I (fun y ↦ p y (mvfderiv I (fun z ↦ p z (a : F)) x v)) x u -
        mvfderiv I (fun y ↦ p y (mvfderiv I (fun z ↦ p z (a : F)) x u)) x v) := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
  let _ := rangeContMDiffVectorBundle hp hidem hF'
  have : IsManifold I 1 B := .of_le (n := ∞) (by simp)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have : CovariantDerivative.ContMDiffCovariantDerivative (rangeConnection hp hidem hF' hn) ∞ :=
    contMDiffCovariantDerivative_rangeConnection (n := ∞) hp hidem hF'
  dsimp only
  -- Read the connection as the one induced on a summand of the trivial bundle.
  let D : CovariantDerivative I F' (fun x ↦ (p x).range) :=
    (CovariantDerivative.trivial (I := I) (M := B) F).summand
      (rangeInclusion ℝ p) (rangeRetraction ℝ p)
      ((contMDiff_rangeInclusion hp hidem hF').mdifferentiable hn)
      (fun x ↦ LinearMap.IsIdempotentElem.rangeRestrict_coe
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap (hidem x)))
  have hD : rangeConnection hp hidem hF' hn = D := rangeConnection_eq_summand hp hidem hF' hn
  have : CovariantDerivative.ContMDiffCovariantDerivative D ∞ := by
    rw [← hD]
    infer_instance
  rw [CovariantDerivative.curvatureTensor_congr (rangeConnection hp hidem hF' hn) (cov' := D)
    (fun σ _ y ↦ by rw [hD])]
  refine (congrArg Subtype.val (CovariantDerivative.curvatureTensor_summand
    (CovariantDerivative.trivial (I := I) (M := B) F) (contMDiff_rangeInclusion hp hidem hF')
    (contMDiff_rangeRetraction hp hidem hF')
    (fun x ↦ LinearMap.IsIdempotentElem.rangeRestrict_coe
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap (hidem x))) x u v a)).trans ?_
  -- The trivial connection is flat, so only the commutator of the derivatives of `p` remains.
  rw [CovariantDerivative.curvatureTensor_trivial, LinearMap.zero_apply, LinearMap.zero_apply,
    LinearMap.zero_apply, zero_add, coe_rangeRetraction_apply, rangeInclusion_apply]
  simp only [hom_rangeInclusion_comp_rangeRetraction_apply hp hidem hF']

end TauCeti
