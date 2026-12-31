/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Linear
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Orbit

/-!
# Fundamental vector fields in weight coordinates

Suppose the action on a manifold is expressed in complex coordinates as rotations by characters
`χₖ` with real weights `αₖ`, meaning `χₖ(exp ξ) = exp(i αₖ(ξ))`. Differentiating along
`t ↦ exp(t ξ) • x` gives the generator of the rotations through `t αₖ(ξ)`. This calculation uses
only the values of the characters on exponential curves.

## Main results

* `MDifferentiableAt.mfderiv_fundamentalVectorField_eq_weightGenerator`: the differential of
  the coordinate map sends the fundamental vector at `x` to that generator.
* `TauCeti.mulInvariantExp_smul_eq_weightRotation`: `exp ξ` acts by the rotation by `α(ξ)`.
* `TauCeti.fundamentalLinearMap_eq_weightGenerator`: the fundamental vector fields are the
  infinitesimal rotations by the weights; `TauCeti.apply_fundamentalLinearMap_eq_weightGenerator`
  reads them in such coordinates on any linear representation.
-/

public section

noncomputable section

open Complex
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G] [T2Space G] [BoundarylessManifold I G]

section Manifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]

/-- Suppose the orbit map of `x` is differentiable at the identity, `f : M → ℂ^ι` is differentiable
at `x`, and `g` acts at `x` through `f` by the rotation
`zₖ ↦ χₖ(g) zₖ`, for characters `χₖ` with real weights `αₖ`, `χₖ (exp ξ) = e^{i αₖ(ξ)}`. Then `f`
sends the fundamental vector field `ξ_M` at `x` to the generator of the rotation by the angles
`αₖ(ξ)`: along `t ↦ exp (t ξ) • x`, the map `f` is the rotation by the angles `t αₖ(ξ)`. -/
theorem _root_.MDifferentiableAt.mfderiv_fundamentalVectorField_eq_weightGenerator
    {ι : Type*} [Fintype ι]
    {f : M → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} {x : M}
    (hf : MDifferentiableAt I' 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) f x)
    (horbit : MDifferentiableAt I I' (fun k : G ↦ k • x) 1)
    {F : Type*} [FunLike F G Circle] {χ : ι → F} {α : ι → StrongDual ℝ E}
    (hα : ∀ k (ξ : GroupLieAlgebra I G), χ k (mulInvariantExp (I := I) ξ) = Circle.exp (α k ξ))
    (hχ : ∀ g : G, f (g • x) = weightRotation (fun k ↦ Complex.arg (χ k g)) (f x))
    (ξ : GroupLieAlgebra I G) :
    mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) f x
      (fundamentalVectorField I' ξ x) = weightGenerator (fun k ↦ α k ξ) (f x) := by
  -- `exp (t ξ)` acts by the rotation by the angles `t αₖ(ξ)`. The Lie algebra is the model space
  -- `E` by definition, so `αₖ` is linear on it.
  have hcurve (t : ℝ) : f (mulInvariantExp (I := I) (t • ξ) • x) =
      weightRotation (t • fun k ↦ α k ξ) (f x) := by
    have hθ : (fun k ↦ Complex.arg (χ k (mulInvariantExp (I := I) (t • ξ)))) =
        fun k ↦ Complex.arg (Circle.exp ((t • fun k ↦ α k ξ) k)) := by
      funext k
      rw [hα]
      exact congrArg (fun a ↦ Complex.arg (Circle.exp a)) ((α k).map_smul t ξ)
    rw [hχ, hθ, weightRotation_arg_circleExp]
  have hmodel := hasDerivAt_weightRotation_smul (fun k ↦ α k ξ) (f x) 0
  rw [zero_smul, weightRotation_zero, ContinuousLinearMap.id_apply] at hmodel
  exact hf.mfderiv_fundamentalVectorField_eq_of_hasDerivAt horbit
    (hmodel.congr_of_eventuallyEq (.of_forall hcurve))

end Manifold

variable {ι : Type*} [Fintype ι] {F : Type*} [FunLike F G Circle] {χ : ι → F}
  {α : ι → StrongDual ℝ E}

variable [MulAction G (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)] in
/-- **The exponential acts by the weights.** If `G` acts on `ℂ^ι` through characters `χ_k` with
real weights `α_k`, `χ_k (exp ξ) = e^{i α_k(ξ)}`, then `exp ξ` acts by the rotation by the angles
`α_k(ξ)`. -/
theorem mulInvariantExp_smul_eq_weightRotation
    (hχ : ∀ (g : G) z, g • z = weightRotation (fun k ↦ arg (χ k g : ℂ)) z)
    (hα : ∀ k (ξ : GroupLieAlgebra I G), χ k (mulInvariantExp (I := I) ξ) = Circle.exp (α k ξ))
    (ξ : GroupLieAlgebra I G) (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    mulInvariantExp (I := I) ξ • z = weightRotation (fun k ↦ α k ξ) z := by
  rw [hχ]
  simp only [hα]
  rw [weightRotation_arg_circleExp]

/-- **The fundamental vector fields in weight coordinates.** Let `G` act linearly with class `C¹` on
`V`, and let `L : V → ℂ^ι` be a continuous linear map carrying the action of `g` to the rotation
`zₖ ↦ χₖ(g) zₖ` through characters with real weights `α_k`. Then `L` sends the fundamental vector
field `ξ_V` at `v` to the generator `weightGenerator (α ξ)` of the rotation by the angles `α_k(ξ)`
at `L v`. -/
theorem apply_fundamentalLinearMap_eq_weightGenerator
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V]
    [SMulCommClass G ℝ V] [ContMDiffSMul I 𝓘(ℝ, V) 1 G V]
    (L : V →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (hLχ : ∀ (g : G) v, L (g • v) = weightRotation (fun k ↦ arg (χ k g : ℂ)) (L v))
    (hα : ∀ k (ξ : GroupLieAlgebra I G), χ k (mulInvariantExp (I := I) ξ) = Circle.exp (α k ξ))
    (ξ : GroupLieAlgebra I G) (v : V) :
    L (fundamentalLinearMap I G V ξ v) = weightGenerator (fun k ↦ α k ξ) (L v) := by
  have h := L.mdifferentiableAt.mfderiv_fundamentalVectorField_eq_weightGenerator
    (ContMDiffSMul.mdifferentiableAt_smul_const (n := 1) one_ne_zero v 1)
    hα (fun g ↦ hLχ g v) ξ
  rw [L.mfderiv_eq] at h
  rw [fundamentalLinearMap_apply_eq_fundamentalVectorField, NormedSpace.fromTangentSpace_apply]
  exact h

variable [DistribMulAction G (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [SMulCommClass G ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [ContMDiffSMul I 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) 1 G
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]

/-- **The fundamental vector fields are the infinitesimal rotations by the weights.** If `G` acts on
`ℂ^ι` through characters `χ_k` with real weights `α_k`, then `ξ ∈ 𝔤` acts infinitesimally by the
generator `weightGenerator (α ξ)` of the rotation by the angles `α_k(ξ)`. -/
theorem fundamentalLinearMap_eq_weightGenerator
    (hχ : ∀ (g : G) z, g • z = weightRotation (fun k ↦ arg (χ k g : ℂ)) z)
    (hα : ∀ k (ξ : GroupLieAlgebra I G), χ k (mulInvariantExp (I := I) ξ) = Circle.exp (α k ξ))
    (ξ : GroupLieAlgebra I G) (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    fundamentalLinearMap I G _ ξ z = weightGenerator (fun k ↦ α k ξ) z :=
  apply_fundamentalLinearMap_eq_weightGenerator (ContinuousLinearMap.id ℝ _) hχ hα ξ z

end TauCeti
