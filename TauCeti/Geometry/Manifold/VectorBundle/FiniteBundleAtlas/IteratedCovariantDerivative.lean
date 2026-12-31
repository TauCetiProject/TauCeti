/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.IteratedCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.ContinuousMultilinearMap

/-!
# Chart readings of iterated covariant derivatives

Let `M` be a manifold without boundary modelled on a finite-dimensional space `E`, let `∇ᵀ` and `∇`
be connections on `TM` and on a real vector bundle `V → M`, and let `A` be a finite bundle atlas of
`V`. The iterated covariant derivatives `∇ʲs` of a section `s` of `V`
(`CovariantDerivative.iteratedCovariantDerivative`) are sections of the bundles `Mult^j(TM, V)` of
`V`-valued covariant tensors, which are read in the charts of the atlases
`TauCeti.FiniteBundleAtlas.tangentMultilinear`. This file computes these readings one derivative at
a time. The reading of `∇⁰s` is that of `s`, and the total covariant derivative
`(∇B)(u₀, u₁, …, u_j) = (∇_{u₀} B)(u₁, …, u_j)` of a tensor field `B` is read as the covariant
derivative of `B` for the connection induced on `Mult^j(TM, V)`, in both cases through a constant
isometry of the model fibres.

## Main results

* `CovariantDerivative.coord_iteratedCovariantDerivative_zero`: the chart reading of `∇⁰s`.
* `CovariantDerivative.coord_totalCovariantDerivative`: the chart reading of a total covariant
  derivative.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Springer GTM 176 (2018),
  Chapter 4 (total covariant derivatives).
-/

public section

open Bundle Set TauCeti TauCeti.FiniteBundleAtlas
open scoped Manifold ContDiff

universe u

namespace CovariantDerivative

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (covT : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
  (cov : CovariantDerivative 𝓘(ℝ, E) F V)
  (A : FiniteBundleAtlas E M F V) {j : ℕ}

/-- On the image of a chart, the zeroth covariant derivative `∇⁰s` is read as the reading of `s`,
through the constant identification of rank-`0` tensors on the model space with their values. -/
theorem coord_iteratedCovariantDerivative_zero (s : ∀ x, V x) (i : Fin A.n) {y : E}
    (hy : y ∈ A.image i) :
    (A.tangentMultilinear 0).coord i (iteratedCovariantDerivative covT cov 0 s) y =
      (continuousMultilinearCurryFin0 ℝ E F).symm (A.coord i s y) := by
  rw [← A.coord_tangentMultilinear_zero i s hy]
  congr 1
  funext x
  ext u
  simp

/-- On the image of a chart, the total covariant derivative of a section `B` of `Mult^j(TM, V)` is
read as the reading of the covariant derivative of `B` for the induced connection, through the
constant isometry which uncurries the first variable on the model space. -/
theorem coord_totalCovariantDerivative
    (B : ∀ x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    (i : Fin A.n) {y : E} (hy : y ∈ A.image i) :
    (A.tangentMultilinear (j + 1)).coord i (totalCovariantDerivative covT cov j B) y =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F).symm
        ((A.tangentMultilinear j).tangentHom.coord i
          (covT.continuousMultilinearMap (Fin j) cov B) y) :=
  A.coord_tangentMultilinear_succ i (totalCovariantDerivative_apply covT cov j B) hy

end CovariantDerivative
