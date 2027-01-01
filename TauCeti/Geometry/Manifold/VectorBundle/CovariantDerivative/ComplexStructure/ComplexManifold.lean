/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# Connections which preserve the almost complex structure of a complex manifold

Let `M` be a complex manifold with almost complex structure `J`, and let `∇` be a connection on its
real tangent bundle with `∇J = 0` at a point `x`. Near `x`, multiplication by `J` takes a vector
field with constant coordinates in the holomorphic chart at `x` to another one. So on these fields
`∇` commutes with `J` at `x`.

## Main results

* `CovariantDerivative.apply_extend_ofComplexManifold`: if `∇J = 0` at `x`, then `∇(J V) = J ∇V` at
  `x`, where `V` and `J V` are the vector fields with constant coordinates and the values `v` and
  `J v` at `x`.
-/

public section

open Bundle FiberBundle TauCeti
open TauCeti.SmoothAlmostComplexStructure (ofComplexManifold)
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {cov : _root_.CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _)} {x : M}

/-- Let `∇J = 0` at `x`, and let `V` be the vector field with value `v` at `x` and constant
coordinates in the holomorphic chart there. The field with value `J v` and constant coordinates is
`J V` near `x`, so its covariant derivative at `x` is `J ∇V`. -/
theorem apply_extend_ofComplexManifold
    (hJ : cov.hom cov (ofComplexManifold E M).toEndomorphism x = 0)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    cov (extend E (ofComplexManifold E M x v)) x w =
      ofComplexManifold E M x (cov (extend E v) x w) := by
  have hd (u : TangentSpace 𝓘(ℝ, E) x) :
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (T% (extend E u)) x :=
    mdifferentiableAt_extend 𝓘(ℝ, E) E u
  rw [← cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((ofComplexManifold E M).mdifferentiableAt_apply (hd v)) (hd (ofComplexManifold E M x v))
    Filter.univ_mem (SmoothAlmostComplexStructure.extend_I_smul_eventuallyEq x v)]
  exact covariantDerivative_clm_apply_of_hom_eq_zero cov cov
    ((ofComplexManifold E M).mdifferentiableAt_toEndomorphism x) (hd v) hJ w

end CovariantDerivative
