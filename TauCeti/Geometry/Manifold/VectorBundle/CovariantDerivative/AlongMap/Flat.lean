/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Tangent

/-!
# The flat connection along a map into a normed space

Let `f : N → E` be a map into a finite-dimensional normed space `E`, and let `∇` be the flat
connection of `E`, that is, the Fréchet derivative of vector fields. A tangent field along `f` is a
function `V : N → E`, and its covariant derivative along `f` is the ordinary differential of `V`.
In particular constant fields along `f` are parallel, and the covariant derivative of the position
vector `f` is `df`.

## Main results

* `CovariantDerivative.alongMap_apply_of_eq_fderiv`: the covariant derivative along a map is the
  differential.
* `CovariantDerivative.alongMap_const_of_eq_fderiv`: constant fields are parallel.
* `CovariantDerivative.alongMap_self_of_eq_fderiv`: the derivative of the position vector is the
  differential of the map.
-/

public section

open Bundle TauCeti TauCeti.Manifold
open scoped Manifold

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {cov : CovariantDerivative 𝓘(𝕜, E) E (fun x : E ↦ TangentSpace 𝓘(𝕜, E) x)}
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} [TopologicalSpace N] [ChartedSpace G N]

/-- **The flat connection along a map.** The covariant derivative along `f : N → E` of a field
given by a function `V : N → E` is the differential of `V`, for the flat connection on `E`. No
differentiability is needed: both sides take the same value otherwise. -/
theorem alongMap_apply_of_eq_fderiv
    (hcov : ∀ (V : Π x : E, TangentSpace 𝓘(𝕜, E) x) (x : E) (v : TangentSpace 𝓘(𝕜, E) x),
      DifferentiableAt 𝕜 V x → cov V x v = fderiv 𝕜 V x v) (f V : N → E) (x : N)
    (v : TangentSpace J x) :
    cov.alongMap J f (fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (f y)).symm (V y)) x v =
      (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (f x)).symm (mvfderiv J V x v) := by
  rw [alongMap_apply, sectionCoord_model_space,
    christoffelForm_eq_zero_of_eq_fderiv (Module.finBasis 𝕜 E) hcov, zero_apply, zero_apply,
    add_zero, TangentBundle.symmL_model_space]
  -- The tangent spaces of `E` are `E` by definition, and both `NormedSpace.fromTangentSpace` and
  -- the trivialization, rewritten to `1`, are the identity of `E`.
  rfl

/-- **Constant fields along a map are parallel** for the flat connection on a normed space. -/
theorem alongMap_const_of_eq_fderiv
    (hcov : ∀ (V : Π x : E, TangentSpace 𝓘(𝕜, E) x) (x : E) (v : TangentSpace 𝓘(𝕜, E) x),
      DifferentiableAt 𝕜 V x → cov V x v = fderiv 𝕜 V x v) (f : N → E) (c : E) (x : N) :
    cov.alongMap J f (fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (f y)).symm c) x = 0 := by
  ext v
  rw [alongMap_apply_of_eq_fderiv hcov f (fun _ ↦ c), mvfderiv_const, zero_apply, map_zero,
    zero_apply]

/-- **The covariant derivative of the position vector** along a map into a normed space is the
differential of the map, for the flat connection. -/
theorem alongMap_self_of_eq_fderiv
    (hcov : ∀ (V : Π x : E, TangentSpace 𝓘(𝕜, E) x) (x : E) (v : TangentSpace 𝓘(𝕜, E) x),
      DifferentiableAt 𝕜 V x → cov V x v = fderiv 𝕜 V x v) (f : N → E) (x : N) :
    cov.alongMap J f (fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (f y)).symm (f y)) x =
      mfderiv J 𝓘(𝕜, E) f x := by
  ext v
  rw [alongMap_apply_of_eq_fderiv hcov, mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply]

end CovariantDerivative
