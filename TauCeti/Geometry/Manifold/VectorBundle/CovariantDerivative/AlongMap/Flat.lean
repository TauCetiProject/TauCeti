/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Flat
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.Regularity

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

/-- The Christoffel form of the flat connection in the standard frame vanishes. -/
private theorem christoffelForm_eq_zero_of_eq_fderiv
    (hcov : ∀ (V : Π x : E, TangentSpace 𝓘(𝕜, E) x) (x : E) (v : TangentSpace 𝓘(𝕜, E) x),
      DifferentiableAt 𝕜 V x → cov V x v = fderiv 𝕜 V x v) (x : E) :
    christoffelForm (Module.finBasis 𝕜 E) (cov.isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace 𝓘(𝕜, E)) x).baseSet)) x = 0 := by
  ext w v
  have hx := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(𝕜, E)) x
  -- The constant vector field with value `w`.
  let c : E := w
  let σ : Π y : E, TangentSpace 𝓘(𝕜, E) y := fun _ ↦ c
  have hσ : MDiffAt (T% σ) x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const _)
  have h := snd_covariantDerivative_eq_mvfderiv_add_christoffelForm (Module.finBasis 𝕜 E)
    (cov.isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace 𝓘(𝕜, E)) x).baseSet)) hx hσ v
  have h0 : cov σ x = 0 := congrFun (apply_const_eq_zero_of_eq_fderiv hcov c) x
  simp only [trivializationAt_model_space_apply, h0, σ] at h
  have hw : mvfderiv 𝓘(𝕜, E) (fun _ : E ↦ c) x v = 0 := by rw [mvfderiv_const, zero_apply]
  -- The tangent space at `x` is `E` by definition.
  exact (left_eq_add (M := E)).1 (hw.trans h)

/-- **The flat connection along a map.** The covariant derivative along `f : N → E` of a field
given by a function `V : N → E` is the differential of `V`, for the flat connection on `E`. No
differentiability is needed: both sides take the same value otherwise. -/
theorem alongMap_apply_of_eq_fderiv
    (hcov : ∀ (V : Π x : E, TangentSpace 𝓘(𝕜, E) x) (x : E) (v : TangentSpace 𝓘(𝕜, E) x),
      DifferentiableAt 𝕜 V x → cov V x v = fderiv 𝕜 V x v) (f V : N → E) (x : N)
    (v : TangentSpace J x) :
    cov.alongMap J f (fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (f y)).symm (V y)) x v =
      (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (f x)).symm (mvfderiv J V x v) := by
  have hV : sectionCoord 𝕜 (F := E) f
      (fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (f y)).symm (V y)) (f x) = V := by
    funext y
    rw [sectionCoord_apply, TangentBundle.continuousLinearMapAt_model_space]
    rfl
  rw [alongMap_apply, hV, christoffelForm_eq_zero_of_eq_fderiv hcov, zero_apply, zero_apply,
    add_zero, TangentBundle.symmL_model_space]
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
