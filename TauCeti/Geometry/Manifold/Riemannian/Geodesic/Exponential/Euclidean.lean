/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Along
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# The exponential map along a unit gradient in an inner product space

Let `F` be a finite-dimensional real inner product space with its flat metric and `g` any map into
`F`. This file computes the exponential map `E (q, r) = exp_{g q} (r ν q)` along `g`
(`TauCeti.Manifold.riemannianExpAlong`) for two unit gradients `ν`.

* For the unit gradient of `‖x‖²`, `E (q, r) = (1 + r / ‖g q‖) g q`
  (`TauCeti.Manifold.riemannianExpAlong_normalize_mgradient_norm_sq`).
* For the reversed unit gradient of `x ↦ ⟪e, x⟫`, `E (q, r) = g q - r e / |e|`
  (`TauCeti.Manifold.riemannianExpAlong_neg_normalize_mgradient_inner_const_left`).

When `g` is the inclusion of a sphere about the origin or of a hyperplane, these are its normal
exponentials.
-/

public section

open Bundle
open scoped Manifold

namespace TauCeti.Manifold

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Along any map `g` into `F`, the exponential map along the unit gradient of `‖x‖²` moves
radially: `E (q, r) = (1 + r / ‖g q‖) g q`. -/
theorem riemannianExpAlong_normalize_mgradient_norm_sq {ι : Type*} (g : ι → F) (q : ι) (r : ℝ) :
    riemannianExpAlong 𝓘(ℝ, F) g
      (fun q ↦ NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ ‖x‖ ^ (2 : ℕ)) (g q))) (q, r) =
      (1 + r / ‖g q‖) • g q := by
  rw [riemannianExpAlong_def, riemannianExp_model_space, map_smul,
    fromTangentSpace_normalize_mgradient_norm_sq_model_space, NormedSpace.normalize]
  module

/-- Along any map `g` into `F`, the exponential map along the field `-e / |e|`, the reversed unit
gradient of `x ↦ ⟪e, x⟫`, is `E (q, r) = g q - r e / |e|`. For the inclusion of the boundary of the
half-space `{⟪e, x⟫ ≤ a}` these are its boundary normal coordinates. -/
theorem riemannianExpAlong_neg_normalize_mgradient_inner_const_left {ι : Type*} (e : F) (g : ι → F)
    (q : ι) (r : ℝ) :
    riemannianExpAlong 𝓘(ℝ, F) g
      (fun q ↦ -NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ inner ℝ e x) (g q))) (q, r) =
      g q - r • NormedSpace.normalize e := by
  rw [riemannianExpAlong_def, riemannianExp_model_space, map_smul, map_neg,
    fromTangentSpace_normalize, fromTangentSpace_mgradient_inner_const_left_model_space]
  module

end TauCeti.Manifold
