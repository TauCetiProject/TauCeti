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
# The normal exponential of the unit sphere

In a finite-dimensional inner product space, the unit sphere `Σ` is a regular level set both of
`1 - ‖x‖²` and of `‖x‖² - 1`. The normal exponential `E (q, r) = exp_q (r grad f q / |grad f q|)` is

* `E (q, r) = (1 - r) q` for `f = 1 - ‖x‖²`, whose unit gradient is the inward normal `-q`
  (`TauCeti.Manifold.riemannianExpAlong_one_sub_norm_sq`);
* `E (q, r) = (1 + r) q` for `f = ‖x‖² - 1`, whose unit gradient is the outward normal `q`
  (`TauCeti.Manifold.riemannianExpAlong_norm_sq_sub_one`).

So the sign of the normal coordinate is determined by `f`, not by `Σ`. In the first case all normal
geodesics meet at the centre at time `1`: the radius of a tube on which `E` is injective cannot
exceed `1` at two distinct points
(`TauCeti.Manifold.not_injOn_riemannianExpAlong_one_sub_norm_sq`).
-/

public section

open Bundle Set
open scoped Manifold

namespace TauCeti.Manifold

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The normal exponential of the unit sphere for `f = 1 - ‖x‖²` is `(q, r) ↦ (1 - r) q`. -/
theorem riemannianExpAlong_one_sub_norm_sq (q : {x : F // 1 - ‖x‖ ^ 2 = 0}) (r : ℝ) :
    riemannianExpAlong 𝓘(ℝ, F) (Subtype.val : {x : F // 1 - ‖x‖ ^ 2 = 0} → F)
      (fun q ↦ NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ 1 - ‖x‖ ^ 2) q)) (q, r) =
      (1 - r) • (q : F) := by
  have hq : ‖(q : F)‖ = 1 := by
    have := q.property
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
  have hν : NormedSpace.fromTangentSpace (q : F)
      (NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ 1 - ‖x‖ ^ 2) q)) = -(q : F) := by
    rw [NormedSpace.normalize, map_smul, mgradient_const_sub, norm_neg,
      norm_mgradient_norm_sq_model_space, map_neg,
      fromTangentSpace_mgradient_norm_sq_model_space, hq]
    module
  rw [riemannianExpAlong_def, riemannianExp_model_space, map_smul, hν]
  module

/-- The normal exponential of the unit sphere for `f = ‖x‖² - 1` is `(q, r) ↦ (1 + r) q`. -/
theorem riemannianExpAlong_norm_sq_sub_one (q : {x : F // ‖x‖ ^ 2 - 1 = 0}) (r : ℝ) :
    riemannianExpAlong 𝓘(ℝ, F) (Subtype.val : {x : F // ‖x‖ ^ 2 - 1 = 0} → F)
      (fun q ↦ NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ ‖x‖ ^ 2 - 1) q)) (q, r) =
      (1 + r) • (q : F) := by
  have hq : ‖(q : F)‖ = 1 := by
    have := q.property
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
  have hν : NormedSpace.fromTangentSpace (q : F)
      (NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ ‖x‖ ^ 2 - 1) q)) = (q : F) := by
    rw [NormedSpace.normalize, map_smul, mgradient_sub_const, norm_mgradient_norm_sq_model_space,
      fromTangentSpace_mgradient_norm_sq_model_space, hq]
    module
  rw [riemannianExpAlong_def, riemannianExp_model_space, map_smul, hν]
  module

/-- The normal exponential of the unit sphere for `f = 1 - ‖x‖²` is not injective on a tube whose
radius exceeds `1` at two distinct points: the normals meet at the centre at time `1`. -/
theorem not_injOn_riemannianExpAlong_one_sub_norm_sq {ε : {x : F // 1 - ‖x‖ ^ 2 = 0} → ℝ}
    {q q' : {x : F // 1 - ‖x‖ ^ 2 = 0}} (hne : q ≠ q') (hq : 1 < ε q) (hq' : 1 < ε q') :
    ¬InjOn (riemannianExpAlong 𝓘(ℝ, F) (Subtype.val : {x : F // 1 - ‖x‖ ^ 2 = 0} → F)
      fun q ↦ NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ 1 - ‖x‖ ^ 2) q))
      {p | |p.2| < ε p.1} := fun h ↦ by
  have := h (x₁ := (q, 1)) (x₂ := (q', 1)) (by simpa using hq) (by simpa using hq')
    (by
      rw [riemannianExpAlong_one_sub_norm_sq, riemannianExpAlong_one_sub_norm_sq, sub_self,
        zero_smul, zero_smul])
  exact hne (congrArg Prod.fst this)

end TauCeti.Manifold
