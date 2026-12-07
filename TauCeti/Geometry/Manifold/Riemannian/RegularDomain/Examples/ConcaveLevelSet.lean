/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.ConcaveLevelSet.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.NormSq
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# Level sets concave from the superlevel sets: Checks with a nonpositive Hessian

Examples and counterexamples for the predicate `TauCeti.IsStrictlyConcaveLevelSetAt` on a real
inner product space `E` with its flat metric, all derived from
`TauCeti.isStrictlyConcaveLevelSetAt_iff_of_hessian_nonpos`: if `Hess x ≤ 0` on `ker dx_y`, the
condition holds iff `dim E = 1` and `dx_y ≠ 0`.

* If `dim E ≥ 2`, the level set of `-|z|²` through any `y` is not strictly concave from the
  superlevel sets (`TauCeti.not_isStrictlyConcaveLevelSetAt_neg_norm_sq`), since
  `Hess (-|z|²) = -2g`.
* If `dim E ≥ 2`, the level sets of an affine function `z ↦ ℓ z + b` (hyperplanes) are not
  strictly concave from the superlevel sets
  (`TauCeti.not_isStrictlyConcaveLevelSetAt_affine_model_space`), since its Hessian vanishes
  (`TauCeti.Manifold.hessian_continuousLinearMap_model_space`,
  `TauCeti.Manifold.hessian_add_const`); applied to `-ℓ` and `-b`, neither from the
  sublevel sets.
* In dimension one the condition holds wherever `dx ≠ 0`: the level set of `-|z|²` through `y`
  is strictly concave from the superlevel sets iff `dim E = 1` and `y ≠ 0`
  (`TauCeti.isStrictlyConcaveLevelSetAt_neg_norm_sq_iff`), and that of `z ↦ ℓ z + b` iff
  `dim E = 1` and `ℓ ≠ 0` (`TauCeti.isStrictlyConcaveLevelSetAt_affine_model_space_iff`). In
  particular this holds for `x(t) = t` on `ℝ` (`TauCeti.isStrictlyConcaveLevelSetAt_id_real`) and
  for `-|t|²` on `ℝ ∖ {0}` (`TauCeti.isStrictlyConcaveLevelSetOn_neg_norm_sq_real`).

## References

* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), Section 1.
-/

public section

noncomputable section

open Module Set
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Hessian of `-|z|²` is nonpositive. -/
private theorem hessian_neg_norm_sq_self_nonpos (y : E) (v : TangentSpace 𝓘(ℝ, E) y) :
    hessian 𝓘(ℝ, E) (fun z : E ↦ -‖z‖ ^ 2) y v v ≤ 0 := by
  simp [sq_nonneg]

/-- The Hessian of an affine function `z ↦ ℓ z + b` is nonpositive (it vanishes). -/
private theorem hessian_affine_self_nonpos (ℓ : E →L[ℝ] ℝ) (b : ℝ) (y : E)
    (v : TangentSpace 𝓘(ℝ, E) y) : hessian 𝓘(ℝ, E) (fun z : E ↦ ℓ z + b) y v v ≤ 0 := by
  simp

/-- **Check: `-|z|²` in dimension at least two.** If `dim E ≥ 2`, the level set of `-|z|²`
through any `y` is not strictly concave from the superlevel sets: `Hess (-|z|²) = -2g`. -/
theorem not_isStrictlyConcaveLevelSetAt_neg_norm_sq (hE : 2 ≤ finrank ℝ E) (y : E) :
    ¬IsStrictlyConcaveLevelSetAt 𝓘(ℝ, E) (fun z : E ↦ -‖z‖ ^ 2) y :=
  not_isStrictlyConcaveLevelSetAt_of_hessian_nonpos hE fun v _ ↦
    hessian_neg_norm_sq_self_nonpos y v

/-- **Check: affine functions in dimension at least two.** If `dim E ≥ 2`, the level set of an
affine function `z ↦ ℓ z + b` through any `y` (a hyperplane, or all of `E` if `ℓ = 0`) is not
strictly concave from the superlevel sets: its Hessian vanishes. Applied to `-ℓ` and `-b`, it is
not strictly concave from the sublevel sets either. -/
theorem not_isStrictlyConcaveLevelSetAt_affine_model_space (hE : 2 ≤ finrank ℝ E)
    (ℓ : E →L[ℝ] ℝ) (b : ℝ) (y : E) :
    ¬IsStrictlyConcaveLevelSetAt 𝓘(ℝ, E) (fun z : E ↦ ℓ z + b) y :=
  not_isStrictlyConcaveLevelSetAt_of_hessian_nonpos hE fun v _ ↦
    (hessian_affine_self_nonpos ℓ b y v)

/-- **Check: `-|z|²`.** The level set of `-|z|²` through `y` is strictly concave from the
superlevel sets iff `dim E = 1` and `y ≠ 0`. -/
theorem isStrictlyConcaveLevelSetAt_neg_norm_sq_iff {y : E} :
    IsStrictlyConcaveLevelSetAt 𝓘(ℝ, E) (fun z : E ↦ -‖z‖ ^ 2) y ↔ finrank ℝ E = 1 ∧ y ≠ 0 := by
  have h0 := mvfderiv_norm_sub_sq_model_space_eq_zero_iff (c := (0 : E)) (y := y)
  simp only [sub_zero] at h0
  rw [isStrictlyConcaveLevelSetAt_iff_of_hessian_nonpos fun v _ ↦
    hessian_neg_norm_sq_self_nonpos y v, mvfderiv_fun_neg, ne_eq, neg_eq_zero, h0]

/-- **Check: affine functions.** The level set of an affine function `z ↦ ℓ z + b` through `y` is
strictly concave from the superlevel sets iff `dim E = 1` and `ℓ ≠ 0`. -/
theorem isStrictlyConcaveLevelSetAt_affine_model_space_iff {ℓ : E →L[ℝ] ℝ} {b : ℝ} {y : E} :
    IsStrictlyConcaveLevelSetAt 𝓘(ℝ, E) (fun z : E ↦ ℓ z + b) y ↔ finrank ℝ E = 1 ∧ ℓ ≠ 0 := by
  rw [isStrictlyConcaveLevelSetAt_iff_of_hessian_nonpos fun v _ ↦
    (hessian_affine_self_nonpos ℓ b y v), mvfderiv_add_const]
  simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv, and_congr_right_iff]
  refine fun _ ↦ not_congr ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun h ↦ by simp [h]⟩
  simpa using DFunLike.congr_fun h ((NormedSpace.fromTangentSpace y).symm v)

/-- **Check: `x(t) = t` in dimension one.** On `ℝ` the level set of the identity through any `y`
is strictly concave from the superlevel sets, since `ker dx_y = 0`. -/
theorem isStrictlyConcaveLevelSetAt_id_real (y : ℝ) :
    IsStrictlyConcaveLevelSetAt 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t) y := by
  simpa using isStrictlyConcaveLevelSetAt_affine_model_space_iff
    (ℓ := ContinuousLinearMap.id ℝ ℝ) (b := 0) (y := y) |>.2
    ⟨finrank_self ℝ, fun h ↦ by simpa using DFunLike.congr_fun h 1⟩

/-- **Check: `-|t|²` in dimension one.** On `ℝ ∖ {0}` the level sets of `-|t|²` are strictly
concave from the superlevel sets, unlike in dimension at least two
(`TauCeti.not_isStrictlyConcaveLevelSetAt_neg_norm_sq`). -/
theorem isStrictlyConcaveLevelSetOn_neg_norm_sq_real :
    IsStrictlyConcaveLevelSetOn 𝓘(ℝ, ℝ) (fun t : ℝ ↦ -‖t‖ ^ 2) {0}ᶜ :=
  isStrictlyConcaveLevelSetOn_iff.2 fun _ hy ↦
    isStrictlyConcaveLevelSetAt_neg_norm_sq_iff.2 ⟨finrank_self ℝ, hy⟩

end TauCeti
