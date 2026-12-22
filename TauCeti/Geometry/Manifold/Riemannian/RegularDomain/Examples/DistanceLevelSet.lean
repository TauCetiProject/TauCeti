/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.ConcaveLevelSet.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Hessian.NormSq
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# The distance to a point: level sets concave from the superlevel sets

Let `E` be a real inner product space with its flat metric and `z₀ ∈ E`. Away from `z₀`, the
distance `r(z) = ‖z - z₀‖` is smooth, with differential `dr = ⟪z - z₀, ·⟫ / r`
(`TauCeti.mvfderiv_norm_sub_model_space_apply`, in `TauCeti.Geometry.Manifold.MFDeriv.Inner`) and
Hessian `Hess r = (g - dr ⊗ dr) / r` (`TauCeti.Manifold.hessian_norm_sub_model_space`, in
`TauCeti.Geometry.Manifold.Riemannian.Hessian.NormSq`). On `ker dr` the Hessian is `g / r`,
which is positive definite, so the level set of `r` through every `y ≠ z₀` is strictly concave
from the superlevel sets (`TauCeti.isStrictlyConcaveLevelSetAt_norm_sub`). The same holds for the
squared distance `r²`, exactly away from `z₀`
(`TauCeti.isStrictlyConcaveLevelSetAt_norm_sub_sq_iff`); for `z₀ = 0` its level sets are strictly
concave from the superlevel sets on `E ∖ {0}` but not on `E`
(`TauCeti.isStrictlyConcaveLevelSetOn_norm_sq`, `TauCeti.not_isStrictlyConcaveLevelSetOn_norm_sq`).

Stefanov–Uhlmann–Vasy's example is `x(z) = ‖z - z₀‖ - s` on `E ∖ {z₀}`, for the constant
`s = sup_M ‖· - z₀‖` of a compact `M`: it has the same differential and Hessian as `r`
(`TauCeti.mvfderiv_sub_const`, `TauCeti.Manifold.hessian_sub_const`), and its level sets are
strictly concave from the superlevel sets on `E ∖ {z₀}`
(`TauCeti.isStrictlyConcaveLevelSetOn_norm_sub_sub`). Only the constant `s` depends on `M`, so the
statements here are for an arbitrary `s : ℝ`.

## References

* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), Section 1.
-/

public section

noncomputable section

open Set
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

open TauCeti.Manifold

section LevelSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Check: the squared distance to `c`.** In the flat metric, the level set of `‖· - c‖²`
through `y` is strictly concave from the superlevel sets iff `y ≠ c`: its differential
`2 ⟪y - c, ·⟫` vanishes only at `c`, and its Hessian is `2 g`. -/
theorem isStrictlyConcaveLevelSetAt_norm_sub_sq_iff {c y : E} :
    IsStrictlyConcaveLevelSetAt 𝓘(ℝ, E) (fun z : E ↦ ‖z - c‖ ^ (2 : ℕ)) y ↔ y ≠ c := by
  refine ⟨fun h hy ↦ h.mvfderiv_ne_zero (mvfderiv_norm_sub_sq_model_space_eq_zero_iff.2 hy),
    fun hy ↦ isStrictlyConcaveLevelSetAt_iff.2
      ⟨fun h0 ↦ hy (mvfderiv_norm_sub_sq_model_space_eq_zero_iff.1 h0), fun v hv0 _ ↦ ?_⟩⟩
  rw [hessian_norm_sub_sq_model_space]
  exact mul_pos two_pos (real_inner_self_pos.2
    ((map_ne_zero_iff _ (NormedSpace.fromTangentSpace y).injective).2 hv0))

/-- **Check: the squared norm.** In the flat metric, the level set of `‖·‖²` through `y` is
strictly concave from the superlevel sets iff `y ≠ 0`: the case `c = 0` of
`TauCeti.isStrictlyConcaveLevelSetAt_norm_sub_sq_iff`. -/
theorem isStrictlyConcaveLevelSetAt_norm_sq_iff {y : E} :
    IsStrictlyConcaveLevelSetAt 𝓘(ℝ, E) (fun z : E ↦ ‖z‖ ^ 2) y ↔ y ≠ 0 := by
  simpa using isStrictlyConcaveLevelSetAt_norm_sub_sq_iff (c := (0 : E)) (y := y)

/-- **Check: the squared norm away from `0`.** The level sets of `‖·‖²` are strictly concave from
the superlevel sets on the complement of `0`. -/
theorem isStrictlyConcaveLevelSetOn_norm_sq :
    IsStrictlyConcaveLevelSetOn 𝓘(ℝ, E) (fun z : E ↦ ‖z‖ ^ 2) {0}ᶜ :=
  isStrictlyConcaveLevelSetOn_iff.2 fun _ hy ↦ isStrictlyConcaveLevelSetAt_norm_sq_iff.2 hy

/-- **Check: the squared norm on the whole space.** The level sets of `‖·‖²` are not strictly
concave from the superlevel sets on all of `E`, since `d‖·‖²` vanishes at `0`. -/
theorem not_isStrictlyConcaveLevelSetOn_norm_sq :
    ¬IsStrictlyConcaveLevelSetOn 𝓘(ℝ, E) (fun z : E ↦ ‖z‖ ^ 2) univ :=
  fun h ↦ isStrictlyConcaveLevelSetAt_norm_sq_iff.1 (isStrictlyConcaveLevelSetOn_iff.1 h 0
    (mem_univ _)) rfl

/-- **Check: the distance to `c`.** In the flat metric, the level set of `‖· - c‖` through every
`y ≠ c` is strictly concave from the superlevel sets: `Hess ‖· - c‖ = g / ‖y - c‖` on the kernel
of its differential. -/
theorem isStrictlyConcaveLevelSetAt_norm_sub {c y : E} (hy : y ≠ c) :
    IsStrictlyConcaveLevelSetAt 𝓘(ℝ, E) (fun z : E ↦ ‖z - c‖) y := by
  have hr : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  refine isStrictlyConcaveLevelSetAt_iff.2
    ⟨fun h0 ↦ hy (mvfderiv_norm_sub_model_space_eq_zero_iff.1 h0), fun v hv0 hv ↦ ?_⟩
  rw [hessian_norm_sub_model_space hy, hv, zero_mul, sub_zero]
  exact div_pos (real_inner_self_pos.2
    ((map_ne_zero_iff _ (NormedSpace.fromTangentSpace y).injective).2 hv0)) hr

/-- **Check: Stefanov–Uhlmann–Vasy's function.** For every `s : ℝ`, the level set of
`x = ‖· - z₀‖ - s` through every `y ≠ z₀` is strictly concave from the superlevel sets. -/
theorem isStrictlyConcaveLevelSetAt_norm_sub_sub {z₀ y : E} (hy : y ≠ z₀) (s : ℝ) :
    IsStrictlyConcaveLevelSetAt 𝓘(ℝ, E) (fun z : E ↦ ‖z - z₀‖ - s) y :=
  (isStrictlyConcaveLevelSetAt_sub_const_iff _ s y).2 (isStrictlyConcaveLevelSetAt_norm_sub hy)

/-- **Check: Stefanov–Uhlmann–Vasy's function on `E ∖ {z₀}`.** For every `s : ℝ`, the level sets
of `x = ‖· - z₀‖ - s` are strictly concave from the superlevel sets on the complement of `z₀`. -/
theorem isStrictlyConcaveLevelSetOn_norm_sub_sub (z₀ : E) (s : ℝ) :
    IsStrictlyConcaveLevelSetOn 𝓘(ℝ, E) (fun z : E ↦ ‖z - z₀‖ - s) {z₀}ᶜ :=
  isStrictlyConcaveLevelSetOn_iff.2 fun _ hy ↦ isStrictlyConcaveLevelSetAt_norm_sub_sub hy s

end LevelSet

end TauCeti
