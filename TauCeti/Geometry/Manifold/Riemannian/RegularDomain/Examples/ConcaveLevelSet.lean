/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.ConcaveLevelSet
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.NormSq
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# Level sets concave from the superlevel sets: Checks

Checks of RiemannianManifoldsWithConvexBoundary §3.2 for the predicate
`TauCeti.IsStrictlyConcaveLevelSetAt` on a real inner product space `E` with its flat metric:

* if `dim E ≥ 2`, the level set of `-|z|²` through any `y` is not strictly concave from the
  superlevel sets (`TauCeti.not_isStrictlyConcaveLevelSetAt_neg_norm_sq`): `Hess (-|z|²) = -2g`
  is negative on a nonzero `v ⊥ y`, which lies in `ker d(-|z|²)_y`;
* if `dim E ≥ 2`, the level sets of an affine function `z ↦ ℓ z + b` (hyperplanes) are not
  strictly concave from the superlevel sets (`TauCeti.not_isStrictlyConcaveLevelSetAt_affine`),
  since its Hessian vanishes (`TauCeti.hessian_affine_model_space`) and `ker ℓ ≠ 0`; applied to
  `-ℓ` and `-b`, neither from the sublevel sets;
* in dimension one the condition holds wherever `dx ≠ 0`, so for `x(t) = t` on `ℝ`
  (`TauCeti.isStrictlyConcaveLevelSetAt_id_real`) and for `-|t|²` on `ℝ ∖ {0}`
  (`TauCeti.isStrictlyConcaveLevelSetOn_neg_norm_sq_real`), in contrast to the two previous
  Checks.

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

omit [FiniteDimensional ℝ E] in
/-- The differential of `-|z|²` at `y`, in the flat metric, is `v ↦ -2 ⟪y, v⟫`; tangent vectors
at `y` are vectors of `E`. -/
theorem mvfderiv_neg_norm_sq_model_space_apply (y v : E) :
    mvfderiv 𝓘(ℝ, E) (fun z : E ↦ -‖z‖ ^ 2) y v = -(2 * ⟪y, v⟫_ℝ) := by
  calc mvfderiv 𝓘(ℝ, E) (fun z : E ↦ -‖z‖ ^ 2) y v = fderiv ℝ (fun z : E ↦ -‖z‖ ^ 2) y v :=
        mvfderiv_eq_fderiv_apply _ y v
    _ = -(2 * ⟪y, v⟫_ℝ) := by
        have hd : HasFDerivAt (fun z : E ↦ -‖z‖ ^ 2) (-((2 : ℕ) • innerSL ℝ y)) y :=
          (hasStrictFDerivAt_norm_sq y).hasFDerivAt.neg
        rw [hd.fderiv]
        simp

/-- **Check: `-|z|²` in dimension at least two.** If `dim E ≥ 2`, the level set of `-|z|²`
through any `y` is not strictly concave from the superlevel sets: at `y = 0` the differential
vanishes, and otherwise a nonzero `v ⊥ y` lies in `ker d(-|z|²)_y` with
`Hess (-|z|²)(v, v) = -2 |v|² < 0`. -/
theorem not_isStrictlyConcaveLevelSetAt_neg_norm_sq (hE : 2 ≤ finrank ℝ E) (y : E) :
    ¬IsStrictlyConcaveLevelSetAt 𝓘(ℝ, E) (fun z : E ↦ -‖z‖ ^ 2) y := by
  -- A nonzero vector orthogonal to `y`.
  have hspan : (ℝ ∙ y) ≠ ⊤ := by
    intro h
    have h1 : finrank ℝ (ℝ ∙ y) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({y} : Set E)
    rw [h, finrank_top] at h1
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.1 hspan)
  have hyw : ⟪y, w⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self y) hw
  intro h
  have hpos := h.hessian_pos (v := w) hw0 (by
    rw [mvfderiv_neg_norm_sq_model_space_apply, hyw, mul_zero, neg_zero])
  have hneg := hpos.trans_eq (hessian_neg_norm_sq_model_space y w w)
  exact (neg_nonpos.2 (mul_pos two_pos (real_inner_self_pos.2 hw0)).le).not_gt hneg

/-- The Hessian of an affine function `z ↦ ℓ z + b` in the flat metric vanishes. -/
theorem hessian_affine_model_space (ℓ : E →L[ℝ] ℝ) (b : ℝ) (y : E)
    (v w : TangentSpace 𝓘(ℝ, E) y) :
    hessian 𝓘(ℝ, E) (fun z : E ↦ ℓ z + b) y v w = 0 := by
  have hf (z : E) : HasFDerivAt (fun z : E ↦ ℓ z + b) ℓ z := ℓ.hasFDerivAt.add_const b
  have hgrad : gradient (fun z : E ↦ ℓ z + b) = fun _ ↦ (InnerProductSpace.toDual ℝ E).symm ℓ :=
    funext fun z ↦ (hf z).hasGradientAt.gradient
  have hd : fderiv ℝ (fun z : E ↦ ℓ z + b) = fun _ ↦ ℓ := funext fun z ↦ (hf z).fderiv
  rw [hessian_eq_iteratedFDeriv_model_space (by rw [hgrad]; exact differentiableAt_const _),
    iteratedFDeriv_two_apply, hd]
  simp

/-- **Check: affine functions in dimension at least two.** If `dim E ≥ 2`, the level set of an
affine function `z ↦ ℓ z + b` through any `y` (a hyperplane, or all of `E` if `ℓ = 0`) is not
strictly concave from the superlevel sets: `Hess = 0` and `ker ℓ ≠ 0`. Applied to `-ℓ` and `-b`,
it is not strictly concave from the sublevel sets either. -/
theorem not_isStrictlyConcaveLevelSetAt_affine (hE : 2 ≤ finrank ℝ E) (ℓ : E →L[ℝ] ℝ) (b : ℝ)
    (y : E) : ¬IsStrictlyConcaveLevelSetAt 𝓘(ℝ, E) (fun z : E ↦ ℓ z + b) y := by
  have hker : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_self]; omega)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  intro h
  have hd : fderiv ℝ (fun z : E ↦ ℓ z + b) y w = 0 := by
    rw [(ℓ.hasFDerivAt.add_const b).fderiv]
    exact hw
  have hpos := h.hessian_pos (v := w) hw0 ((mvfderiv_eq_fderiv_apply _ y w).trans hd)
  exact lt_irrefl 0 (hpos.trans_eq (hessian_affine_model_space ℓ b y w w))

/-- **Check: `x(t) = t` in dimension one.** On `ℝ` the level set of the identity through any `y`
is strictly concave from the superlevel sets, since `ker dx_y = 0`. -/
theorem isStrictlyConcaveLevelSetAt_id_real (y : ℝ) :
    IsStrictlyConcaveLevelSetAt 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t) y := by
  refine isStrictlyConcaveLevelSetAt_of_finrank_eq_one (finrank_self ℝ) fun h ↦ ?_
  have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) y →L[ℝ] ℝ ↦ L (1 : ℝ)) h
  have h2 : fderiv ℝ (fun t : ℝ ↦ t) y 1 = 1 := by simp
  exact one_ne_zero (h2.symm.trans ((mvfderiv_eq_fderiv_apply _ y _).symm.trans
    (h1.trans (zero_apply _))))

/-- **Check: `-|t|²` in dimension one.** On `ℝ ∖ {0}` the level sets of `-|t|²` are strictly
concave from the superlevel sets, unlike in dimension at least two
(`TauCeti.not_isStrictlyConcaveLevelSetAt_neg_norm_sq`). -/
theorem isStrictlyConcaveLevelSetOn_neg_norm_sq_real :
    IsStrictlyConcaveLevelSetOn 𝓘(ℝ, ℝ) (fun t : ℝ ↦ -‖t‖ ^ 2) {0}ᶜ := by
  rw [isStrictlyConcaveLevelSetOn_iff]
  intro y hy
  refine isStrictlyConcaveLevelSetAt_of_finrank_eq_one (finrank_self ℝ) fun h ↦ ?_
  have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) y →L[ℝ] ℝ ↦ L (1 : ℝ)) h
  have h2 := (mvfderiv_neg_norm_sq_model_space_apply y (1 : ℝ)).symm.trans
    (h1.trans (zero_apply _))
  exact hy (mem_singleton_iff.2 (by simpa using h2))

end TauCeti
