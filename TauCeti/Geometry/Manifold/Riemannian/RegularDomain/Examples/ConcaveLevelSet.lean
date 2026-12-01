/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.ConcaveLevelSet
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.NormSq
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# Level sets concave from the superlevel sets: Checks

Examples and counterexamples for the predicate `TauCeti.IsStrictlyConcaveLevelSetAt` on a real
inner product space `E` with its flat metric:

* if `dim E ≥ 2`, the level set of `-|z|²` through any `y` is not strictly concave from the
  superlevel sets (`TauCeti.not_isStrictlyConcaveLevelSetAt_neg_norm_sq`): `Hess (-|z|²) = -2g`
  is negative on a nonzero `v ⊥ y`, which lies in `ker d(-|z|²)_y`;
* if `dim E ≥ 2`, the level sets of an affine function `z ↦ ℓ z + b` (hyperplanes) are not
  strictly concave from the superlevel sets (`TauCeti.not_isStrictlyConcaveLevelSetAt_affine`),
  since its Hessian vanishes (`TauCeti.Manifold.hessian_affine_model_space`) and `ker ℓ ≠ 0`;
  applied to `-ℓ` and `-b`, neither from the sublevel sets;
* in dimension one the condition holds wherever `dx ≠ 0`, so the level set of `-|z|²` through `y`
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

/-- **Check: `-|z|²` in dimension at least two.** If `dim E ≥ 2`, the level set of `-|z|²`
through any `y` is not strictly concave from the superlevel sets: some nonzero `v ⊥ y` lies in
`ker d(-|z|²)_y`, and `Hess (-|z|²)(v, v) = -2 |v|² < 0`. -/
theorem not_isStrictlyConcaveLevelSetAt_neg_norm_sq (hE : 2 ≤ finrank ℝ E) (y : E) :
    ¬IsStrictlyConcaveLevelSetAt 𝓘(ℝ, E) (fun z : E ↦ -‖z‖ ^ 2) y := by
  obtain ⟨w, hw0, hw⟩ :=
    exists_ne_zero_forall_inner_eq_zero_of_card_lt_finrank (𝕜 := ℝ) {y} (by simp; omega)
  intro h
  have hpos := h.hessian_pos (v := w) hw0 (by
    rw [mvfderiv_fun_neg]
    exact (congrArg Neg.neg ((mvfderiv_norm_sq_model_space_apply y w).trans
      (by rw [hw y (by simp), mul_zero]))).trans neg_zero)
  have hneg := hpos.trans_eq (hessian_neg_norm_sq_model_space y w w)
  exact (neg_nonpos.2 (mul_pos two_pos (real_inner_self_pos.2 hw0)).le).not_gt hneg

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

/-- **Check: `-|z|²`.** The level set of `-|z|²` through `y` is strictly concave from the
superlevel sets iff `dim E = 1` and `y ≠ 0`. -/
theorem isStrictlyConcaveLevelSetAt_neg_norm_sq_iff {y : E} :
    IsStrictlyConcaveLevelSetAt 𝓘(ℝ, E) (fun z : E ↦ -‖z‖ ^ 2) y ↔ finrank ℝ E = 1 ∧ y ≠ 0 := by
  have hd (v : E) : mvfderiv 𝓘(ℝ, E) (fun z : E ↦ -‖z‖ ^ 2) y v = -(2 * ⟪y, v⟫_ℝ) := by
    rw [mvfderiv_fun_neg]
    exact congrArg Neg.neg (mvfderiv_norm_sq_model_space_apply y v)
  have hne : mvfderiv 𝓘(ℝ, E) (fun z : E ↦ -‖z‖ ^ 2) y ≠ 0 ↔ y ≠ 0 := by
    refine ⟨fun h hy ↦ h (ContinuousLinearMap.ext fun (v : E) ↦ (hd v).trans ?_),
      fun hy h ↦ hy ?_⟩
    · rw [hy, inner_zero_left, mul_zero, neg_zero]
      exact (zero_apply v).symm
    · have h0 : -(2 * ⟪y, y⟫_ℝ) = 0 := (hd y).symm.trans (by rw [h]; exact zero_apply y)
      simpa using h0
  refine ⟨fun h ↦ ⟨?_, hne.1 h.mvfderiv_ne_zero⟩, fun h ↦
    isStrictlyConcaveLevelSetAt_of_finrank_eq_one h.1 (hne.2 h.2)⟩
  have hpos : 0 < finrank ℝ E := finrank_pos_iff_exists_ne_zero.2 ⟨y, hne.1 h.mvfderiv_ne_zero⟩
  have hle : ¬2 ≤ finrank ℝ E := fun hE ↦ not_isStrictlyConcaveLevelSetAt_neg_norm_sq hE y h
  omega

/-- **Check: affine functions.** The level set of an affine function `z ↦ ℓ z + b` through `y` is
strictly concave from the superlevel sets iff `dim E = 1` and `ℓ ≠ 0`. -/
theorem isStrictlyConcaveLevelSetAt_affine_model_space_iff {ℓ : E →L[ℝ] ℝ} {b : ℝ} {y : E} :
    IsStrictlyConcaveLevelSetAt 𝓘(ℝ, E) (fun z : E ↦ ℓ z + b) y ↔ finrank ℝ E = 1 ∧ ℓ ≠ 0 := by
  have hd : mvfderiv 𝓘(ℝ, E) (fun z : E ↦ ℓ z + b) y = ℓ := ContinuousLinearMap.ext fun v ↦
    (mvfderiv_eq_fderiv_apply _ y v).trans
      (DFunLike.congr_fun (ℓ.hasFDerivAt.add_const b).fderiv v)
  have hne : mvfderiv 𝓘(ℝ, E) (fun z : E ↦ ℓ z + b) y ≠ 0 ↔ ℓ ≠ 0 := by
    rw [hd]
    exact Iff.rfl
  refine ⟨fun h ↦ ⟨?_, hne.1 h.mvfderiv_ne_zero⟩, fun h ↦
    isStrictlyConcaveLevelSetAt_of_finrank_eq_one h.1 (hne.2 h.2)⟩
  obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero (hne.1 h.mvfderiv_ne_zero)
  have hpos : 0 < finrank ℝ E :=
    finrank_pos_iff_exists_ne_zero.2 ⟨v, fun hv0 ↦ hv (by rw [hv0, map_zero])⟩
  have hle : ¬2 ≤ finrank ℝ E := fun hE ↦ not_isStrictlyConcaveLevelSetAt_affine hE ℓ b y h
  omega

/-- **Check: `x(t) = t` in dimension one.** On `ℝ` the level set of the identity through any `y`
is strictly concave from the superlevel sets, since `ker dx_y = 0`. -/
theorem isStrictlyConcaveLevelSetAt_id_real (y : ℝ) :
    IsStrictlyConcaveLevelSetAt 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t) y := by
  simpa using isStrictlyConcaveLevelSetAt_affine_model_space_iff
    (ℓ := ContinuousLinearMap.id ℝ ℝ) (b := 0) (y := y) |>.2
    ⟨finrank_self ℝ, fun h ↦ one_ne_zero (DFunLike.congr_fun h 1)⟩

/-- **Check: `-|t|²` in dimension one.** On `ℝ ∖ {0}` the level sets of `-|t|²` are strictly
concave from the superlevel sets, unlike in dimension at least two
(`TauCeti.not_isStrictlyConcaveLevelSetAt_neg_norm_sq`). -/
theorem isStrictlyConcaveLevelSetOn_neg_norm_sq_real :
    IsStrictlyConcaveLevelSetOn 𝓘(ℝ, ℝ) (fun t : ℝ ↦ -‖t‖ ^ 2) {0}ᶜ :=
  isStrictlyConcaveLevelSetOn_iff.2 fun _ hy ↦
    isStrictlyConcaveLevelSetAt_neg_norm_sq_iff.2 ⟨finrank_self ℝ, hy⟩

end TauCeti
