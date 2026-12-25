/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Stereographic balls of a unit sphere

Scaling the coordinate of inverse stereographic projection by two gives a chart whose
antipodal partner is related to it by inversion in the unit sphere of the model space.
In the original stereographic coordinates, the antipodal map is negative inversion in
the sphere of radius two.
-/

public section

noncomputable section

open Set Function Topology EuclideanGeometry
open scoped Manifold ContDiff

namespace TauCeti

open Metric Module

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  [Fact (finrank ℝ F = n + 1)]

/-- The **coordinate ball of the unit sphere centred at `-v`**: the inverse of the stereographic
projection `stereographic' n v` from `v`, precomposed with the dilation by `2`. The dilation
rescales the projection so that inversion in the unit sphere of the model space gives the
antipodal chart `w ↦ -sphereBall v (-w)` on nonzero coordinates. -/
def sphereBall (v : sphere (0 : F) 1) (w : EuclideanSpace ℝ (Fin n)) : sphere (0 : F) 1 :=
  (stereographic' n v).symm ((2 : ℝ) • w)

theorem sphereBall_apply (v : sphere (0 : F) 1) (w : EuclideanSpace ℝ (Fin n)) :
    sphereBall v w = (stereographic' n v).symm ((2 : ℝ) • w) := (rfl)

/-- The coordinates of a point of the ball `sphereBall v`, in the ambient space. -/
private theorem coe_sphereBall (v : sphere (0 : F) 1) (w : EuclideanSpace ℝ (Fin n)) :
    (sphereBall v w : F) = (4 * ‖w‖ ^ 2 + 4)⁻¹ • ((8 : ℝ) •
      ((OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v)).repr.symm w
        : F) + (4 * ‖w‖ ^ 2 - 4) • (v : F)) := by
  rw [sphereBall, stereographic'_symm_apply]
  simp only [map_smul, Submodule.coe_smul, norm_smul, Submodule.norm_coe,
    LinearIsometryEquiv.norm_map, Real.norm_ofNat, smul_add, smul_smul]
  congr 2 <;> ring

/-- The ball `sphereBall v` is centred at `-v`. -/
@[simp]
theorem sphereBall_zero (v : sphere (0 : F) 1) : sphereBall (n := n) v 0 = -v := by
  ext
  rw [coe_sphereBall]
  simp only [norm_zero, map_zero, Submodule.coe_zero, smul_zero, zero_add, smul_smul,
    coe_neg_sphere]
  norm_num

/-- Away from its centre, the ball `sphereBall v` read through the inversion in the unit sphere is
the antipode of the ball `sphereBall v` read through `w ↦ -w`. -/
theorem sphereBall_inversion (v : sphere (0 : F) 1) {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    sphereBall v (inversion 0 1 w) = -sphereBall v (-w) := by
  ext
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [coe_sphereBall, coe_neg_sphere, coe_sphereBall]
  simp only [inversion, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, norm_smul,
    norm_neg, map_smul, map_neg, Submodule.coe_smul, Submodule.coe_neg, smul_neg, smul_add,
    smul_smul, neg_add, ← neg_smul, norm_pow, norm_div, norm_one, Real.norm_eq_abs, abs_norm]
  congr 2
  · field_simp; ring
  · field_simp; ring

/-- In stereographic coordinates, the antipode of a point with nonzero coordinate `y`
has coordinate `-(4 / ‖y‖ ^ 2) • y`. -/
theorem stereographic'_symm_neg_inversion (v : sphere (0 : F) 1)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    (stereographic' n v).symm (-(4 / ‖y‖ ^ 2) • y) = -(stereographic' n v).symm y := by
  set w := (-(2 : ℝ)⁻¹) • y with hw
  have hw0 : w ≠ 0 := smul_ne_zero (by norm_num) hy
  have hnorm : ‖w‖ = ‖y‖ / 2 := by
    norm_num [hw, norm_smul, Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
  have hinv : (2 : ℝ) • inversion 0 1 w = -(4 / ‖y‖ ^ 2) • y := by
    simp only [inversion_def, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
    rw [hnorm, hw, smul_smul, smul_smul]
    congr 1
    field_simp [norm_ne_zero_iff.mpr hy]
    ring
  have hneg : (2 : ℝ) • -w = y := by
    have hn : -w = (2 : ℝ)⁻¹ • y := by simp [hw]
    rw [hn, smul_smul]
    norm_num
  simpa only [sphereBall, hinv, hneg] using sphereBall_inversion v hw0

/-- The ball `sphereBall v` covers the sphere except the point `v`. -/
@[simp]
theorem range_sphereBall (v : sphere (0 : F) 1) : range (sphereBall (n := n) v) = {v}ᶜ := by
  have h2 : range (fun w : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) • w) = univ :=
    (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).surjective.range_eq
  rw [← stereographic'_source (n := n) v, ← (stereographic' n v).symm_image_target_eq_source,
    stereographic'_target, ← h2, ← range_comp]
  rfl

/-- The rescaled inverse stereographic projection is an open embedding. -/
theorem isOpenEmbedding_sphereBall (v : sphere (0 : F) 1) :
    IsOpenEmbedding (sphereBall (n := n) v) :=
  ((stereographic' n v).symm.isOpenEmbedding (by simp)).comp
    (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).isOpenEmbedding

/-- The antipodal stereographic ball is an open embedding. -/
theorem isOpenEmbedding_neg_sphereBall_neg (v : sphere (0 : F) 1) :
    IsOpenEmbedding (fun w ↦ -sphereBall (n := n) v (-w)) :=
  (Homeomorph.neg _).isOpenEmbedding.comp
    ((isOpenEmbedding_sphereBall v).comp (Homeomorph.neg _).isOpenEmbedding)

/-- The ball `sphereBall v` is a `C^m` local diffeomorphism, for every `m`. -/
theorem isLocalDiffeomorph_sphereBall (v : sphere (0 : F) 1) (m : ℕ∞ω) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) m (sphereBall (n := n) v) := fun w ↦ by
  have : IsManifold (𝓡 n) m (sphere (0 : F) 1) := .of_le le_top
  have hchart : stereographic' n v ∈ IsManifold.maximalAtlas (𝓡 n) m (sphere (0 : F) 1) :=
    IsManifold.subset_maximalAtlas ⟨v, rfl⟩
  -- The dilation by `2`, as a diffeomorphism of the model space.
  let δ : EuclideanSpace ℝ (Fin n) ≃ₘ^m⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n) :=
    { toEquiv := (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).toEquiv
      contMDiff_toFun := (contDiff_const_smul (2 : ℝ)).contMDiff
      contMDiff_invFun := (contDiff_const_smul (2⁻¹ : ℝ)).contMDiff }
  exact (δ.isLocalDiffeomorph w).comp (hg :=
    (stereographic' n v).isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hchart (by simp))

/-- The antipodal ball `w ↦ -sphereBall v (-w)` is a `C^m` local diffeomorphism. -/
theorem isLocalDiffeomorph_neg_sphereBall_neg (v : sphere (0 : F) 1) (m : ℕ∞ω) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) m fun w ↦ -sphereBall (n := n) v (-w) := fun w ↦ by
  -- The antipodal maps of the model space and of the sphere, as diffeomorphisms.
  let μ : EuclideanSpace ℝ (Fin n) ≃ₘ^m⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n) :=
    { toEquiv := Equiv.neg _
      contMDiff_toFun := contDiff_neg.contMDiff
      contMDiff_invFun := contDiff_neg.contMDiff }
  let ν : sphere (0 : F) 1 ≃ₘ^m⟮𝓡 n, 𝓡 n⟯ sphere (0 : F) 1 :=
    { toEquiv := Equiv.neg _
      contMDiff_toFun := contMDiff_neg_sphere
      contMDiff_invFun := contMDiff_neg_sphere }
  exact (μ.isLocalDiffeomorph w).comp
    (hg := (isLocalDiffeomorph_sphereBall v m (-w)).comp (hg := ν.isLocalDiffeomorph _))

end TauCeti
