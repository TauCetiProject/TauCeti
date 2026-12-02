/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# The round metric in stereographic coordinates

Let `v` be a unit vector of a real inner product space `E` of dimension `n + 1`. Mathlib's
stereographic projection `stereographic' n v` from `v` is a chart of the unit sphere `Sⁿ` with
values in `ℝⁿ`; it projects onto the hyperplane orthogonal to `v` through `-v`, so its inverse is

`σ⁻¹(w) = (‖w‖² + 4)⁻¹ (4 w + (‖w‖² - 4) v)`

(`stereoInvFunAux`), up to the linear isometry of `(ℝ ∙ v)ᗮ` with `ℝⁿ` used by
`stereographic'`. This file proves that `σ⁻¹` is conformal, and computes its conformal factor:
for `w`, `a`, `b` orthogonal to `v`,

`⟪dσ⁻¹_w a, dσ⁻¹_w b⟫ = (4 / (‖w‖² + 4))² ⟪a, b⟫`.

Equivalently, the round metric of the sphere (`TauCeti.sphereRoundMetric`) reads in the
stereographic chart as `(4 / (‖y‖² + 4))²` times the Euclidean metric of `ℝⁿ`. For the more common
projection onto the equatorial hyperplane, which is `y ↦ σ⁻¹(2 y)`, the factor is the familiar
`(2 / (1 + ‖y‖²))²`.

## Main results

* `TauCeti.fderiv_stereoInvFunAux_apply`: the differential of `σ⁻¹`.
* `TauCeti.inner_fderiv_stereoInvFunAux`: the conformal factor of `σ⁻¹` on the hyperplane
  orthogonal to `v`.
* `TauCeti.inner_fderiv_stereoInvFunAux_two_smul`: the conformal factor `(2 / (1 + ‖y‖²))²` of
  `y ↦ σ⁻¹ (2 J y)` for a linear isometry `J` into that hyperplane.
* `TauCeti.inner_fderiv_subtypeVal_comp_stereographic'_symm`: the conformal factor of the inverse
  of the stereographic chart `stereographic' n v`, read in `E`.
* `TauCeti.inner_mfderiv_stereographic'_symm`: the round metric pulled back along the inverse of
  the stereographic chart `stereographic' n v`.
* `TauCeti.contMDiff_stereographic'_symm_smul_sub`: smoothness of the rescaled inverse
  stereographic projection `y ↦ σ⁻¹((2 / t) (y - b))`.
* `TauCeti.range_stereographic'_symm`: the range of `(stereographic' n v).symm` is `{v}ᶜ`.
* `TauCeti.inner_mvfderiv_subtypeVal_sphere`: at the centre of the preferred chart, the differential
  of the inclusion of the sphere is an isometry from the chart coordinates.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 3
  (stereographic coordinates on the round sphere).
* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), 37–91,
  Section 3.
-/

public section

open Bundle Metric Module
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : E}

/-- The differential at `w` of the inverse `stereoInvFunAux v` of stereographic projection, which
is `w ↦ (‖w‖² + 4)⁻¹ (4 w + (‖w‖² - 4) v)`. -/
theorem fderiv_stereoInvFunAux_apply (v w a : E) :
    fderiv ℝ (stereoInvFunAux v) w a =
      (‖w‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • a + (2 * ⟪w, a⟫_ℝ) • v) -
        (2 * ⟪w, a⟫_ℝ / (‖w‖ ^ 2 + 4) ^ 2) • ((4 : ℝ) • w + (‖w‖ ^ 2 - 4) • v) := by
  have hs : ‖w‖ ^ 2 + 4 ≠ 0 := by positivity
  have hn := (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have h := ((hasDerivAt_inv hs).comp_hasFDerivAt w (hn.add_const 4)).smul
    (((hasFDerivAt_id w).const_smul (4 : ℝ)).add ((hn.sub_const 4).smul_const v))
  rw [(h.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl) :
    HasFDerivAt (stereoInvFunAux v) _ w).fderiv]
  simp only [Function.comp_apply, smul_add, neg_smul, Pi.add_apply, Pi.smul_apply, id_eq,
    add_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat, neg_apply, smul_eq_mul]
  module

/-- **Inverse stereographic projection is conformal.** For a unit vector `v` and vectors `w`, `a`,
`b` orthogonal to `v`, the differential of `σ⁻¹ = stereoInvFunAux v` at `w` satisfies
`⟪dσ⁻¹_w a, dσ⁻¹_w b⟫ = (4 / (‖w‖² + 4))² ⟪a, b⟫`. -/
theorem inner_fderiv_stereoInvFunAux (hv : ‖v‖ = 1) {w a b : E} (hw : w ∈ (ℝ ∙ v)ᗮ)
    (ha : a ∈ (ℝ ∙ v)ᗮ) (hb : b ∈ (ℝ ∙ v)ᗮ) :
    ⟪fderiv ℝ (stereoInvFunAux v) w a, fderiv ℝ (stereoInvFunAux v) w b⟫_ℝ =
      (4 / (‖w‖ ^ 2 + 4)) ^ 2 * ⟪a, b⟫_ℝ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw ha hb
  have hs : ‖w‖ ^ 2 + 4 ≠ 0 := by positivity
  rw [fderiv_stereoInvFunAux_apply, fderiv_stereoInvFunAux_apply]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hv,
    real_inner_comm v, real_inner_comm w a, hw, ha, hb]
  field_simp
  ring

/-- **The conformal factor of equatorial stereographic coordinates.** For a unit vector `v` and a
linear isometry `J` of a real inner product space `F` into the hyperplane orthogonal to `v`, the
map `y ↦ σ⁻¹ (2 J y)` satisfies `⟪dσ⁻¹ a, dσ⁻¹ b⟫ = (2 / (1 + ‖y‖²))² ⟪a, b⟫` at `y`. -/
theorem inner_fderiv_stereoInvFunAux_two_smul {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (hv : ‖v‖ = 1) (J : F →ₗᵢ[ℝ] E) (hJ : ∀ c, J c ∈ (ℝ ∙ v)ᗮ)
    (y a b : F) :
    ⟪fderiv ℝ (fun w ↦ stereoInvFunAux v ((2 : ℝ) • J w)) y a,
      fderiv ℝ (fun w ↦ stereoInvFunAux v ((2 : ℝ) • J w)) y b⟫_ℝ =
      (2 / (1 + ‖y‖ ^ 2)) ^ 2 * ⟪a, b⟫_ℝ := by
  set L : F →L[ℝ] E := (2 : ℝ) • J.toContinuousLinearMap
  have hL (c : F) : L c ∈ (ℝ ∙ v)ᗮ := Submodule.smul_mem _ _ (hJ c)
  have hd : HasFDerivAt (fun w ↦ stereoInvFunAux v ((2 : ℝ) • J w))
      ((fderiv ℝ (stereoInvFunAux v) (L y)).comp L) y :=
    ((contDiff_stereoInvFunAux (m := 1)).differentiable one_ne_zero _).hasFDerivAt.comp y
      L.hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    inner_fderiv_stereoInvFunAux hv (hL y) (hL a) (hL b)]
  simp only [L, smul_apply, LinearIsometry.coe_toContinuousLinearMap,
    norm_smul, LinearIsometry.norm_map, Real.norm_eq_abs, abs_two, real_inner_smul_left,
    real_inner_smul_right, LinearIsometry.inner_map_map]
  field_simp
  ring

variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- **The inverse stereographic chart is conformal.** Read in `E`, the inverse of the
stereographic chart `stereographic' n v` of the unit sphere scales the Euclidean inner product of
`ℝⁿ` by `(4 / (‖y‖² + 4))²` at `y`. -/
theorem inner_fderiv_subtypeVal_comp_stereographic'_symm (v : sphere (0 : E) 1)
    (y a b : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (((↑) : sphere (0 : E) 1 → E) ∘ (stereographic' n v).symm) y a,
      fderiv ℝ (((↑) : sphere (0 : E) 1 → E) ∘ (stereographic' n v).symm) y b⟫_ℝ =
      (4 / (‖y‖ ^ 2 + 4)) ^ 2 * ⟪a, b⟫_ℝ := by
  set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere v)).repr
  -- Read in `E`, the inverse chart is `σ⁻¹` precomposed with the isometry `U.symm`.
  have hfun : ((↑) : sphere (0 : E) 1 → E) ∘ (stereographic' n v).symm =
      stereoInvFunAux (v : E) ∘ ((↑) : (ℝ ∙ (v : E))ᗮ → E) ∘ U.symm :=
    coe_comp_stereographic'_symm v
  have hL : HasFDerivAt (((↑) : (ℝ ∙ (v : E))ᗮ → E) ∘ U.symm)
      ((ℝ ∙ (v : E))ᗮ.subtypeL.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap) y :=
    ((ℝ ∙ (v : E))ᗮ.subtypeL.comp
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt
  rw [hfun, (((contDiff_stereoInvFunAux (m := 1)).differentiable one_ne_zero _).hasFDerivAt.comp y
    hL).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, Submodule.subtypeL_apply]
  rw [inner_fderiv_stereoInvFunAux (norm_eq_of_mem_sphere v) (U.symm y).property (U.symm a).property
      (U.symm b).property,
    Submodule.norm_coe, LinearIsometryEquiv.norm_map, ← Submodule.coe_inner,
    LinearIsometryEquiv.inner_map_map]

/-- **The round metric in stereographic coordinates.** Pulled back along the inverse of the
stereographic chart `stereographic' n v` of the unit sphere, the round metric is
`(4 / (‖y‖² + 4))²` times the Euclidean metric of `ℝⁿ` at `y`. -/
theorem inner_mfderiv_stereographic'_symm (v : sphere (0 : E) 1)
    (y a b : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (mfderiv (𝓡 n) (𝓡 n) (stereographic' n v).symm y a)
        (mfderiv (𝓡 n) (𝓡 n) (stereographic' n v).symm y b) =
      (4 / (‖y‖ ^ 2 + 4)) ^ 2 * inner ℝ a b := by
  have hsymm : MDifferentiableAt (𝓡 n) (𝓡 n) (stereographic' n v).symm y :=
    mdifferentiableAt_atlas_symm (e := stereographic' n v) (Exists.intro v rfl) (by simp)
  have hd (c : TangentSpace (𝓡 n) y) :
      mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) _
          (mfderiv (𝓡 n) (𝓡 n) (stereographic' n v).symm y c) =
        fderiv ℝ (((↑) : sphere (0 : E) 1 → E) ∘ (stereographic' n v).symm) y c := by
    rw [← mvfderiv_comp_apply y ((contMDiff_coe_sphere _).mdifferentiableAt one_ne_zero) hsymm,
      mvfderiv_eq_fderiv]
    -- `NormedSpace.fromTangentSpace y` is the identity of the model space, by definition.
    rfl
  rw [inner_tangentSpace_sphere, hd a, hd b, inner_fderiv_subtypeVal_comp_stereographic'_symm]

/-- **Smoothness of rescaled inverse stereographic projection.** For any scale `t : ℝ` and centre
`b : ℝⁿ`, the map `x ↦ σ⁻¹((2 / t) (x - b))` into the unit sphere is `C^k` for every `k : ℕ∞ω`
(when `t = 0`, Lean's division convention `2 / 0 = 0` gives the constant map to the antipode
`-v`). -/
theorem contMDiff_stereographic'_symm_smul_sub {k : ℕ∞ω} (v : sphere (0 : E) 1) (t : ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    ContMDiff (𝓡 n) (𝓡 n) k ((stereographic' n v).symm ∘ fun y ↦ (2 / t) • (y - b)) :=
  (isSmoothEmbedding_stereographic'_symm v).contMDiff.comp
    ((contDiff_id.sub contDiff_const).const_smul (2 / t)).contMDiff

/-- The inverse stereographic chart from `v` has range `{v}ᶜ`. -/
theorem range_stereographic'_symm (v : sphere (0 : E) 1) :
    Set.range (stereographic' n v).symm = {v}ᶜ := by
  rw [← Set.image_univ, ← stereographic'_target (n := n) v,
    (stereographic' n v).symm_image_target_eq_source, stereographic'_source]

/-- **The preferred chart is isometric at its centre.** The preferred chart of the unit sphere at
`x` is stereographic projection from `-x`, which sends `x` to the origin, where the conformal factor
`(4 / (‖y‖² + 4))²` is one. So the differential at `x` of the inclusion of the sphere preserves the
Euclidean inner product of the chart coordinates `tangentSpaceCastModel (𝓡 n) x` of tangent
vectors. -/
theorem inner_mvfderiv_subtypeVal_sphere (x : sphere (0 : E) 1) (a b : TangentSpace (𝓡 n) x) :
    inner ℝ (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x a)
        (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x b) =
      inner ℝ (tangentSpaceCastModel (𝓡 n) x a) (tangentSpaceCastModel (𝓡 n) x b) := by
  -- The preferred chart at `x` is `stereographic' n (-x)`, which sends `x` to the origin.
  rw [mvfderiv_apply_eq_fderiv_comp_extChartAt_symm, mvfderiv_apply_eq_fderiv_comp_extChartAt_symm,
    extChartAt_sphere_apply_self, extChartAt_coe_symm, modelWithCornersSelf_coe_symm,
    Function.comp_id, chartAt_sphere, inner_fderiv_subtypeVal_comp_stereographic'_symm]
  norm_num

end TauCeti
