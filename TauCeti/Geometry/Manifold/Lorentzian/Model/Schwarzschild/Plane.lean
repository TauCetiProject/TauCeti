/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.WarpedProd
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Nondegenerate
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.ConstantCurvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Einstein
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.VectorField.Constant
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Schwarzschild-type planes

Let `U` be an open set of real numbers. The *Schwarzschild-type plane* of a function `F` is `ℝ × U`,
with coordinates `(t, r)`, and the metric

`g = -F(r) dt² + F(r)⁻¹ dr²`.

The Schwarzschild plane is the case `F = 1 - 2m/r`. On a Schwarzschild-type plane

`g(grad r, grad r) = F(r)` and `∇_v (grad r) = (F'(r) / 2) v`,

so the Hessian of `r` is `(F'/2) g`. Applying the curvature tensor to `grad r` gives the Gauss
curvature `-F''(r) / 2`. Hence the warped product `g + r² g₂` with a semi-Riemannian manifold
`(N, g₂)` of dimension `n` has the Ricci tensor

`-(F''/2 + n F' / (2r)) g + Ric₂ - (r F' + (n - 1) F) g₂`.

For the round unit sphere `S²` this is `-(F''/2 + F'/r) g + (1 - r F' - F) g_{S²}`.

The function `F` may have either sign, and is nonzero on `U` because `g` is nondegenerate. Where
`F > 0` the field `∂_t` is timelike and the metric is static; where `F < 0`, as in the region
`r < 2m` for `F = 1 - 2m/r`, the field `∂_t` is spacelike.

## Main definitions

* `TauCeti.Manifold.IsSchwarzschildTypePlane`: a nondegenerate metric on `ℝ × U` is
  `-F dt² + F⁻¹ dr²`.

## Main results

* `TauCeti.Manifold.IsSchwarzschildTypePlane.ne_zero`: `F` does not vanish on `U`.
* `TauCeti.Manifold.IsSchwarzschildTypePlane.apply_gradient_radius_gradient_radius`:
  `g(grad r, grad r) = F`.
* `TauCeti.Manifold.IsSchwarzschildTypePlane.cov_gradient_radius`: the Hessian of `r`.
* `TauCeti.Manifold.IsSchwarzschildTypePlane.curvatureTensor_eq_smul_apply_sub`: the plane has
  Gauss curvature `-F'' / 2`.
* `TauCeti.Manifold.IsSchwarzschildTypePlane.ricciTensor_warpedProdTangentSpace`: the Ricci tensor
  of the warped product `g + r² g₂`.
* `TauCeti.Manifold.IsSchwarzschildTypePlane.ricciTensor_warpedProdTangentSpace_sphere`: the case
  of the round unit sphere `Sⁿ`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 7, Corollary 43 (the Ricci tensor of a warped product), and Chapter 13 (the Schwarzschild
  plane).
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open ContMDiffNondegenerateMetric

variable {U : Opens ℝ} {F : ℝ → ℝ} {k : ℕ∞ω}

/-- The nondegenerate metric `g` on `ℝ × U`, with coordinates `(t, r)`, is the
**Schwarzschild-type plane metric** `-F(r) dt² + F(r)⁻¹ dr²`. The function `F` may have either
sign, so `∂_t` need not be timelike. -/
def IsSchwarzschildTypePlane
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod 𝓘(ℝ)) (M := ℝ × U) k) (F : ℝ → ℝ) : Prop :=
  ∀ (p : ℝ × U) (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p),
    g p v w =
      -(F p.2 *
          (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 *
            NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1)) +
        (F p.2)⁻¹ *
          (NormedSpace.fromTangentSpace (p.2 : ℝ)
              (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.2 (tangentSpaceProdEquiv p v).2) *
            NormedSpace.fromTangentSpace (p.2 : ℝ)
              (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.2 (tangentSpaceProdEquiv p w).2))

variable {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod 𝓘(ℝ)) (M := ℝ × U) k}

/-- A metric on `ℝ × U` is the Schwarzschild-type plane metric of `F` exactly when it is given
by the formula `-F dt² + F⁻¹ dr²`. -/
theorem isSchwarzschildTypePlane_iff :
    IsSchwarzschildTypePlane g F ↔ ∀ (p : ℝ × U) (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p),
      g p v w =
        -(F p.2 *
            (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 *
              NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1)) +
          (F p.2)⁻¹ *
            (NormedSpace.fromTangentSpace (p.2 : ℝ)
                (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.2 (tangentSpaceProdEquiv p v).2) *
              NormedSpace.fromTangentSpace (p.2 : ℝ)
                (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.2 (tangentSpaceProdEquiv p w).2)) :=
  Iff.rfl

/-! ### Coordinates -/

/-- The `t`-component of a tangent vector. -/
private def tComp (p : ℝ × U) : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p →ₗ[ℝ] ℝ :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.fst ℝ _ _ ∘ₗ (tangentSpaceProdEquiv p).toLinearEquiv.toLinearMap

/-- The `r`-component of a tangent vector. -/
private def rComp (p : ℝ × U) : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p →ₗ[ℝ] ℝ :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.2 : ℝ)).toLinearEquiv.toLinearMap ∘ₗ
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.2).toLinearEquiv.toLinearMap ∘ₗ
      LinearMap.snd ℝ _ _ ∘ₗ (tangentSpaceProdEquiv p).toLinearEquiv.toLinearMap

private theorem tComp_apply (p : ℝ × U) (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    tComp p v = NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 := rfl

private theorem rComp_apply (p : ℝ × U) (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    rComp p v = NormedSpace.fromTangentSpace (p.2 : ℝ)
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.2 (tangentSpaceProdEquiv p v).2) := rfl

private theorem ext_comp {p : ℝ × U} {v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p}
    (ht : tComp p v = tComp p w) (hr : rComp p v = rComp p w) : v = w := by
  rw [tComp_apply, tComp_apply] at ht
  rw [rComp_apply, rComp_apply] at hr
  exact (tangentSpaceProdEquiv p).injective (Prod.ext
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).injective ht)
    ((tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.2).injective
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.2 : ℝ)).injective hr)))

private theorem contMDiff_radius :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) k (fun p : ℝ × U ↦ (p.2 : ℝ)) :=
  contMDiff_subtypeVal.comp contMDiff_snd

private theorem mvfderiv_radius (p : ℝ × U) (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (fun p : ℝ × U ↦ (p.2 : ℝ)) p v = rComp p v := by
  refine (mvfderiv_comp_snd_apply (I := 𝓘(ℝ)) (Subtype.val : U → ℝ) p v).trans ?_
  rw [rComp_apply, tangentSpaceProdEquiv_apply, NormedSpace.fromTangentSpace_apply]
  exact (mvfderiv_subtype_val_apply p.2 v.2).trans (tangentSpaceOpenEquiv_apply p.2 v.2).symm

/-- The differential of a function of the radius. -/
private theorem mvfderiv_comp_radius {φ : ℝ → ℝ} {φ' : ℝ} {p : ℝ × U}
    (hφ : HasDerivAt φ φ' p.2) (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (fun p : ℝ × U ↦ φ p.2) p v = φ' * rComp p v := by
  refine (mvfderiv_comp_apply_of_differentiableAt (φ := φ)
    (g := fun p : ℝ × U ↦ (p.2 : ℝ)) hφ.differentiableAt
    (contMDiff_radius.mdifferentiable one_ne_zero p) v).trans ?_
  rw [mvfderiv_radius, fderiv_eq_smul_deriv, hφ.deriv, smul_eq_mul, mul_comm]

/-- The coordinate field `∂_t`. -/
private def timeField (p : ℝ × U) : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p :=
  prodVectorField (constVectorField (1 : ℝ)) 0 p

/-- The unit field on `U`. -/
private def unitField (r : U) : TangentSpace 𝓘(ℝ) r :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) r).symm (constVectorField (1 : ℝ) (r : ℝ))

/-- The coordinate field `∂_r`. -/
private def radialField (p : ℝ × U) : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p :=
  prodVectorField 0 unitField p

private theorem tComp_timeField (p : ℝ × U) : tComp p (timeField p) = 1 := by
  rw [tComp_apply, timeField, tangentSpaceProdEquiv_prodVectorField, constVectorField_apply,
    ContinuousLinearEquiv.apply_symm_apply]

private theorem rComp_timeField (p : ℝ × U) : rComp p (timeField p) = 0 := by
  rw [rComp_apply, timeField, tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, map_zero,
    map_zero]

private theorem tComp_radialField (p : ℝ × U) : tComp p (radialField p) = 0 := by
  rw [tComp_apply, radialField, tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, map_zero]

private theorem rComp_radialField (p : ℝ × U) : rComp p (radialField p) = 1 := by
  rw [rComp_apply, radialField, tangentSpaceProdEquiv_prodVectorField, unitField,
    ContinuousLinearEquiv.apply_symm_apply, constVectorField_apply,
    ContinuousLinearEquiv.apply_symm_apply]

private theorem contMDiff_unitField : CMDiff ∞ (T% (unitField (U := U))) :=
  contMDiff_restrictOpen_vectorField (contMDiff_constVectorField (1 : ℝ)) U

private theorem contMDiff_radialField : CMDiff ∞ (T% (radialField (U := U))) :=
  contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))) contMDiff_unitField

private theorem mdifferentiableAt_timeField (p : ℝ × U) : MDiffAt (T% (timeField (U := U))) p :=
  mdifferentiableAt_prodVectorField (mdifferentiable_constVectorField (1 : ℝ) p.1)
    (mdifferentiableAt_zeroSection ..)

/-! ### The gradient of the radius -/

/-- The gradient of the radius. -/
private abbrev gradRadius (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod 𝓘(ℝ)) (M := ℝ × U) k)
    (p : ℝ × U) : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p :=
  g.gradient (fun p : ℝ × U ↦ (p.2 : ℝ)) p

namespace IsSchwarzschildTypePlane

private theorem apply_eq (h : IsSchwarzschildTypePlane g F) (p : ℝ × U)
    (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    g p v w = -(F p.2 * (tComp p v * tComp p w)) + (F p.2)⁻¹ * (rComp p v * rComp p w) :=
  h p v w

/-- The function `F` of a Schwarzschild-type plane does not vanish, since the metric is
nondegenerate. -/
theorem ne_zero (h : IsSchwarzschildTypePlane g F) (r : U) : F r ≠ 0 := by
  intro hF
  have h0 : timeField ((0 : ℝ), r) = 0 := (g.nondegenerate ((0 : ℝ), r)).1 _ fun w ↦ by
    rw [ContinuousLinearMap.toBilinForm_apply, h.apply_eq, hF]
    simp
  simpa [h0] using tComp_timeField ((0 : ℝ), r)

private theorem gradRadius_eq (h : IsSchwarzschildTypePlane g F) (p : ℝ × U) :
    gradRadius g p = F p.2 • radialField p := by
  symm
  rw [eq_gradient_iff]
  intro w
  rw [mvfderiv_radius, map_smul, smul_apply, h.apply_eq, tComp_radialField, rComp_radialField,
    smul_eq_mul]
  field_simp [h.ne_zero p.2]
  ring

private theorem tComp_gradRadius (h : IsSchwarzschildTypePlane g F) (p : ℝ × U) :
    tComp p (gradRadius g p) = 0 := by
  rw [h.gradRadius_eq, map_smul, tComp_radialField, smul_zero]

private theorem rComp_gradRadius (h : IsSchwarzschildTypePlane g F) (p : ℝ × U) :
    rComp p (gradRadius g p) = F p.2 := by
  rw [h.gradRadius_eq, map_smul, rComp_radialField, smul_eq_mul, mul_one]

/-- On a Schwarzschild-type plane `g(grad r, grad r) = F(r)`. -/
theorem apply_gradient_radius_gradient_radius (h : IsSchwarzschildTypePlane g F) (p : ℝ × U) :
    g p (g.gradient (fun q ↦ (q.2 : ℝ)) p) (g.gradient (fun q ↦ (q.2 : ℝ)) p) = F p.2 := by
  rw [apply_gradient_left, mvfderiv_radius, h.rComp_gradRadius]

/-- The fields `∂_t` and `grad r` span the tangent spaces. -/
private theorem eq_smul_gradRadius_add_smul_timeField (h : IsSchwarzschildTypePlane g F) (p : ℝ × U)
    (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    v = (rComp p v / F p.2) • gradRadius g p + tComp p v • timeField p := by
  refine ext_comp ?_ ?_
  · rw [map_add, map_smul, map_smul, h.tComp_gradRadius, tComp_timeField]
    simp
  · rw [map_add, map_smul, map_smul, h.rComp_gradRadius, rComp_timeField, smul_zero, add_zero,
      smul_eq_mul, div_mul_cancel₀ _ (h.ne_zero p.2)]

/-- The gradient of the radius is smooth when `F` is. -/
private theorem contMDiff_gradRadius (h : IsSchwarzschildTypePlane g F) (hF : ContDiffOn ℝ ∞ F U) :
    CMDiff ∞ (T% (gradRadius g)) := by
  rw [show gradRadius g = fun p ↦ F p.2 • radialField p from funext h.gradRadius_eq]
  exact (hF.contMDiff_comp_subtypeVal.comp contMDiff_snd).smul_section contMDiff_radialField

/-! ### The Levi-Civita connection and the curvature -/

variable {D : CovariantDerivative (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × ℝ)
  (fun p : ℝ × U ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p)}

/-- `∇_{grad r} (grad r) = (F' / 2) grad r`. -/
private theorem cov_gradRadius_gradRadius (h : IsSchwarzschildTypePlane g F) (hk : 1 ≤ k)
    (hD : g.IsLeviCivitaConnection D) {p : ℝ × U} (hF : DifferentiableAt ℝ F p.2) :
    D (gradRadius g) p (gradRadius g p) = (deriv F p.2 / 2) • gradRadius g p := by
  have hsq : (fun q ↦ g q (gradRadius g q) (gradRadius g q)) = fun q : ℝ × U ↦ F q.2 :=
    funext h.apply_gradient_radius_gradient_radius
  have hgrad : g.gradient (fun q : ℝ × U ↦ F q.2) p = deriv F p.2 • gradRadius g p := by
    symm
    rw [eq_gradient_iff]
    intro w
    rw [mvfderiv_comp_radius hF.hasDerivAt, map_smul, smul_apply, apply_gradient_left,
      mvfderiv_radius, smul_eq_mul]
  rw [hD.cov_gradient_gradient hk contMDiff_radius.contMDiffAt, hsq, hgrad, smul_smul]
  congr 1
  ring

/-- `g(∇_{∂_t} ∂_t, ∂_r) = F' / 2`. -/
private theorem apply_cov_timeField_timeField_radialField (h : IsSchwarzschildTypePlane g F)
    (hD : g.IsLeviCivitaConnection D) {p : ℝ × U} (hF : DifferentiableAt ℝ F p.2) :
    g p (D timeField p (timeField p)) (radialField p) = deriv F p.2 / 2 := by
  have hK := hD.two_apply_eq_koszul (mdifferentiableAt_timeField p)
    (mdifferentiableAt_timeField p) (contMDiff_radialField.mdifferentiable (by simp) p)
  have hTR : (fun q ↦ g q (timeField q) (radialField q)) = fun _ ↦ 0 := funext fun q ↦ by
    rw [h.apply_eq, rComp_timeField, tComp_radialField]
    simp
  have hRT : (fun q ↦ g q (radialField q) (timeField q)) = fun _ ↦ 0 := by
    simpa only [ContMDiffNondegenerateMetric.apply_comm] using hTR
  have hTT : (fun q ↦ g q (timeField q) (timeField q)) = fun q : ℝ × U ↦ -F q.2 :=
    funext fun q ↦ by
      rw [h.apply_eq, tComp_timeField, rComp_timeField]
      ring
  have : IsManifold 𝓘(ℝ) (minSmoothness ℝ 2) ℝ := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ) (minSmoothness ℝ 2) U := .of_le (n := ∞) (by simp)
  have hbr : mlieBracket (𝓘(ℝ).prod 𝓘(ℝ)) (timeField (U := U)) radialField p = 0 :=
    mlieBracket_prodVectorField_horizontal_vertical
      (mdifferentiable_constVectorField (1 : ℝ) p.1)
      (contMDiff_unitField.mdifferentiable (by simp) p.2)
  rw [ContMDiffNondegenerateMetric.koszul_apply, hTR, hRT, hTT, hbr, mlieBracket_self,
    mvfderiv_comp_radius (φ := fun r ↦ -F r) hF.hasDerivAt.neg, rComp_radialField] at hK
  simp only [mvfderiv_const, zero_apply, map_zero, Pi.zero_apply] at hK
  linarith

/-- `∇_{∂_t} (grad r) = (F' / 2) ∂_t`. -/
private theorem cov_gradRadius_timeField (h : IsSchwarzschildTypePlane g F) (hk : 1 ≤ k)
    (hD : g.IsLeviCivitaConnection D) {p : ℝ × U} (hF : DifferentiableAt ℝ F p.2) :
    D (gradRadius g) p (timeField p) = (deriv F p.2 / 2) • timeField p := by
  have hr : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 2 (fun p : ℝ × U ↦ (p.2 : ℝ)) p :=
    contMDiff_radius.contMDiffAt
  have h1 : g p (timeField p) (gradRadius g p) = 0 := by
    rw [apply_gradient_right, mvfderiv_radius, rComp_timeField]
  have h2 : g p (timeField p) (timeField p) = -F p.2 := by
    rw [h.apply_eq, tComp_timeField, rComp_timeField]
    ring
  have h3 : g p (D (gradRadius g) p (timeField p)) (gradRadius g p) = 0 := by
    rw [hD.apply_gradient_comm hk hr, h.cov_gradRadius_gradRadius hk hD hF, map_smul, smul_apply,
      apply_gradient_left, mvfderiv_radius, rComp_timeField, smul_zero]
  have h4 : g p (D (gradRadius g) p (timeField p)) (timeField p) = -(deriv F p.2 / 2 * F p.2) := by
    have h5 := hD.isMetricCompatible.apply_gradient_eq_mvfderiv_sub hk hr
      (mdifferentiableAt_timeField p) (timeField p)
    have h6 : (fun q ↦ mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (fun p : ℝ × U ↦ (p.2 : ℝ)) q (timeField q)) =
        fun _ ↦ 0 := funext fun q ↦ by rw [mvfderiv_radius, rComp_timeField]
    rw [h6, mvfderiv_const, zero_apply, zero_sub, ← g.apply_gradient_right,
      show g.gradient (fun p : ℝ × U ↦ (p.2 : ℝ)) p = _ from h.gradRadius_eq p, map_smul,
      h.apply_cov_timeField_timeField_radialField hD hF, smul_eq_mul, mul_comm] at h5
    exact h5
  refine sub_eq_zero.mp ((g.nondegenerate p).1 _ fun w ↦ ?_)
  rw [ContinuousLinearMap.toBilinForm_apply, h.eq_smul_gradRadius_add_smul_timeField p w]
  simp only [map_sub, map_add, map_smul, sub_apply, smul_apply, h1, h2, h3, h4, smul_eq_mul]
  ring

/-- **The Hessian of the radius** on a Schwarzschild-type plane: `∇_v (grad r) = (F'(r) / 2) v`. -/
theorem cov_gradient_radius (h : IsSchwarzschildTypePlane g F) (hk : 1 ≤ k)
    (hD : g.IsLeviCivitaConnection D) {p : ℝ × U} (hF : DifferentiableAt ℝ F p.2)
    (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    D (g.gradient fun q ↦ (q.2 : ℝ)) p v = (deriv F p.2 / 2) • v := by
  rw [h.eq_smul_gradRadius_add_smul_timeField p v, map_add, map_smul, map_smul,
    h.cov_gradRadius_gradRadius hk hD hF, h.cov_gradRadius_timeField hk hD hF]
  module

/-- **A Schwarzschild-type plane has Gauss curvature `-F''(r) / 2`**: if its Levi-Civita
connection is smooth, then `R(u, v) w = (-F''(r) / 2) (g(v, w) u - g(u, w) v)`. -/
theorem curvatureTensor_eq_smul_apply_sub [ContMDiffCovariantDerivative D ∞]
    (h : IsSchwarzschildTypePlane g F) (hk : 2 ≤ k) (hD : g.IsLeviCivitaConnection D)
    (hF : ContDiffOn ℝ ∞ F U) (p : ℝ × U) (u v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    D.curvatureTensor p u v w =
      (-(deriv (deriv F) p.2 / 2)) • (g p v w • u - g p u w • v) := by
  have hF' : ContDiffOn ℝ ∞ (deriv F) U := hF.deriv_of_isOpen U.isOpen (by simp)
  have ha : HasDerivAt (fun r : ℝ ↦ deriv F r / 2) (deriv (deriv F) p.2 / 2) p.2 :=
    ((hF'.contDiffAt (U.isOpen.mem_nhds p.2.property)).differentiableAt
      (by simp)).hasDerivAt.div_const 2
  refine hD.isMetricCompatible.curvatureTensor_eq_smul_apply_sub_of_span_pair hk
    (e₁ := gradRadius g p) (e₂ := timeField p)
    (fun w ↦ ⟨_, _, h.eq_smul_gradRadius_add_smul_timeField p w⟩) (fun u v ↦ ?_) u v w
  rw [D.curvatureTensor_apply_of_cov_eq_smul hD.isTorsionFree (h.contMDiff_gradRadius hF)
    (a := fun q ↦ deriv F q.2 / 2)
    (fun q ↦ h.cov_gradient_radius (one_le_two.trans hk) hD
      ((hF.contDiffAt (U.isOpen.mem_nhds q.2.property)).differentiableAt (by simp)))
    (MDifferentiableAt.comp (g := fun r : ℝ ↦ deriv F r / 2) p
      ha.differentiableAt.mdifferentiableAt (contMDiff_radius.mdifferentiable one_ne_zero p)),
    mvfderiv_comp_radius ha, mvfderiv_comp_radius ha, apply_gradient_right,
    apply_gradient_right, mvfderiv_radius, mvfderiv_radius]
  module

/-! ### Warped products over the plane -/

section WarpedProd

variable [ContMDiffCovariantDerivative D ∞] {hr : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) k
    (fun q : ℝ × U ↦ (q.2 : ℝ))} {hr₀ : ∀ q : ℝ × U, (q.2 : ℝ) ≠ 0}

section Fibre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
  {g₂ : ContMDiffNondegenerateMetric (I := J) (M := N) k}
  {D₂ : CovariantDerivative J E (fun y : N ↦ TangentSpace J y)}
  [ContMDiffCovariantDerivative D₂ ∞]
  {cov : CovariantDerivative ((𝓘(ℝ).prod 𝓘(ℝ)).prod J) ((ℝ × ℝ) × E)
    (fun p : (ℝ × U) × N ↦ TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod J) p)}
  [ContMDiffCovariantDerivative cov ∞]

/-- **The Ricci tensor of a warped product over a Schwarzschild-type plane**: for the metric
`g + r² g₂` with a fibre of dimension `n` it is

`-(F''/2 + n F' / (2r)) g(u₁, v₁) + Ric₂(u₂, v₂) - (r F' + (n - 1) F) g₂(u₂, v₂)`. -/
theorem ricciTensor_warpedProdTangentSpace (h : IsSchwarzschildTypePlane g F) (hk : 2 ≤ k)
    (hcov : (g.warpedProdTangentSpace (fun q ↦ (q.2 : ℝ)) hr hr₀ g₂).IsLeviCivitaConnection cov)
    (hD : g.IsLeviCivitaConnection D) (hD₂ : g₂.IsLeviCivitaConnection D₂)
    (hF : ContDiffOn ℝ ∞ F U) (p : (ℝ × U) × N)
    (u v : TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod J) p) :
    letI e := tangentSpaceProdEquiv (I := 𝓘(ℝ).prod 𝓘(ℝ)) (J := J) p
    cov.ricciTensor p u v =
      -(deriv (deriv F) p.1.2 / 2 + Module.finrank ℝ E * deriv F p.1.2 / (2 * p.1.2)) *
          g p.1 (e u).1 (e v).1 +
        D₂.ricciTensor p.2 (e u).2 (e v).2 -
          (p.1.2 * deriv F p.1.2 + (Module.finrank ℝ E - 1) * F p.1.2) *
            g₂ p.2 (e u).2 (e v).2 := by
  have hess := h.cov_gradient_radius (one_le_two.trans hk) hD
    ((hF.contDiffAt (U.isOpen.mem_nhds p.1.2.property)).differentiableAt (by simp))
  have hlin : (D (g.gradient fun q ↦ (q.2 : ℝ)) p.1 :
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p.1 →ₗ[ℝ] TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p.1) =
        (deriv F p.1.2 / 2) • LinearMap.id := LinearMap.ext hess
  have htr : LinearMap.trace ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p.1)
      (D (g.gradient fun q ↦ (q.2 : ℝ)) p.1) = deriv F p.1.2 := by
    rw [hlin, map_smul, LinearMap.trace_id, TauCeti.finrank_tangentSpace, Module.finrank_prod,
      Module.finrank_self, smul_eq_mul]
    push_cast
    ring
  have hric (a b : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p.1) :
      D.ricciTensor p.1 a b = -(deriv (deriv F) p.1.2 / 2) * g p.1 a b := by
    rw [g.ricciTensor_eq_of_curvatureTensor_eq_smul_apply_sub
      (h.curvatureTensor_eq_smul_apply_sub hk hD hF p.1), Module.finrank_prod,
      Module.finrank_self, LinearMap.smul_apply, LinearMap.smul_apply,
      ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
    push_cast
    ring
  have hr' := hr₀ p.1
  rw [hcov.ricciTensor_warpedProdTangentSpace hD hD₂ hk, hric, hess, htr,
    h.apply_gradient_radius_gradient_radius, map_smul, smul_apply, smul_eq_mul]
  field_simp
  ring

end Fibre

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (Module.finrank ℝ V = n + 1)]
  {cov : CovariantDerivative ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 n)) ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n))
    (fun p : (ℝ × U) × Metric.sphere (0 : V) 1 ↦ TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 n)) p)}
  [ContMDiffCovariantDerivative cov ∞]

/-- **The Ricci tensor of a warped product of a Schwarzschild-type plane with the round sphere**:
for the metric `g + r² g_{Sⁿ}` it is

`-(F''/2 + n F' / (2r)) g(u₁, v₁) + ((n - 1) (1 - F) - r F') g_{Sⁿ}(u₂, v₂)`. -/
theorem ricciTensor_warpedProdTangentSpace_sphere (h : IsSchwarzschildTypePlane g F) (hk : 2 ≤ k)
    (hcov : (g.warpedProdTangentSpace (fun q ↦ (q.2 : ℝ)) hr hr₀
      ((sphereRoundMetric (E := V) (n := n)).ofLE
        le_top).toNondegenerateMetric).IsLeviCivitaConnection cov)
    (hD : g.IsLeviCivitaConnection D) (hF : ContDiffOn ℝ ∞ F U)
    (p : (ℝ × U) × Metric.sphere (0 : V) 1)
    (u v : TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 n)) p) :
    letI e := tangentSpaceProdEquiv (I := 𝓘(ℝ).prod 𝓘(ℝ)) (J := 𝓡 n) p
    cov.ricciTensor p u v =
      -(deriv (deriv F) p.1.2 / 2 + n * deriv F p.1.2 / (2 * p.1.2)) * g p.1 (e u).1 (e v).1 +
        ((n - 1) * (1 - F p.1.2) - p.1.2 * deriv F p.1.2) *
          sphereRoundMetric.inner p.2 (e u).2 (e v).2 := by
  rw [h.ricciTensor_warpedProdTangentSpace hk hcov hD isLeviCivitaConnection_sphereRoundMetric hF,
    ricciTensor_sphere, inner_tangentSpace_sphere, ← sphereRoundMetric_inner,
    finrank_euclideanSpace_fin, ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    ContMDiffRiemannianMetric.ofLE_inner]
  ring

end WarpedProd

end IsSchwarzschildTypePlane

end TauCeti.Manifold
