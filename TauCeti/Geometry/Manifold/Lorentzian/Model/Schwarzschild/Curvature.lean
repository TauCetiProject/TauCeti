/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.Schwarzschild
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Einstein
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Nondegenerate
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ScalarDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.ConstantCurvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# The Schwarzschild exterior is Ricci flat

The Schwarzschild exterior of mass `m ≥ 0` is the warped product `B ×_r S²` of the Schwarzschild
plane `B = ℝ × (2m, ∞)`, with metric `-(1 - 2m/r) dt² + (1 - 2m/r)⁻¹ dr²`, and the round unit
sphere. On the plane

`g(grad r, grad r) = 1 - 2m/r` and `∇_v (grad r) = (m / r²) v`,

so the Hessian of `r` is `(m / r²) g`. Applying the curvature tensor to `grad r` gives the Gauss
curvature `2m / r³` of the plane. In the formula for the Ricci tensor of a warped product the
horizontal part is `2m / r³ - (2 / r) (m / r²) = 0` times the metric of `B`, and the vertical part
is `1 - r (2m / r²) - (1 - 2m/r) = 0` times that of the sphere. Hence the exterior is Ricci flat,
that is, a solution of the vacuum Einstein equation with zero cosmological constant.

## Main results

* `TauCeti.Manifold.leviCivita_gradient_radius_schwarzschildBaseMetric`: the Hessian of `r` on the
  Schwarzschild plane.
* `TauCeti.Manifold.curvatureTensor_schwarzschildBaseMetric`: the plane has curvature `2m / r³`.
* `TauCeti.Manifold.isRicciFlat_schwarzschildExteriorMetric`: the exterior is Ricci flat.
* `TauCeti.Manifold.isVacuumEinstein_schwarzschildExteriorMetric`: the exterior solves the vacuum
  Einstein equation.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 7, Proposition 42 and Corollary 43 (curvature of warped products), and Chapter 13 (the
  Schwarzschild plane and the exterior as a warped product over it).
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold VectorField
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open ContMDiffNondegenerateMetric

variable {m : ℝ} {k : ℕ∞ω}

/-! ### The Schwarzschild plane -/

section Base

/-- The `t`-component of a tangent vector of the Schwarzschild plane. -/
private def tComp (p : ℝ × schwarzschildRadii m) :
    TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p →ₗ[ℝ] ℝ :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.fst ℝ _ _ ∘ₗ (tangentSpaceProdEquiv p).toLinearEquiv.toLinearMap

/-- The `r`-component of a tangent vector of the Schwarzschild plane. -/
private def rComp (p : ℝ × schwarzschildRadii m) :
    TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p →ₗ[ℝ] ℝ :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.2 : ℝ)).toLinearEquiv.toLinearMap ∘ₗ
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.2).toLinearEquiv.toLinearMap ∘ₗ
      LinearMap.snd ℝ _ _ ∘ₗ (tangentSpaceProdEquiv p).toLinearEquiv.toLinearMap

private theorem tComp_apply (p : ℝ × schwarzschildRadii m)
    (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    tComp p v = NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 := rfl

private theorem rComp_apply (p : ℝ × schwarzschildRadii m)
    (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    rComp p v = NormedSpace.fromTangentSpace (p.2 : ℝ)
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.2 (tangentSpaceProdEquiv p v).2) := rfl

private theorem ext_comp {p : ℝ × schwarzschildRadii m} {v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p}
    (ht : tComp p v = tComp p w) (hr : rComp p v = rComp p w) : v = w := by
  rw [tComp_apply, tComp_apply] at ht
  rw [rComp_apply, rComp_apply] at hr
  exact (tangentSpaceProdEquiv p).injective (Prod.ext
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).injective ht)
    ((tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.2).injective
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.2 : ℝ)).injective hr)))

private theorem val_apply_eq (hm : 0 ≤ m) (p : ℝ × schwarzschildRadii m)
    (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    (schwarzschildBaseMetric hm k).val p v w =
      -((1 - 2 * m / (p.2 : ℝ)) * (tComp p v * tComp p w)) +
        (1 - 2 * m / (p.2 : ℝ))⁻¹ * (rComp p v * rComp p w) := by
  rw [LorentzianMetric.val_apply, schwarzschildBaseMetric_apply, tComp_apply, tComp_apply,
    rComp_apply, rComp_apply]

private theorem mvfderiv_radius (p : ℝ × schwarzschildRadii m)
    (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (fun p : ℝ × schwarzschildRadii m ↦ (p.2 : ℝ)) p v =
      rComp p v := by
  refine (mvfderiv_comp_snd_apply (I := 𝓘(ℝ)) (Subtype.val : schwarzschildRadii m → ℝ) p v).trans ?_
  rw [rComp_apply, tangentSpaceProdEquiv_apply, NormedSpace.fromTangentSpace_apply]
  exact (mvfderiv_subtype_val_apply p.2 v.2).trans (tangentSpaceOpenEquiv_apply p.2 v.2).symm

/-- The differential of a function of the radius. -/
private theorem mvfderiv_comp_radius {φ : ℝ → ℝ} {φ' : ℝ} {p : ℝ × schwarzschildRadii m}
    (hφ : HasDerivAt φ φ' p.2) (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (fun p : ℝ × schwarzschildRadii m ↦ φ p.2) p v =
      φ' * rComp p v := by
  refine (mvfderiv_comp_apply_of_differentiableAt (φ := φ)
    (g := fun p : ℝ × schwarzschildRadii m ↦ (p.2 : ℝ)) hφ.differentiableAt
    (contMDiff_schwarzschildRadius.mdifferentiable one_ne_zero p) v).trans ?_
  rw [mvfderiv_radius, fderiv_eq_smul_deriv, hφ.deriv, smul_eq_mul, mul_comm]

/-- The coordinate field `∂_t` on the Schwarzschild plane. -/
private def timeField (m : ℝ) (p : ℝ × schwarzschildRadii m) : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p :=
  prodVectorField (fun t ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) 0 p

private theorem tComp_timeField (p : ℝ × schwarzschildRadii m) :
    tComp p (timeField m p) = 1 := by
  rw [tComp_apply, timeField, tangentSpaceProdEquiv_prodVectorField,
    ContinuousLinearEquiv.apply_symm_apply]

private theorem rComp_timeField (p : ℝ × schwarzschildRadii m) :
    rComp p (timeField m p) = 0 := by
  rw [rComp_apply, timeField, tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, map_zero,
    map_zero]

private theorem mdifferentiableAt_const_line (t : ℝ) :
    MDiffAt (T% fun t : ℝ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ)) t :=
  (contMDiff_vectorSpace_iff_contDiff (n := 1) |>.mpr contDiff_const).mdifferentiable
    one_ne_zero t

private theorem mdifferentiableAt_timeField (p : ℝ × schwarzschildRadii m) :
    MDiffAt (T% (timeField m)) p :=
  mdifferentiableAt_prodVectorField (mdifferentiableAt_const_line p.1)
    ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)) (n := 1)).mdifferentiable one_ne_zero p.2)

section Gradient

variable (hm : 0 ≤ m) (p : ℝ × schwarzschildRadii m)

/-- The gradient of the radius on the Schwarzschild plane. -/
private abbrev gradRadius (k : ℕ∞ω) (p : ℝ × schwarzschildRadii m) :
    TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p :=
  (schwarzschildBaseMetric hm k).val.gradient (fun p : ℝ × schwarzschildRadii m ↦ (p.2 : ℝ)) p

private theorem tComp_gradRadius : tComp p (gradRadius hm k p) = 0 := by
  have h := (schwarzschildBaseMetric hm k).val.apply_gradient_left
    (fun p : ℝ × schwarzschildRadii m ↦ (p.2 : ℝ)) p (timeField m p)
  rw [val_apply_eq, mvfderiv_radius, tComp_timeField, rComp_timeField] at h
  simpa [(schwarzschildRadii_one_sub_div_pos hm p.2).ne'] using h

private theorem rComp_gradRadius : rComp p (gradRadius hm k p) = 1 - 2 * m / (p.2 : ℝ) := by
  have hF := (schwarzschildRadii_one_sub_div_pos hm p.2).ne'
  let w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p := (tangentSpaceProdEquiv p).symm
    (0, (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.2).symm
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.2 : ℝ)).symm 1))
  have hw : rComp p w = 1 := by
    simp only [rComp_apply, w, ContinuousLinearEquiv.apply_symm_apply]
  have h := (schwarzschildBaseMetric hm k).val.apply_gradient_left
    (fun p : ℝ × schwarzschildRadii m ↦ (p.2 : ℝ)) p w
  rw [val_apply_eq, mvfderiv_radius, tComp_gradRadius, hw] at h
  field_simp at h
  linarith

/-- `g(grad r, v) = dr(v)`. -/
private theorem apply_gradRadius (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    (schwarzschildBaseMetric hm k).val p (gradRadius hm k p) v = rComp p v := by
  rw [apply_gradient_left, mvfderiv_radius]

/-- `g(grad r, grad r) = 1 - 2m/r`. -/
private theorem apply_gradRadius_gradRadius :
    (schwarzschildBaseMetric hm k).val p (gradRadius hm k p) (gradRadius hm k p) =
      1 - 2 * m / (p.2 : ℝ) := by
  rw [apply_gradRadius, rComp_gradRadius]

/-- The fields `∂_t` and `grad r` span the tangent spaces. -/
private theorem eq_smul_timeField_add_smul_gradRadius (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    v = (rComp p v / (1 - 2 * m / (p.2 : ℝ))) • gradRadius hm k p +
      tComp p v • timeField m p := by
  have hF := (schwarzschildRadii_one_sub_div_pos hm p.2).ne'
  refine ext_comp ?_ ?_
  · rw [map_add, map_smul, map_smul, tComp_gradRadius, tComp_timeField]
    simp
  · rw [map_add, map_smul, map_smul, rComp_gradRadius, rComp_timeField, smul_zero, add_zero,
      smul_eq_mul, div_mul_cancel₀ _ hF]

end Gradient

private theorem hasDerivAt_factor {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ 1 - 2 * m / r) (2 * (m / r ^ 2)) r := by
  have h := ((hasDerivAt_inv hr).const_mul (2 * m)).const_sub 1
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
  · field_simp
  · simp only [div_eq_mul_inv]

section LeviCivita

variable {hm : 0 ≤ m}
  {D : CovariantDerivative (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × ℝ)
    (fun p : ℝ × schwarzschildRadii m ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p)}

/-- `∇_{grad r} (grad r) = (m / r²) grad r`. -/
private theorem cov_gradRadius_gradRadius (hk : 1 ≤ k)
    (hD : (schwarzschildBaseMetric hm k).val.IsLeviCivitaConnection D)
    (p : ℝ × schwarzschildRadii m) :
    D (gradRadius hm k) p (gradRadius hm k p) = (m / (p.2 : ℝ) ^ 2) • gradRadius hm k p := by
  have hsq : (fun q ↦ (schwarzschildBaseMetric hm k).val q (gradRadius hm k q)
      (gradRadius hm k q)) = fun q : ℝ × schwarzschildRadii m ↦ 1 - 2 * m / (q.2 : ℝ) :=
    funext fun q ↦ apply_gradRadius_gradRadius hm q
  have hgrad : (schwarzschildBaseMetric hm k).val.gradient
      (fun q : ℝ × schwarzschildRadii m ↦ 1 - 2 * m / (q.2 : ℝ)) p =
        (2 * (m / (p.2 : ℝ) ^ 2)) • gradRadius hm k p := by
    symm
    rw [eq_gradient_iff]
    intro w
    rw [mvfderiv_comp_radius (hasDerivAt_factor (schwarzschildRadii_pos hm p.2).ne'), map_smul,
      smul_apply, apply_gradRadius, smul_eq_mul]
  rw [hD.cov_gradient_gradient hk contMDiff_schwarzschildRadius.contMDiffAt, hsq, hgrad, smul_smul]
  ring_nf

/-- `g(∇_{∂_t} ∂_t, v) = (m / r²) dr(v)` for `v` tangent to the lines `t = const`. -/
private theorem apply_cov_timeField_timeField
    (hD : (schwarzschildBaseMetric hm k).val.IsLeviCivitaConnection D)
    {p : ℝ × schwarzschildRadii m} {v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p} (hv : tComp p v = 0) :
    (schwarzschildBaseMetric hm k).val p (D (timeField m) p (timeField m p)) v =
      m / (p.2 : ℝ) ^ 2 * rComp p v := by
  let W : Π r : schwarzschildRadii m, TangentSpace 𝓘(ℝ) r :=
    FiberBundle.extend ℝ (tangentSpaceProdEquiv p v).2
  have hW : MDiffAt (T% W) p.2 := FiberBundle.mdifferentiableAt_extend 𝓘(ℝ) ℝ _
  have hZ : MDiffAt (T% (prodVectorField (0 : Π t : ℝ, TangentSpace 𝓘(ℝ) t) W)) p :=
    mdifferentiableAt_prodVectorField
      ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)) (n := 1)).mdifferentiable one_ne_zero p.1) hW
  have hZp : prodVectorField (0 : Π t : ℝ, TangentSpace 𝓘(ℝ) t) W p = v := by
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodVectorField]
    refine Prod.ext ?_ (FiberBundle.extend_apply_self ℝ _)
    rw [tComp_apply, map_eq_zero_iff _ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).injective] at hv
    exact hv.symm
  have h := hD.two_apply_eq_koszul (mdifferentiableAt_timeField p)
    (mdifferentiableAt_timeField p) hZ
  have hTZ : (fun q ↦ (schwarzschildBaseMetric hm k).val q (timeField m q)
      (prodVectorField (0 : Π t : ℝ, TangentSpace 𝓘(ℝ) t) W q)) = fun _ ↦ 0 := funext fun q ↦ by
    rw [val_apply_eq, rComp_timeField, tComp_apply q (prodVectorField _ _ q),
      tangentSpaceProdEquiv_prodVectorField]
    simp
  have hZT : (fun q ↦ (schwarzschildBaseMetric hm k).val q
      (prodVectorField (0 : Π t : ℝ, TangentSpace 𝓘(ℝ) t) W q) (timeField m q)) = fun _ ↦ 0 := by
    simpa only [ContMDiffNondegenerateMetric.apply_comm] using hTZ
  have hTT : (fun q ↦ (schwarzschildBaseMetric hm k).val q (timeField m q) (timeField m q)) =
      fun q : ℝ × schwarzschildRadii m ↦ -(1 - 2 * m / (q.2 : ℝ)) := funext fun q ↦ by
    rw [val_apply_eq, tComp_timeField, rComp_timeField]
    ring
  have : IsManifold 𝓘(ℝ) (minSmoothness ℝ 2) ℝ := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ) (minSmoothness ℝ 2) (schwarzschildRadii m) := .of_le (n := ∞) (by simp)
  have hbr : mlieBracket (𝓘(ℝ).prod 𝓘(ℝ)) (timeField m)
      (prodVectorField (0 : Π t : ℝ, TangentSpace 𝓘(ℝ) t) W) p = 0 :=
    mlieBracket_prodVectorField_horizontal_vertical (mdifferentiableAt_const_line p.1) hW
  rw [ContMDiffNondegenerateMetric.koszul_apply, hTZ, hZT, hTT, hbr, mlieBracket_self, hZp,
    mvfderiv_comp_radius (φ := fun r ↦ -(1 - 2 * m / r))
      (hasDerivAt_factor (schwarzschildRadii_pos hm p.2).ne').neg] at h
  simp only [mvfderiv_const, zero_apply, map_zero, Pi.zero_apply] at h
  linarith

/-- **The Hessian of the radius** on the Schwarzschild plane: `∇_v (grad r) = (m / r²) v`. -/
theorem leviCivita_gradient_radius_schwarzschildBaseMetric (hk : 1 ≤ k)
    (hD : (schwarzschildBaseMetric hm k).val.IsLeviCivitaConnection D)
    (p : ℝ × schwarzschildRadii m) (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    D ((schwarzschildBaseMetric hm k).val.gradient fun q ↦ (q.2 : ℝ)) p v =
      (m / (p.2 : ℝ) ^ 2) • v := by
  have hr : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 2
    (fun p : ℝ × schwarzschildRadii m ↦ (p.2 : ℝ)) p := contMDiff_schwarzschildRadius.contMDiffAt
  set g := (schwarzschildBaseMetric hm k).val
  have h1 := cov_gradRadius_gradRadius hk hD p
  have h2 : D (gradRadius hm k) p (timeField m p) = (m / (p.2 : ℝ) ^ 2) • timeField m p := by
    refine sub_eq_zero.mp ((g.nondegenerate p).1 _ fun w ↦ ?_)
    rw [ContinuousLinearMap.toBilinForm_apply,
      eq_smul_timeField_add_smul_gradRadius (k := k) hm p w]
    have h3 : g p (D (gradRadius hm k) p (timeField m p)) (gradRadius hm k p) = 0 := by
      rw [hD.apply_gradient_comm hk hr, h1, map_smul, smul_apply, apply_gradRadius,
        rComp_timeField, smul_zero]
    have h4 : g p (D (gradRadius hm k) p (timeField m p)) (timeField m p) =
        -(m / (p.2 : ℝ) ^ 2 * (1 - 2 * m / (p.2 : ℝ))) := by
      have h5 := hD.isMetricCompatible.apply_gradient_eq_mvfderiv_sub hk hr
        (mdifferentiableAt_timeField p) (timeField m p)
      have h6 : (fun q ↦ mvfderiv (𝓘(ℝ).prod 𝓘(ℝ))
          (fun p : ℝ × schwarzschildRadii m ↦ (p.2 : ℝ)) q (timeField m q)) = fun _ ↦ 0 :=
        funext fun q ↦ by rw [mvfderiv_radius, rComp_timeField]
      rw [h6, mvfderiv_const, zero_apply, zero_sub, ← g.apply_gradient_right,
        apply_cov_timeField_timeField hD (tComp_gradRadius hm p), rComp_gradRadius] at h5
      exact h5
    have h7 : g p (timeField m p) (gradRadius hm k p) = 0 := by
      rw [apply_gradient_right, mvfderiv_radius, rComp_timeField]
    have h8 : g p (timeField m p) (timeField m p) = -(1 - 2 * m / (p.2 : ℝ)) := by
      rw [val_apply_eq, tComp_timeField, rComp_timeField]
      ring
    simp only [map_sub, map_add, map_smul, sub_apply, smul_apply, h3, h4, h7, h8, smul_eq_mul]
    ring
  rw [eq_smul_timeField_add_smul_gradRadius (k := k) hm p v, map_add, map_smul, map_smul]
  rw [h1, h2]
  module

/-- The gradient of the radius on the Schwarzschild plane is smooth. -/
private theorem contMDiff_gradRadius : CMDiff ∞ (T% (gradRadius hm k)) := by
  have h : gradRadius hm k = gradRadius hm ∞ :=
    gradient_eq_of_forall_apply_eq (fun p v w ↦ by rw [val_apply_eq, val_apply_eq]) _
  rw [h]
  exact fun p ↦ (schwarzschildBaseMetric hm ∞).val.contMDiffAt_gradient le_rfl
    contMDiff_schwarzschildRadius.contMDiffAt

/-- **The Schwarzschild plane has Gauss curvature `2m / r³`**:
`R(u, v) w = (2m / r³) (g(v, w) u - g(u, w) v)`. -/
theorem curvatureTensor_schwarzschildBaseMetric [ContMDiffCovariantDerivative D ∞] (hk : 2 ≤ k)
    (hD : (schwarzschildBaseMetric hm k).val.IsLeviCivitaConnection D)
    (p : ℝ × schwarzschildRadii m) (u v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    D.curvatureTensor p u v w = (2 * m / (p.2 : ℝ) ^ 3) •
      (schwarzschildBaseMetric hm k p v w • u - schwarzschildBaseMetric hm k p u w • v) := by
  have hr := (schwarzschildRadii_pos hm p.2).ne'
  have ha : HasDerivAt (fun r : ℝ ↦ m / r ^ 2) (-(2 * m / (p.2 : ℝ) ^ 3)) p.2 := by
    have h := ((hasDerivAt_pow 2 (p.2 : ℝ)).inv (pow_ne_zero 2 hr)).const_mul m
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s ↦ div_eq_mul_inv _ _)
    field_simp
    norm_num
    ring
  simp only [← LorentzianMetric.val_apply]
  refine hD.isMetricCompatible.curvatureTensor_eq_smul_of_pair hk
    (e₁ := gradRadius hm k p) (e₂ := timeField m p)
    (fun w ↦ ⟨_, _, eq_smul_timeField_add_smul_gradRadius hm p w⟩) (fun u v ↦ ?_) u v w
  rw [D.curvatureTensor_apply_of_cov_eq_smul hD.isTorsionFree contMDiff_gradRadius
    (a := fun q ↦ m / (q.2 : ℝ) ^ 2)
    (leviCivita_gradient_radius_schwarzschildBaseMetric (one_le_two.trans hk) hD)
    (MDifferentiableAt.comp (g := fun r : ℝ ↦ m / r ^ 2) p ha.differentiableAt.mdifferentiableAt
      (contMDiff_schwarzschildRadius.mdifferentiable one_ne_zero p)),
    mvfderiv_comp_radius ha, mvfderiv_comp_radius ha, apply_gradient_right,
    apply_gradient_right, mvfderiv_radius, mvfderiv_radius]
  module

end LeviCivita

end Base

/-! ### The exterior -/

section Exterior

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 2 + 1)] {hm : 0 ≤ m}
  {cov : CovariantDerivative ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 2)) ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))
    (fun p : (ℝ × schwarzschildRadii m) × Metric.sphere (0 : V) 1 ↦
      TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 2)) p)}
  [ContMDiffCovariantDerivative cov ∞]

/-- **The Schwarzschild exterior is Ricci flat.** -/
theorem isRicciFlat_schwarzschildExteriorMetric (hk : 2 ≤ k)
    (hcov : (schwarzschildExteriorMetric V hm k).val.IsLeviCivitaConnection cov) :
    cov.IsRicciFlat := by
  obtain ⟨D, hD, _⟩ := exists_isLeviCivitaConnection_of_forall_apply_eq
    (g := (schwarzschildBaseMetric hm k).val) (g' := (schwarzschildBaseMetric hm ∞).val)
    fun p v w ↦ by rw [val_apply_eq, val_apply_eq]
  rw [schwarzschildExteriorMetric_eq, LorentzianMetric.val_warpedProdTangentSpace] at hcov
  refine cov.isRicciFlat_iff.mpr fun p ↦ LinearMap.ext₂ fun u v ↦ ?_
  have hr := (schwarzschildRadii_pos hm p.1.2).ne'
  have hess := leviCivita_gradient_radius_schwarzschildBaseMetric (one_le_two.trans hk) hD p.1
  have hlin : (D ((schwarzschildBaseMetric hm k).val.gradient fun q ↦ (q.2 : ℝ)) p.1 :
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p.1 →ₗ[ℝ] TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p.1) =
        (m / (p.1.2 : ℝ) ^ 2) • LinearMap.id := LinearMap.ext hess
  have hfin : Module.finrank ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p.1) = 2 := by
    rw [TauCeti.finrank_tangentSpace, Module.finrank_prod, Module.finrank_self]
  have hric : D.ricciTensor p.1 = _ :=
    (schwarzschildBaseMetric hm k).val.ricciTensor_eq_of_curvatureTensor_eq_smul_apply_sub
      (κ := 2 * m / (p.1.2 : ℝ) ^ 3) fun u v w ↦ by
        rw [curvatureTensor_schwarzschildBaseMetric hk hD, LorentzianMetric.val_apply]
  rw [hcov.ricciTensor_warpedProd hD isLeviCivitaConnection_sphereRoundMetric hk, hlin, hess,
    hric, ricciTensor_sphere_eq_sphereRoundMetric, apply_gradRadius_gradRadius]
  simp only [map_smul, smul_apply, LinearMap.smul_apply, LinearMap.trace_id, hfin,
    ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, Module.finrank_prod, Module.finrank_self,
    finrank_euclideanSpace_fin, ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    ContMDiffRiemannianMetric.ofLE_inner, LinearMap.zero_apply]
  push_cast
  field_simp
  ring

/-- **The Schwarzschild exterior is a vacuum**: it solves the Einstein equation `G = 0`, with zero
cosmological constant. -/
theorem isVacuumEinstein_schwarzschildExteriorMetric (hk : 2 ≤ k)
    (hcov : (schwarzschildExteriorMetric V hm k).val.IsLeviCivitaConnection cov) :
    (schwarzschildExteriorMetric V hm k).val.IsVacuumEinstein cov 0 :=
  (schwarzschildExteriorMetric V hm k).val.isVacuumEinstein_zero_of_isRicciFlat
    (isRicciFlat_schwarzschildExteriorMetric hk hcov)

end Exterior

end TauCeti.Manifold
