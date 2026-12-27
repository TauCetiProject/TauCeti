/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.Schwarzschild
public import TauCeti.Geometry.Manifold.Lorentzian.Model.StaticPlane
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Einstein
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Nondegenerate
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity

/-!
# The Schwarzschild exterior is Ricci flat

The Schwarzschild exterior of mass `m ≥ 0` is the warped product `B ×_r S²` of the Schwarzschild
plane `B = ℝ × (2m, ∞)`, with metric `-(1 - 2m/r) dt² + (1 - 2m/r)⁻¹ dr²`, and the round unit
sphere. On the plane

`g(grad r, grad r) = 1 - 2m/r` and `∇_v (grad r) = (m / r²) v`,

so the Hessian of `r` is `(m / r²) g`, and the plane has Gauss curvature `2m / r³`. These are the
formulas for a static plane `-F dt² + F⁻¹ dr²` (`TauCeti.Manifold.IsStaticPlane`) with
`F = 1 - 2m/r`, for which `F' = 2m / r²` and `F'' = -4m / r³`.

In the formula for the Ricci tensor of a warped product the horizontal part is
`2m / r³ - (2 / r) (m / r²) = 0` times the metric of `B`, and the vertical part is
`1 - r (2m / r²) - (1 - 2m/r) = 0` times that of the sphere. Hence the exterior is Ricci flat,
that is, a solution of the vacuum Einstein equation with zero cosmological constant.

## Main results

* `TauCeti.Manifold.isStaticPlane_schwarzschildBaseMetric`: the Schwarzschild plane is the static
  plane of `F = 1 - 2m/r`.
* `TauCeti.Manifold.schwarzschildBaseMetric_apply_gradient_radius_gradient_radius`:
  `g(grad r, grad r) = 1 - 2m/r` on the Schwarzschild plane.
* `TauCeti.Manifold.cov_gradient_radius_schwarzschildBaseMetric`: the Hessian of `r` on the
  Schwarzschild plane.
* `TauCeti.Manifold.curvatureTensor_schwarzschildBaseMetric`: the plane has curvature `2m / r³`.
* `TauCeti.Manifold.contMDiffCovariantDerivative_of_isLeviCivitaConnection_schwarzschildBaseMetric`
  and
  `TauCeti.Manifold.contMDiffCovariantDerivative_of_isLeviCivitaConnection_schwarzschildExteriorMetric`:
  the Levi-Civita connections of the plane and of the exterior are smooth, so their curvature is
  defined.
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

private theorem deriv_factor (m : ℝ) :
    deriv (fun r : ℝ ↦ 1 - 2 * m / r) = fun r ↦ 2 * (m / r ^ 2) := by
  ext r
  simp only [div_eq_mul_inv, deriv_const_sub, deriv_const_mul_field, deriv_inv]
  ring

private theorem deriv_deriv_factor (m : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv fun r : ℝ ↦ 1 - 2 * m / r) r = -(4 * m / r ^ 3) := by
  have h := (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul m).const_mul 2
  rw [deriv_factor]
  simp only [div_eq_mul_inv]
  refine h.deriv.trans ?_
  field_simp
  norm_num
  ring

/-- The Schwarzschild plane is the static plane of `F = 1 - 2m/r`. -/
theorem isStaticPlane_schwarzschildBaseMetric (hm : 0 ≤ m) :
    IsStaticPlane (schwarzschildBaseMetric hm k).val fun r ↦ 1 - 2 * m / r :=
  isStaticPlane_iff.mpr fun p v w ↦ by
    rw [LorentzianMetric.val_apply, schwarzschildBaseMetric_apply]

/-- The values of the metric of the Schwarzschild plane do not depend on the class in which it is
bundled. -/
private theorem schwarzschildBaseMetric_val_apply_eq (hm : 0 ≤ m) (l : ℕ∞ω)
    (p : ℝ × schwarzschildRadii m) (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    (schwarzschildBaseMetric hm k).val p v w = (schwarzschildBaseMetric hm l).val p v w := by
  simp only [LorentzianMetric.val_apply, schwarzschildBaseMetric_apply]

/-- On the Schwarzschild plane `g(grad r, grad r) = 1 - 2m/r`. -/
theorem schwarzschildBaseMetric_apply_gradient_radius_gradient_radius (hm : 0 ≤ m)
    (p : ℝ × schwarzschildRadii m) :
    (schwarzschildBaseMetric hm k).val p
        ((schwarzschildBaseMetric hm k).val.gradient (fun q ↦ (q.2 : ℝ)) p)
        ((schwarzschildBaseMetric hm k).val.gradient (fun q ↦ (q.2 : ℝ)) p) =
      1 - 2 * m / (p.2 : ℝ) :=
  (isStaticPlane_schwarzschildBaseMetric hm).apply_gradient_radius_gradient_radius p

variable {hm : 0 ≤ m}
  {D : CovariantDerivative (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × ℝ)
    (fun p : ℝ × schwarzschildRadii m ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p)}

/-- **The Hessian of the radius** on the Schwarzschild plane: `∇_v (grad r) = (m / r²) v`. -/
theorem cov_gradient_radius_schwarzschildBaseMetric
    (hD : (schwarzschildBaseMetric hm k).val.IsLeviCivitaConnection D)
    (p : ℝ × schwarzschildRadii m) (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    D ((schwarzschildBaseMetric hm k).val.gradient fun q ↦ (q.2 : ℝ)) p v =
      (m / (p.2 : ℝ) ^ 2) • v := by
  have h := schwarzschildBaseMetric_val_apply_eq (k := k) hm ∞
  rw [gradient_eq_of_forall_apply_eq h,
    (isStaticPlane_schwarzschildBaseMetric hm).cov_gradient_radius (by simp)
      ((isLeviCivitaConnection_iff_of_forall_apply_eq h).mp hD)
    (((contDiffOn_one_sub_div_schwarzschildRadii hm 1).contDiffAt
      ((schwarzschildRadii m).isOpen.mem_nhds p.2.property)).differentiableAt (by simp)),
    deriv_factor, mul_div_cancel_left₀ _ two_ne_zero]

/-- Every Levi-Civita connection of the Schwarzschild plane is smooth, whatever the class `C^k` of
the metric. -/
theorem contMDiffCovariantDerivative_of_isLeviCivitaConnection_schwarzschildBaseMetric
    (hD : (schwarzschildBaseMetric hm k).val.IsLeviCivitaConnection D) :
    ContMDiffCovariantDerivative D ∞ :=
  hD.contMDiffCovariantDerivative_of_forall_apply_eq (schwarzschildBaseMetric_val_apply_eq hm ∞)

/-- **The Schwarzschild plane has Gauss curvature `2m / r³`**:
`R(u, v) w = (2m / r³) (g(v, w) u - g(u, w) v)`. The curvature tensor is defined for smooth
connections; every Levi-Civita connection `D` of the plane is smooth by
`contMDiffCovariantDerivative_of_isLeviCivitaConnection_schwarzschildBaseMetric`. -/
theorem curvatureTensor_schwarzschildBaseMetric [ContMDiffCovariantDerivative D ∞]
    (hD : (schwarzschildBaseMetric hm k).val.IsLeviCivitaConnection D)
    (p : ℝ × schwarzschildRadii m) (u v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    D.curvatureTensor p u v w = (2 * m / (p.2 : ℝ) ^ 3) •
      (schwarzschildBaseMetric hm k p v w • u - schwarzschildBaseMetric hm k p u w • v) := by
  have h := schwarzschildBaseMetric_val_apply_eq (k := k) hm ∞
  rw [(isStaticPlane_schwarzschildBaseMetric hm).curvatureTensor_eq_smul_apply_sub (by simp)
    ((isLeviCivitaConnection_iff_of_forall_apply_eq h).mp hD)
    (contDiffOn_one_sub_div_schwarzschildRadii hm ∞),
    deriv_deriv_factor m (schwarzschildRadii_pos hm p.2).ne', ← h, ← h]
  simp only [LorentzianMetric.val_apply]
  congr 1
  ring

end Base

/-! ### The exterior -/

section Exterior

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 2 + 1)] {hm : 0 ≤ m}
  {cov : CovariantDerivative ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 2)) ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))
    (fun p : (ℝ × schwarzschildRadii m) × Metric.sphere (0 : V) 1 ↦
      TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 2)) p)}

/-- The values of the metric of the Schwarzschild exterior do not depend on the class in which it is
bundled. -/
private theorem schwarzschildExteriorMetric_val_apply_eq (hm : 0 ≤ m) (l : ℕ∞ω)
    (p : (ℝ × schwarzschildRadii m) × Metric.sphere (0 : V) 1)
    (v w : TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 2)) p) :
    (schwarzschildExteriorMetric V hm k).val p v w =
      (schwarzschildExteriorMetric V hm l).val p v w := by
  simp only [LorentzianMetric.val_apply, schwarzschildExteriorMetric_apply,
    schwarzschildBaseMetric_apply]

/-- Every Levi-Civita connection of the Schwarzschild exterior is smooth, whatever the class `C^k`
of the metric. -/
theorem contMDiffCovariantDerivative_of_isLeviCivitaConnection_schwarzschildExteriorMetric
    (hcov : (schwarzschildExteriorMetric V hm k).val.IsLeviCivitaConnection cov) :
    ContMDiffCovariantDerivative cov ∞ :=
  hcov.contMDiffCovariantDerivative_of_forall_apply_eq
    (schwarzschildExteriorMetric_val_apply_eq hm ∞)

variable [ContMDiffCovariantDerivative cov ∞]

/-- **The Schwarzschild exterior is Ricci flat.** The Ricci tensor is defined for smooth
connections; every Levi-Civita connection `cov` of the exterior is smooth by
`contMDiffCovariantDerivative_of_isLeviCivitaConnection_schwarzschildExteriorMetric`. -/
theorem isRicciFlat_schwarzschildExteriorMetric
    (hcov : (schwarzschildExteriorMetric V hm k).val.IsLeviCivitaConnection cov) :
    cov.IsRicciFlat := by
  obtain ⟨D, hD, _⟩ := exists_isLeviCivitaConnection_of_forall_apply_eq
    (g := (schwarzschildBaseMetric hm ∞).val) fun _ _ _ ↦ rfl
  -- The metric may be taken of class `C^∞`, since its Levi-Civita connections depend only on its
  -- values.
  replace hcov := (isLeviCivitaConnection_iff_of_forall_apply_eq
    (schwarzschildExteriorMetric_val_apply_eq hm ∞)).mp hcov
  rw [schwarzschildExteriorMetric_eq, LorentzianMetric.val_warpedProdTangentSpace] at hcov
  refine cov.isRicciFlat_iff.mpr fun p ↦ LinearMap.ext₂ fun u v ↦ ?_
  have hr := (schwarzschildRadii_pos hm p.1.2).ne'
  have hess := cov_gradient_radius_schwarzschildBaseMetric hD p.1
  have hlin : (D ((schwarzschildBaseMetric hm ∞).val.gradient fun q ↦ (q.2 : ℝ)) p.1 :
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p.1 →ₗ[ℝ] TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p.1) =
        (m / (p.1.2 : ℝ) ^ 2) • LinearMap.id := LinearMap.ext hess
  have hfin : Module.finrank ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p.1) = 2 := by
    rw [TauCeti.finrank_tangentSpace, Module.finrank_prod, Module.finrank_self]
  have hric : D.ricciTensor p.1 = _ :=
    (schwarzschildBaseMetric hm ∞).val.ricciTensor_eq_of_curvatureTensor_eq_smul_apply_sub
      (κ := 2 * m / (p.1.2 : ℝ) ^ 3) fun u v w ↦ by
        rw [curvatureTensor_schwarzschildBaseMetric hD, LorentzianMetric.val_apply]
  rw [hcov.ricciTensor_warpedProdTangentSpace hD isLeviCivitaConnection_sphereRoundMetric
    (by simp), hlin, hess, hric, ricciTensor_sphere, inner_tangentSpace_sphere,
    ← sphereRoundMetric_inner,
    schwarzschildBaseMetric_apply_gradient_radius_gradient_radius]
  simp only [map_smul, smul_apply, LinearMap.smul_apply, LinearMap.trace_id, hfin,
    ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, Module.finrank_prod, Module.finrank_self,
    finrank_euclideanSpace_fin, ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    ContMDiffRiemannianMetric.ofLE_inner, LinearMap.zero_apply]
  push_cast
  field_simp
  ring

/-- **The Schwarzschild exterior is a vacuum**: it solves the Einstein equation `G = 0`, with zero
cosmological constant. -/
theorem isVacuumEinstein_schwarzschildExteriorMetric
    (hcov : (schwarzschildExteriorMetric V hm k).val.IsLeviCivitaConnection cov) :
    (schwarzschildExteriorMetric V hm k).val.IsVacuumEinstein cov 0 :=
  (schwarzschildExteriorMetric V hm k).val.isVacuumEinstein_zero_of_isRicciFlat
    (isRicciFlat_schwarzschildExteriorMetric hcov)

end Exterior

end TauCeti.Manifold
