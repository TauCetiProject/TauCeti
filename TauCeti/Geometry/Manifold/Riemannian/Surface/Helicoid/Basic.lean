/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Surface.Revolution.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Helicoids with arbitrary pitch

The parametrization `(u,v) ↦ (v cos u, v sin u, a u)` on the standard Euclidean plane has
first fundamental form
`(a²+v²)du²+dv²`. The differential is injective exactly when the pitch or the signed radial
parameter is nonzero. At zero pitch on the axis, the angular coordinate vector lies in its kernel.

Based on Yangyang Li's formalization of the arbitrary-pitch helicoid in
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/b442a9f3077a4be3823b712ec92b2335dd34e771/ForTauCeti/Geometry/Manifold/Riemannian/Surface/Helicoid/Basic.lean).

## References

* M. P. do Carmo, *Differential Geometry of Curves and Surfaces*, Chapter 3.
-/

public noncomputable section

open scoped ContDiff InnerProductSpace

namespace TauCeti.Helicoid

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- The helicoid of pitch `a`, obtained from planar polar coordinates by adding height `au`. -/
def parametrization (a : ℝ) (p : E₂) : E₃ :=
  SurfaceOfRevolution.parametrization id (fun _ ↦ 0) (euclideanPlaneEquivProdL p) +
    (a * p 0) • EuclideanSpace.basisFun (Fin 3) ℝ 2

/-- The three Euclidean coordinates of the helicoid. -/
theorem parametrization_apply (a : ℝ) (p : E₂) :
    parametrization a p =
      (p 1 * Real.cos (p 0)) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
      (p 1 * Real.sin (p 0)) • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
      (a * p 0) • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  simp only [parametrization, euclideanPlaneEquivProdL_apply,
    SurfaceOfRevolution.parametrization_def, id_eq, zero_smul, add_zero]

/-- The helicoid parametrization is `C^n` for every order, including analytic, and every pitch. -/
theorem contDiff_parametrization (a : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (parametrization a) := by
  unfold parametrization
  exact ((SurfaceOfRevolution.contDiff_parametrization contDiff_id contDiff_const).comp
    euclideanPlaneEquivProdL.contDiff).add
      ((contDiff_const.mul (contDiff_piLp_apply 2 (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ)
        (i := 0))).smul contDiff_const)

/-- The helicoid differential is the planar polar differential plus the height differential. -/
private theorem fderiv_parametrization_apply_eq_add (a : ℝ) (p w : E₂) :
    fderiv ℝ (parametrization a) p w =
      fderiv ℝ (SurfaceOfRevolution.parametrization id (fun _ ↦ 0)) (p 0, p 1) (w 0, w 1) +
      (a * w 0) • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  have hb := SurfaceOfRevolution.differentiableAt_parametrization
    (p := euclideanPlaneEquivProdL p) differentiableAt_id (differentiableAt_const 0)
  have hh := ((PiLp.hasFDerivAt_apply 2 (𝕜 := ℝ) p 0).const_mul a).smul_const
    (EuclideanSpace.basisFun (Fin 3) ℝ 2)
  have h : HasFDerivAt (parametrization a)
      ((fderiv ℝ (SurfaceOfRevolution.parametrization id (fun _ ↦ 0))
        (euclideanPlaneEquivProdL p)).comp euclideanPlaneEquivProdL.toContinuousLinearMap +
        (a • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.basisFun (Fin 3) ℝ 2)) p := by
    unfold parametrization
    exact (hb.hasFDerivAt.comp p euclideanPlaneEquivProdL.hasFDerivAt).add hh
  rw [h.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe, euclideanPlaneEquivProdL_apply,
    PiLp.proj_apply]

/-- The differential in the angular and signed radial parameter. -/
theorem fderiv_parametrization (a : ℝ) (p w : E₂) :
    fderiv ℝ (parametrization a) p w =
      (w 1 * Real.cos (p 0) - p 1 * Real.sin (p 0) * w 0) •
        EuclideanSpace.basisFun (Fin 3) ℝ 0 +
      (w 1 * Real.sin (p 0) + p 1 * Real.cos (p 0) * w 0) •
        EuclideanSpace.basisFun (Fin 3) ℝ 1 +
      (a * w 0) • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  rw [fderiv_parametrization_apply_eq_add]
  simp only [SurfaceOfRevolution.fderiv_parametrization differentiableAt_id
    (differentiableAt_const 0),
    deriv_id, deriv_const, id_eq, zero_mul, zero_smul, add_zero, one_mul]

/-- The first fundamental form of the helicoid is diagonal with coefficients `a²+v²,1`. -/
@[simp] theorem inner_fderiv_parametrization (a : ℝ) (p w z : E₂) :
    inner ℝ (fderiv ℝ (parametrization a) p w) (fderiv ℝ (parametrization a) p z) =
      (a ^ 2 + p 1 ^ 2) * w 0 * z 0 + w 1 * z 1 := by
  rw [fderiv_parametrization_apply_eq_add, fderiv_parametrization_apply_eq_add]
  simp only [inner_add_left, inner_add_right,
    SurfaceOfRevolution.inner_fderiv_parametrization
      differentiableAt_id (differentiableAt_const 0)]
  simp [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.basisFun_apply,
    SurfaceOfRevolution.fderiv_parametrization differentiableAt_id (differentiableAt_const 0),
    SurfaceOfRevolution.profileSpeedSq_def]
  ring

/-- The squared norm of the differential is given by the diagonal first fundamental form. -/
@[simp] theorem norm_fderiv_parametrization_sq (a : ℝ) (p w : E₂) :
    ‖fderiv ℝ (parametrization a) p w‖ ^ 2 =
      (a ^ 2 + p 1 ^ 2) * w 0 ^ 2 + w 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fderiv_parametrization]
  ring

/-- The differential has positive norm exactly when the tangent vector's radial component is nonzero
or its angular component is nonzero at a regular parameter point. -/
theorem norm_fderiv_parametrization_pos_iff (a : ℝ) (p w : E₂) :
    0 < ‖fderiv ℝ (parametrization a) p w‖ ↔
      ((a ≠ 0 ∨ p 1 ≠ 0) ∧ w 0 ≠ 0) ∨ w 1 ≠ 0 := by
  have hnorm : 0 < ‖fderiv ℝ (parametrization a) p w‖ ↔
      0 < ‖fderiv ℝ (parametrization a) p w‖ ^ 2 := by
    simp only [sq_pos_iff, norm_pos_iff, norm_ne_zero_iff]
  rw [hnorm, norm_fderiv_parametrization_sq]
  have h : 0 ≤ (a ^ 2 + p 1 ^ 2) * w 0 ^ 2 := by positivity
  rw [(add_nonneg h (sq_nonneg _)).lt_iff_ne, ne_comm]
  simp only [ne_eq, add_eq_zero_iff_of_nonneg_left h (sq_nonneg _), mul_eq_zero,
    sq_add_sq_eq_zero, sq_eq_zero_iff]
  tauto

/-- The helicoid differential is injective exactly where the pitch or signed radius is nonzero. -/
@[simp] theorem injective_fderiv_parametrization_iff (a : ℝ) (p : E₂) :
    Function.Injective (fderiv ℝ (parametrization a) p) ↔ a ≠ 0 ∨ p 1 ≠ 0 := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hi
    by_contra! h
    let angular := EuclideanSpace.basisFun (Fin 2) ℝ 0
    have he := hi angular (by simp [angular, EuclideanSpace.basisFun_apply,
      fderiv_parametrization, h.1, h.2])
    simpa [angular, EuclideanSpace.basisFun_apply] using congrArg (fun w : E₂ ↦ w 0) he
  · intro h w hw
    by_contra hn
    have hpos := (norm_fderiv_parametrization_pos_iff a p w).2 (by
      by_cases h₂ : w 1 = 0
      · exact Or.inl ⟨h, fun h₁ ↦ hn (by
          ext i
          fin_cases i
          · exact h₁
          · exact h₂)⟩
      · exact Or.inr h₂)
    rw [hw, norm_zero] at hpos
    exact (lt_irrefl 0) hpos

end TauCeti.Helicoid
