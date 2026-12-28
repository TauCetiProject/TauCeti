/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Sphere.PauliLine.Basic
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Summand
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The curvature and flux of the Pauli eigenlines

The connection `P_ε ∘ d` on the Pauli eigenline `L_ε` over `S²` has curvature form
`f_ε = (ε / 2) σ`, for the outward area form `σ`, in the convention `R = f J` of
`CovariantDerivative.lineCurvatureForm`. Its flux is `2 π ε`, so the two bands cancel.

## Main results

* `TauCeti.curvatureTensor_pauliConnection`: the curvature is `(ε / 2) σ(u, v) i`.
* `TauCeti.pauliCurvatureForm_eq`: the curvature form is `(ε / 2) σ`.
* `TauCeti.integralTopForm_pauliCurvatureForm`: the flux is `2 π ε`.
* `TauCeti.inv_two_pi_mul_integralTopForm_pauliCurvatureForm`: the flux divided by `2 π` is `ε`.
* `TauCeti.I_mul_trace_pauli_commutator`: the trace formula `i tr (P [dP, dP]) = -f`.

## References

* M. V. Berry, *Quantal phase factors accompanying adiabatic changes*, Proc. R. Soc. Lond. A 392
  (1984), 45–57 (the two-state example).
-/

public section

noncomputable section

open Bundle Complex Matrix Metric Module WithLp
open scoped ContDiff EuclideanSpace InnerProductSpace Manifold

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => sphere (0 : ℝ³) 1

namespace TauCeti

/-- A tangent vector of `S²`, read in `ℝ³`. -/
local notation "dι" => mvfderiv (𝓡 2) ((↑) : S² → ℝ³)

/-- The derivative of the projection `P_ε` along `v` is `(ε / 2) v ⬝ σ`. -/
private theorem hom_pauliProjection_apply (ε : ℤˣ) (x : S²) (v : TangentSpace (𝓡 2) x) (w : ℂ²) :
    (CovariantDerivative.trivial (I := 𝓡 2) (M := S²) ℂ²).hom
        (CovariantDerivative.trivial (I := 𝓡 2) (M := S²) ℂ²)
        (fun y ↦ (rangeInclusion ℝ (pauliProjection ε) y).comp
          (rangeRetraction ℝ (pauliProjection ε) y)) x v w =
      (((ε : ℤ) : ℝ) / 2) • pauliCLM (dι x v) w := by
  have hP := (contMDiff_pauliInclusion ε).clm_bundle_comp (contMDiff_pauliRetraction ε)
  have h := CovariantDerivative.hom_apply (CovariantDerivative.trivial (I := 𝓡 2) (M := S²) ℂ²)
    (CovariantDerivative.trivial (I := 𝓡 2) (M := S²) ℂ²)
    (hP.mdifferentiable (by simp) x) (Bundle.Trivial.mdifferentiableAt_mk_const w) v
  refine h.trans ?_
  rw [CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply, mvfderiv_const]
  have hcomp : (fun y : S² ↦ (rangeInclusion ℝ (pauliProjection ε) y).comp
      (rangeRetraction ℝ (pauliProjection ε) y) w) = fun y ↦ pauliProjection ε y w := by
    funext y
    rw [rangeInclusion_comp_rangeRetraction, ContinuousLinearMap.coe_restrictScalars']
  rw [hcomp, mvfderiv_pauliProjection_apply]
  simp

/-- **The curvature of the Pauli connection** is `(ε / 2) σ(u, v) i`. -/
theorem curvatureTensor_pauliConnection (ε : ℤˣ) (x : S²) (u v : TangentSpace (𝓡 2) x)
    (a : PauliLine ε x) :
    CovariantDerivative.curvatureTensor (I := 𝓡 2) (F := ℂ) (V := PauliLine ε)
        (pauliConnection ε) x u v a =
      (((ε : ℤ) : ℝ) / 2 * SmoothBundleForm.eval₂ sphereAreaForm x u v) •
        pauliComplexStructure ε x a := by
  have hρι (x : S²) (a : PauliLine ε x) :=
    rangeRetraction_rangeInclusion ℝ (isIdempotentElem_pauliProjection ε x) a
  let D : CovariantDerivative (𝓡 2) ℂ (PauliLine ε) :=
    (CovariantDerivative.trivial (I := 𝓡 2) (M := S²) ℂ²).summand
      (rangeInclusion ℝ (pauliProjection ε)) (rangeRetraction ℝ (pauliProjection ε))
      ((contMDiff_pauliInclusion ε).mdifferentiable (by simp)) hρι
  have hD : pauliConnection ε = D := pauliConnection_eq_summand ε
  have : CovariantDerivative.ContMDiffCovariantDerivative D ∞ := by
    rw [← hD]
    infer_instance
  rw [CovariantDerivative.curvatureTensor_congr (pauliConnection ε) (cov' := D)
    (fun σ _ y ↦ by rw [hD])]
  refine (CovariantDerivative.curvatureTensor_summand
    (CovariantDerivative.trivial (I := 𝓡 2) (M := S²) ℂ²) (contMDiff_pauliInclusion ε)
    (contMDiff_pauliRetraction ε) hρι x u v a).trans ?_
  have hcross : pauliCLM (toLp 2 (ofLp (dι x u) ⨯₃ ofLp (dι x v))) (a : ℂ²) =
      (SmoothBundleForm.eval₂ sphereAreaForm x u v * ((ε : ℤ) : ℝ)) • (a : ℂ²) := by
    rw [cross_mvfderiv_coe_sphere, toLp_smul, toLp_ofLp, map_smul, _root_.smul_apply,
      pauliProjection_eq_iff.1 (pauliProjection_coe a), smul_smul]
  have hcomm :
      pauliCLM (dι x u) (pauliCLM (dι x v) (a : ℂ²)) -
        pauliCLM (dι x v) (pauliCLM (dι x u) (a : ℂ²)) =
      (2 * I) • pauliCLM (toLp 2 (ofLp (dι x u) ⨯₃ ofLp (dι x v))) (a : ℂ²) := by
    simp only [pauliCLM_apply]
    simpa only [map_sub, map_mul, map_smul, _root_.sub_apply, mul_apply_eq_comp,
      _root_.smul_apply] using
      congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ ↦
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) m (a : ℂ²))
        (pauli_mul_sub_mul_pauli (ofLp (dι x u)) (ofLp (dι x v)))
  have htwo (w : ℂ²) : (2 * I) • w = (2 : ℝ) • I • w := by
    calc (2 * I) • w = (2 : ℂ) • I • w := mul_smul _ _ _
      _ = (2 : ℝ) • I • w := Complex.coe_smul 2 (I • w)
  rw [CovariantDerivative.curvatureTensor_trivial, LinearMap.zero_apply, LinearMap.zero_apply,
    LinearMap.zero_apply, zero_add, hom_pauliProjection_apply, hom_pauliProjection_apply,
    hom_pauliProjection_apply, hom_pauliProjection_apply, rangeInclusion_apply]
  refine Subtype.ext ?_
  rw [Submodule.coe_smul_of_tower, coe_pauliComplexStructure_apply, coe_rangeRetraction_apply]
  have key : (((ε : ℤ) : ℝ) / 2) • pauliCLM (dι x u) ((((ε : ℤ) : ℝ) / 2) •
        pauliCLM (dι x v) (a : ℂ²)) -
      (((ε : ℤ) : ℝ) / 2) • pauliCLM (dι x v) ((((ε : ℤ) : ℝ) / 2) •
        pauliCLM (dι x u) (a : ℂ²)) =
      (((ε : ℤ) : ℝ) / 2 * SmoothBundleForm.eval₂ sphereAreaForm x u v) • I • (a : ℂ²) := by
    rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
      smul_smul, smul_smul, ← smul_sub, hcomm, hcross, htwo, smul_comm I, smul_smul, smul_smul]
    have hsq := Int.cast_units_mul_self (R := ℝ) ε
    refine congrArg (fun r : ℝ ↦ r • I • (a : ℂ²)) ?_
    linear_combination (((ε : ℤ) : ℝ) / 2 * SmoothBundleForm.eval₂ sphereAreaForm x u v) * hsq
  refine (congrArg (pauliProjection ε x) key).trans ?_
  rw [ContinuousLinearMap.map_smul_of_tower, map_smul, pauliProjection_coe]

/-- **The curvature form of the Pauli eigenline `L_ε` is `(ε / 2) σ`**, for the area form `σ` of
`S²`. -/
theorem pauliCurvatureForm_eq (ε : ℤˣ) :
    pauliCurvatureForm ε =
      ((((ε : ℤ) : ℝ) / 2) • sphereAreaForm).val := by
  funext x
  ext v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq _).symm
  rw [hv, (isHermitianLine_pauliConnection ε).lineCurvatureForm_apply_eq
    (curvatureTensor_pauliConnection ε x (v 0) (v 1)), SmoothBundleForm.eval₂_apply,
    Submodule.coe_smul, Pi.smul_apply, _root_.smul_apply, smul_eq_mul]

/-- **The flux of the Pauli eigenline `L_ε` through `S²` is `2 π ε`**, for the outward
orientation. In complex terms, `∫ i F / (2 π) = -ε`. -/
theorem integralTopForm_pauliCurvatureForm (ε : ℤˣ) :
    integralTopForm (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
      (pauliCurvatureForm ε) = 2 * Real.pi * ((ε : ℤ) : ℝ) := by
  rw [pauliCurvatureForm_eq, integralTopForm_smul_sphereAreaForm]
  ring

/-- **The normalized flux of the Pauli eigenline `L_ε` is `ε`**, for the outward orientation of
`S²`. The curvature is `F = i f_ε`, so `∫ i F / (2 π) = -ε`. -/
theorem inv_two_pi_mul_integralTopForm_pauliCurvatureForm (ε : ℤˣ) :
    (2 * Real.pi)⁻¹ *
      integralTopForm (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
        (pauliCurvatureForm ε) = ((ε : ℤ) : ℝ) := by
  rw [integralTopForm_pauliCurvatureForm]
  exact inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) _

/-- **The normalized fluxes of the two Pauli bands add to zero.** -/
theorem inv_two_pi_mul_integralTopForm_pauliCurvatureForm_one_add_neg_one :
    (2 * Real.pi)⁻¹ *
        integralTopForm (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
          (pauliCurvatureForm 1) +
      (2 * Real.pi)⁻¹ *
        integralTopForm (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
          (pauliCurvatureForm (-1)) = 0 := by
  rw [inv_two_pi_mul_integralTopForm_pauliCurvatureForm,
    inv_two_pi_mul_integralTopForm_pauliCurvatureForm]
  norm_num

/-- **The curvature forms of the two Pauli bands cancel.** -/
theorem pauliCurvatureForm_one_add_neg_one :
    pauliCurvatureForm 1 + pauliCurvatureForm (-1) = 0 := by
  have h : (((1 : ℤˣ) : ℤ) : ℝ) / 2 + (((-1 : ℤˣ) : ℤ) : ℝ) / 2 = 0 := by norm_num
  rw [pauliCurvatureForm_eq, pauliCurvatureForm_eq, ← Submodule.coe_add, ← add_smul, h, zero_smul,
    Submodule.coe_zero]

/-- **The trace formula for the Pauli curvature**: with `P = (1 + ε x ⬝ σ) / 2` and its derivatives
`dP(u) = (ε / 2) u ⬝ σ` (`TauCeti.mvfderiv_pauliProjection`), one has
`i tr (P [dP(u), dP(v)]) = -f(u, v)`. -/
theorem I_mul_trace_pauli_commutator (ε : ℤˣ) (x : S²) (u v : TangentSpace (𝓡 2) x) :
    I * trace (((2 : ℂ)⁻¹ • (1 + ((ε : ℤ) : ℂ) • pauli (ofLp (x : ℝ³)))) *
      ((((ε : ℤ) : ℂ) / 2) • pauli (ofLp (dι x u)) * (((ε : ℤ) : ℂ) / 2) • pauli (ofLp (dι x v)) -
        (((ε : ℤ) : ℂ) / 2) • pauli (ofLp (dι x v)) *
          (((ε : ℤ) : ℂ) / 2) • pauli (ofLp (dι x u)))) =
      -((pauliCurvatureForm ε x ![u, v] : ℝ) : ℂ) := by
  have hsq := Int.cast_units_mul_self (R := ℂ) ε
  have hc : (((ε : ℤ) : ℂ) / 2) • pauli (ofLp (dι x u)) *
        (((ε : ℤ) : ℂ) / 2) • pauli (ofLp (dι x v)) -
      (((ε : ℤ) : ℂ) / 2) • pauli (ofLp (dι x v)) *
        (((ε : ℤ) : ℂ) / 2) • pauli (ofLp (dι x u)) =
      (((ε : ℤ) : ℂ) / 2 * (((ε : ℤ) : ℂ) / 2)) • (2 * I) •
        pauli (ofLp (dι x u) ⨯₃ ofLp (dι x v)) := by
    rw [← pauli_mul_sub_mul_pauli, smul_mul_smul_comm, smul_mul_smul_comm, smul_sub]
  rw [hc, (isHermitianLine_pauliConnection ε).lineCurvatureForm_apply_eq
    (curvatureTensor_pauliConnection ε x u v), eval₂_sphereAreaForm]
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, one_mul, trace_smul, trace_add, trace_pauli,
    trace_pauli_mul_pauli, smul_eq_mul]
  push_cast
  linear_combination (-(((ε : ℤ) : ℂ) / 2) *
    ((ofLp (x : ℝ³) ⬝ᵥ ofLp (dι x u) ⨯₃ ofLp (dι x v) : ℝ) : ℂ)) * hsq +
    (((ε : ℤ) : ℂ) ^ 3 / 2 *
      ((ofLp (x : ℝ³) ⬝ᵥ ofLp (dι x u) ⨯₃ ofLp (dι x v) : ℝ) : ℂ)) * I_mul_I

end TauCeti
