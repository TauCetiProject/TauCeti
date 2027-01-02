/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Sphere.PauliLine.Basic
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.IdempotentRange

/-!
# The curvature and flux of the Pauli eigenlines

The connection `P_ε ∘ d` on the Pauli eigenline `L_ε` over `S²` has curvature form
`f_ε = (ε / 2) σ`, for the outward area form `σ`, in the convention `R = f J` of
`CovariantDerivative.lineCurvatureForm`. Its flux is `2 π ε`, so the two bands cancel.

## Main results

* `TauCeti.curvatureTensor_pauliConnection`: the curvature is `(ε / 2) σ(u, v) i`.
* `TauCeti.pauliCurvatureForm_eq`: the curvature form is `(ε / 2) σ`.
* `TauCeti.pauliCurvatureForm_neg`: the two bands have opposite curvature forms.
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

/-- The scaled Pauli commutator evaluated on a signed eigenline vector. -/
private theorem pauliProjection_commutator_apply (ε : ℤˣ) (x : S²)
    (u v : TangentSpace (𝓡 2) x) (a : PauliLine ε x) :
    (((ε : ℤ) : ℝ) / 2) • pauliCLM (dι x u) ((((ε : ℤ) : ℝ) / 2) •
        pauliCLM (dι x v) (a : ℂ²)) -
      (((ε : ℤ) : ℝ) / 2) • pauliCLM (dι x v) ((((ε : ℤ) : ℝ) / 2) •
        pauliCLM (dι x u) (a : ℂ²)) =
      (((ε : ℤ) : ℝ) / 2 * SmoothBundleForm.eval₂ sphereAreaForm x u v) • I • (a : ℂ²) := by
  have hcross : pauliCLM (toLp 2 (ofLp (dι x u) ⨯₃ ofLp (dι x v))) (a : ℂ²) =
      (SmoothBundleForm.eval₂ sphereAreaForm x u v * ((ε : ℤ) : ℝ)) • (a : ℂ²) := by
    rw [cross_mvfderiv_coe_sphere, toLp_smul, toLp_ofLp, map_smul, _root_.smul_apply,
      pauliProjection_eq_iff.1 (ContinuousLinearMap.IsIdempotentElem.apply_coe_range
        (isIdempotentElem_pauliProjection ε x) a), smul_smul]
  have htwo (w : ℂ²) : (2 * I) • w = (2 : ℝ) • I • w := by
    calc (2 * I) • w = (2 : ℂ) • I • w := mul_smul _ _ _
      _ = (2 : ℝ) • I • w := Complex.coe_smul 2 (I • w)
  rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
    smul_smul, smul_smul, ← smul_sub, pauliCLM_commutator_apply, hcross, htwo, smul_comm I,
    smul_smul, smul_smul]
  have hsq := Int.cast_units_mul_self (R := ℝ) ε
  refine congrArg (fun r : ℝ ↦ r • I • (a : ℂ²)) ?_
  linear_combination (((ε : ℤ) : ℝ) / 2 * SmoothBundleForm.eval₂ sphereAreaForm x u v) * hsq

/-- **The curvature of the Pauli connection** is `(ε / 2) σ(u, v) i`. -/
theorem curvatureTensor_pauliConnection (ε : ℤˣ) (x : S²) (u v : TangentSpace (𝓡 2) x)
    (a : PauliLine ε x) :
    CovariantDerivative.curvatureTensor (I := 𝓡 2) (F := ℂ) (V := PauliLine ε)
        (pauliConnection ε) x u v a =
      (((ε : ℤ) : ℝ) / 2 * SmoothBundleForm.eval₂ sphereAreaForm x u v) •
        (Complex.smulIEquiv (PauliLine ε x)).toContinuousLinearMap a := by
  -- The curvature of `P ∘ d` is `P [dP, dP]`.
  let D : CovariantDerivative (𝓡 2) ℂ (PauliLine ε) :=
    rangeConnection (contMDiff_pauliProjection ε) (isIdempotentElem_pauliProjection ε)
      (nonempty_pauliLineEquiv ε) (by simp)
  have hD : pauliConnection ε = D := pauliConnection_eq_rangeConnection ε
  have : CovariantDerivative.ContMDiffCovariantDerivative D ∞ := by
    rw [← hD]
    infer_instance
  rw [CovariantDerivative.curvatureTensor_congr (pauliConnection ε) (cov' := D)
    (fun σ _ y ↦ by rw [hD])]
  refine Subtype.ext ((coe_curvatureTensor_rangeConnection (contMDiff_pauliProjection ε)
    (isIdempotentElem_pauliProjection ε) (nonempty_pauliLineEquiv ε) x u v a).trans ?_)
  rw [Submodule.coe_smul_of_tower, ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply,
    Submodule.coe_smul]
  simp only [mvfderiv_pauliProjection_apply]
  -- Project the scaled commutator back to the eigenline.
  rw [pauliProjection_commutator_apply, ContinuousLinearMap.map_smul_of_tower, map_smul,
    ContinuousLinearMap.IsIdempotentElem.apply_coe_range (isIdempotentElem_pauliProjection ε x)]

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

/-- **Changing the sign of the eigenline changes the sign of the Pauli curvature form.** -/
theorem pauliCurvatureForm_neg (ε : ℤˣ) : pauliCurvatureForm (-ε) = -pauliCurvatureForm ε := by
  have h : (((-ε : ℤˣ) : ℤ) : ℝ) / 2 = -(((ε : ℤ) : ℝ) / 2) := by
    push_cast
    ring
  rw [pauliCurvatureForm_eq, pauliCurvatureForm_eq, h, neg_smul, Submodule.coe_neg]

/-- **The curvature forms of the two Pauli bands cancel.** -/
theorem pauliCurvatureForm_add_neg (ε : ℤˣ) :
    pauliCurvatureForm ε + pauliCurvatureForm (-ε) = 0 := by
  rw [pauliCurvatureForm_neg, add_neg_cancel]

/-- **The normalized fluxes of the two Pauli bands add to zero.** -/
theorem inv_two_pi_mul_integralTopForm_pauliCurvatureForm_add_neg (ε : ℤˣ) :
    (2 * Real.pi)⁻¹ *
        integralTopForm (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
          (pauliCurvatureForm ε) +
      (2 * Real.pi)⁻¹ *
        integralTopForm (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
          (pauliCurvatureForm (-ε)) = 0 := by
  rw [inv_two_pi_mul_integralTopForm_pauliCurvatureForm,
    inv_two_pi_mul_integralTopForm_pauliCurvatureForm]
  push_cast
  ring

/-- **The trace formula for the Pauli curvature**: for the matrices of `P = P_ε(x)` and of its
derivatives `dP(u)`, one has `i tr (P [dP(u), dP(v)]) = -f(u, v)`. -/
theorem I_mul_trace_pauli_commutator (ε : ℤˣ) (x : S²) (u v : TangentSpace (𝓡 2) x) :
    let M := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm
    let dP := mvfderiv (𝓡 2) (pauliProjection ε) x
    I * trace (M (pauliProjection ε x) * (M (dP u) * M (dP v) - M (dP v) * M (dP u))) =
      -((pauliCurvatureForm ε x ![u, v] : ℝ) : ℂ) := by
  have hσ (r : ℝ) (y : ℝ³) : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm (r • pauliCLM y) =
      (r : ℂ) • pauli (ofLp y) := by
    rw [StarAlgEquiv.symm_apply_eq]
    ext w i
    rw [map_smul, _root_.smul_apply, _root_.smul_apply, pauliCLM_apply, Complex.coe_smul]
  have hP : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm (pauliProjection ε x) =
      (2 : ℂ)⁻¹ • (1 + ((ε : ℤ) : ℂ) • pauli (ofLp (x : ℝ³))) := by
    rw [StarAlgEquiv.symm_apply_eq]
    ext w i
    rw [pauliProjection_apply, map_smul, map_add, map_one, map_smul, _root_.smul_apply,
      _root_.add_apply, _root_.smul_apply, ← pauliCLM_apply, ← Complex.coe_smul, ← Complex.coe_smul]
    push_cast
    rfl
  have hdP (w : TangentSpace (𝓡 2) x) : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm
      (mvfderiv (𝓡 2) (pauliProjection ε) x w) =
        (((ε : ℤ) : ℂ) / 2) • pauli (ofLp (dι x w)) := by
    rw [mvfderiv_pauliProjection, hσ]
    push_cast
    rfl
  intro M dP
  simp only [M, dP, hP, hdP]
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
