/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Analysis.Quaternion.Fueter
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# The exterior derivative of the coefficient forms of `Dq`

The boundary integrals of quaternionic analysis integrate `3`-forms on `Fin 4 → ℝ` of the shape
`y ↦ B y ∘ Dq`, where `Dq = dx∧dy∧dz − i dt∧dy∧dz − j dt∧dz∧dx − k dt∧dx∧dy` is the quaternionic
surface element and `B y : ℍ →L[ℝ] E` is a real-linear coefficient. For a function `f : ℍ → ℍ`,
read on `Fin 4 → ℝ` through the coordinates `dq`, the coefficients `h ↦ h * f` and `h ↦ f * h`
give the ordered forms `Dq * f` and `f * Dq` of the left and right Cauchy theorems.

This file computes their exterior derivatives (Mathlib's `extDeriv` on the normed space
`Fin 4 → ℝ`). The derivative of `B ∘ Dq` is the divergence `∑ᵢ ∂ᵢB (eᵢ)` of the ordered field
`B (eᵢ)`, where `e = (1, i, j, k)`, times the volume form `dt∧dx∧dy∧dz`, which on four vectors is
the determinant of the matrix with those rows. For the two ordered coefficients this divergence is
a Fueter operator:

`d (Dq * f) = (Fₗ f) dt∧dx∧dy∧dz`,   `d (f * Dq) = (Fᵣ f) dt∧dx∧dy∧dz`.

So `f` is left Fueter regular at a point exactly when it is differentiable there and `Dq * f` is
closed there, and likewise on the right with `f * Dq`. No regularity of the coefficients is
assumed: where `B` (respectively `f`) is not differentiable, the form is not differentiable either
and both sides are `0`. This is the smooth-form reading of the pointwise divergence identities
`∑ᵢ ∂ᵢ (eᵢ * f) = Fₗ f` and `∑ᵢ ∂ᵢ (f * eᵢ) = Fᵣ f` behind the Cauchy theorems.

## Main declarations

* `TauCeti.Quaternion.extDeriv_compContinuousAlternatingMap_Dq`: the exterior derivative of
  `y ↦ B y ∘ Dq` for an arbitrary coefficient field `B : (Fin 4 → ℝ) → ℍ →L[ℝ] E`.
* `TauCeti.Quaternion.extDeriv_Dq_mul`, `TauCeti.Quaternion.extDeriv_mul_Dq`:
  `d (Dq * f) = (Fₗ f) dV` and `d (f * Dq) = (Fᵣ f) dV`.
* `TauCeti.Quaternion.leftFueterAt_iff_differentiableAt_and_extDeriv_Dq_mul_eq_zero`,
  `TauCeti.Quaternion.rightFueterAt_iff_differentiableAt_and_extDeriv_mul_Dq_eq_zero`:
  Fueter regularity is differentiability together with closedness of the corresponding ordered
  form.

## References

* I. Frenkel and M. Libine, *Quaternionic analysis, representation theory and physics*,
  Adv. Math. 218 (2008), arXiv:0711.2699v5, §2.2, Proposition 4 (for `C¹` coefficients).
* A. Sudbery, *Quaternionic analysis*, Math. Proc. Cambridge Philos. Soc. 85 (1979), 199–225,
  for the forms `dq`, `Dq` and their exterior calculus.
-/

public section

open scoped Quaternion RealInnerProductSpace

namespace TauCeti.Quaternion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cofactor identity `adjugate A * A = det A • 1` for the matrix with rows `v k`, written
with the `3 × 3` minors `minorForm i` of the rows other than `v k`. -/
private theorem sum_mul_minorForm_removeNth (v : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    ∑ k : Fin 4, (-1 : ℝ) ^ (k : ℕ) *
        (v k j * ((-1 : ℝ) ^ (i : ℕ) * minorForm i (k.removeNth v))) =
      if i = j then (Matrix.of v).det else 0 := by
  have h := congrFun (congrFun (Matrix.adjugate_mul (Matrix.of v)) i) j
  simp only [Matrix.mul_apply, Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [minorForm_apply, Matrix.of_apply, Matrix.submatrix, Fin.removeNth_apply, pow_add]
  ring

/-- The alternation of a derivative `D` of coefficients of `Dq`: the `4`-form
`v ↦ ∑ₖ (-1)ᵏ D (v k) (Dq (v with v k removed))` is the volume form times `∑ᵢ D eᵢ eᵢ`. -/
private theorem sum_neg_one_pow_smul_apply_Dq_removeNth (D : (Fin 4 → ℝ) →L[ℝ] ℍ →L[ℝ] E)
    (v : Fin 4 → Fin 4 → ℝ) :
    ∑ k : Fin 4, (-1 : ℝ) ^ (k : ℕ) • D (v k) (Dq (k.removeNth v)) =
      (Matrix.of v).det • ∑ i : Fin 4, D (Pi.single i 1) (dq (Pi.single i 1)) := by
  have hv (k : Fin 4) : v k = ∑ j : Fin 4, v k j • Pi.single j 1 := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  have hD (k : Fin 4) : D (v k) (Dq (k.removeNth v)) = ∑ i : Fin 4, ∑ j : Fin 4,
      (v k j * ((-1 : ℝ) ^ (i : ℕ) * minorForm i (k.removeNth v))) •
        D (Pi.single j 1) (dq (Pi.single i 1)) := by
    conv_lhs => rw [hv k, Dq_apply]
    simp only [map_sum, map_smul, dq_single, one_smul, _root_.sum_apply, _root_.smul_apply,
      Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring_nf
  simp only [hD, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp), ← Finset.sum_smul,
    sum_mul_minorForm_removeNth]
  · simp
  · rw [← Finset.sum_smul, sum_mul_minorForm_removeNth]
    simp [Ne.symm hji]

/-- A real-linear map on `ℍ` is recovered from its composite with `Dq` by evaluating on the
coordinate triples. -/
private theorem eq_sum_smulRight_compContinuousAlternatingMap_Dq (L : ℍ →L[ℝ] E) :
    L = ∑ i : Fin 4, (innerSL ℝ (dq (Pi.single i 1))).smulRight
      ((-1 : ℝ) ^ (i : ℕ) • L.compContinuousAlternatingMap Dq
        (fun r ↦ Pi.single (i.succAbove r) 1)) := by
  ext h
  conv_lhs => rw [← _root_.Quaternion.sum_inner_dq_single_smul h]
  simp [map_sum, real_inner_comm, smul_smul, ← pow_add, ← two_mul, pow_mul]

/-- Composition with `Dq`, as a continuous linear map on coefficients. -/
private noncomputable def compDqCLM :
    (ℍ →L[ℝ] E) →L[ℝ] ((Fin 4 → ℝ) [⋀^Fin 3]→L[ℝ] E) :=
  LinearMap.mkContinuous
    { toFun (L : ℍ →L[ℝ] E) := L.compContinuousAlternatingMap Dq
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp } ‖Dq‖ fun L ↦ by
    rw [mul_comm]
    exact ContinuousLinearMap.norm_compContinuousAlternatingMap_le L Dq

private theorem compDqCLM_apply (L : ℍ →L[ℝ] E) :
    compDqCLM L = L.compContinuousAlternatingMap Dq :=
  rfl

/-- **The exterior derivative of a coefficient form of `Dq`.** For a field of real-linear
coefficients `B : (Fin 4 → ℝ) → ℍ →L[ℝ] E`, the exterior derivative of the `3`-form
`y ↦ B y ∘ Dq` at `x` is the volume form `dt∧dx∧dy∧dz` (on `v`, the determinant of the matrix with
rows `v`) times the divergence `∑ᵢ ∂ᵢB (eᵢ)` of the ordered field `B (eᵢ)`, `e = (1, i, j, k)`.
No differentiability of `B` is assumed: when `B` is not differentiable at `x`, neither is the
form, and both sides are `0`. -/
theorem extDeriv_compContinuousAlternatingMap_Dq (B : (Fin 4 → ℝ) → ℍ →L[ℝ] E)
    (x : Fin 4 → ℝ) (v : Fin 4 → Fin 4 → ℝ) :
    extDeriv (fun y ↦ (B y).compContinuousAlternatingMap Dq) x v =
      (Matrix.of v).det • ∑ i : Fin 4, fderiv ℝ B x (Pi.single i 1) (dq (Pi.single i 1)) := by
  by_cases hB : DifferentiableAt ℝ B x
  · have hω : HasFDerivAt (fun y ↦ (B y).compContinuousAlternatingMap Dq)
        (compDqCLM.comp (fderiv ℝ B x)) x :=
      (compDqCLM (E := E)).hasFDerivAt.comp x hB.hasFDerivAt
    rw [extDeriv, hω.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ← sum_neg_one_pow_smul_apply_Dq_removeNth]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [compDqCLM_apply, ← Int.cast_smul_eq_zsmul ℝ]
  · have hω : ¬ DifferentiableAt ℝ (fun y ↦ (B y).compContinuousAlternatingMap Dq) x := by
      refine fun hω ↦ hB ?_
      have hrec : B = fun y ↦ ∑ i : Fin 4, (innerSL ℝ (dq (Pi.single i 1))).smulRight
          ((-1 : ℝ) ^ (i : ℕ) • (B y).compContinuousAlternatingMap Dq
            (fun r ↦ Pi.single (i.succAbove r) 1)) :=
        funext fun y ↦ eq_sum_smulRight_compContinuousAlternatingMap_Dq (B y)
      rw [hrec]
      fun_prop
    rw [extDeriv_zero_of_not_differentiableAt hω, fderiv_zero_of_not_differentiableAt hB]
    simp

/-- The derivative of a coefficient field `y ↦ M (f (dq y))`, for a continuous linear `M` from
which `f (dq y)` is recovered by evaluation at `1`. No differentiability is assumed: both sides
vanish when `f` is not differentiable. -/
private theorem fderiv_comp_dq_of_apply_one {M : ℍ →L[ℝ] ℍ →L[ℝ] ℍ} (hM : ∀ a, M a 1 = a)
    (f : ℍ → ℍ) (x : Fin 4 → ℝ) :
    fderiv ℝ (fun y ↦ M (f (dq y))) x = M.comp ((fderiv ℝ f (dq x)).comp dq) := by
  by_cases hf : DifferentiableAt ℝ f (dq x)
  · exact (M.hasFDerivAt.comp x (hf.hasFDerivAt.comp x dq.hasFDerivAt)).fderiv
  · let e := (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).symm.toContinuousLinearEquiv
    have he (y : Fin 4 → ℝ) : dq y = e y := congrFun coe_dq y
    have hB : ¬ DifferentiableAt ℝ (fun y ↦ M (f (dq y))) x := by
      refine fun hB ↦ hf ?_
      have h : DifferentiableAt ℝ (f ∘ e) x := by
        simpa [Function.comp_def, ← he, hM] using
          (ContinuousLinearMap.apply ℝ ℍ (1 : ℍ)).differentiableAt.comp x hB
      rwa [e.comp_right_differentiableAt_iff, ← he] at h
    rw [fderiv_zero_of_not_differentiableAt hB, fderiv_zero_of_not_differentiableAt hf]
    simp

/-- **`d (Dq * f) = (Fₗ f) dV`.** The exterior derivative of the `3`-form `Dq * f`, with the
coefficient `f : ℍ → ℍ` read in the coordinates `dq` and multiplied on the right of `Dq`, is the
left Fueter operator of `f` times the volume form `dt∧dx∧dy∧dz`, the determinant of the four
tangent vectors. No regularity of `f` is assumed: when `f` is not differentiable at `dq x`, both
sides are `0`. -/
theorem extDeriv_Dq_mul (f : ℍ → ℍ) (x : Fin 4 → ℝ) (v : Fin 4 → Fin 4 → ℝ) :
    extDeriv (fun y ↦ ((ContinuousLinearMap.mul ℝ ℍ).flip (f (dq y))).compContinuousAlternatingMap
      Dq) x v = (Matrix.of v).det • fueterLeft (fderiv ℝ f (dq x)) := by
  rw [extDeriv_compContinuousAlternatingMap_Dq,
    fderiv_comp_dq_of_apply_one (fun a ↦ by simp) f x, fueterLeft_eq_sum]
  simp

/-- **`d (f * Dq) = (Fᵣ f) dV`.** The exterior derivative of the `3`-form `f * Dq`, with the
coefficient `f : ℍ → ℍ` read in the coordinates `dq` and multiplied on the left of `Dq`, is the
right Fueter operator of `f` times the volume form `dt∧dx∧dy∧dz`. No regularity of `f` is
assumed. -/
theorem extDeriv_mul_Dq (f : ℍ → ℍ) (x : Fin 4 → ℝ) (v : Fin 4 → Fin 4 → ℝ) :
    extDeriv (fun y ↦ (ContinuousLinearMap.mul ℝ ℍ (f (dq y))).compContinuousAlternatingMap Dq)
      x v = (Matrix.of v).det • fueterRight (fderiv ℝ f (dq x)) := by
  rw [extDeriv_compContinuousAlternatingMap_Dq,
    fderiv_comp_dq_of_apply_one (fun a ↦ by simp) f x, fueterRight_eq_sum]
  simp

/-- `f` is left Fueter regular at `dq x` exactly when it is differentiable there and the form
`Dq * f` is closed at `x`. -/
theorem leftFueterAt_iff_differentiableAt_and_extDeriv_Dq_mul_eq_zero {f : ℍ → ℍ} {x : Fin 4 → ℝ} :
    LeftFueterAt f (dq x) ↔ DifferentiableAt ℝ f (dq x) ∧
      extDeriv (fun y ↦ ((ContinuousLinearMap.mul ℝ ℍ).flip (f (dq y))).compContinuousAlternatingMap
        Dq) x = 0 := by
  refine ⟨fun hf ↦ ⟨hf.differentiableAt, ?_⟩, fun ⟨hf, h⟩ ↦ ?_⟩
  · refine ContinuousAlternatingMap.ext fun v ↦ ?_
    simp [extDeriv_Dq_mul, hf.fueterLeft_fderiv]
  · have h1 := congrArg (fun ω ↦ ω fun i ↦ Pi.single i 1) h
    have hI : (Matrix.of fun i : Fin 4 ↦ (Pi.single i 1 : Fin 4 → ℝ)) = 1 :=
      Matrix.ext fun _ _ ↦ Matrix.one_eq_pi_single.symm
    simp only [extDeriv_Dq_mul, hI, Matrix.det_one, one_smul] at h1
    rw [hf.hasFDerivAt.leftFueterAt_iff]
    simpa using h1

/-- `f` is right Fueter regular at `dq x` exactly when it is differentiable there and the form
`f * Dq` is closed at `x`. -/
theorem rightFueterAt_iff_differentiableAt_and_extDeriv_mul_Dq_eq_zero {f : ℍ → ℍ} {x : Fin 4 → ℝ} :
    RightFueterAt f (dq x) ↔ DifferentiableAt ℝ f (dq x) ∧
      extDeriv (fun y ↦ (ContinuousLinearMap.mul ℝ ℍ (f (dq y))).compContinuousAlternatingMap Dq)
        x = 0 := by
  refine ⟨fun hf ↦ ⟨hf.differentiableAt, ?_⟩, fun ⟨hf, h⟩ ↦ ?_⟩
  · refine ContinuousAlternatingMap.ext fun v ↦ ?_
    simp [extDeriv_mul_Dq, hf.fueterRight_fderiv]
  · have h1 := congrArg (fun ω ↦ ω fun i ↦ Pi.single i 1) h
    have hI : (Matrix.of fun i : Fin 4 ↦ (Pi.single i 1 : Fin 4 → ℝ)) = 1 :=
      Matrix.ext fun _ _ ↦ Matrix.one_eq_pi_single.symm
    simp only [extDeriv_mul_Dq, hI, Matrix.det_one, one_smul] at h1
    rw [hf.hasFDerivAt.rightFueterAt_iff]
    simpa using h1

end TauCeti.Quaternion
