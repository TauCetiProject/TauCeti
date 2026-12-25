/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.AffineInvariantDistance
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic

/-!
# Metric inequalities on the positive definite cone

The matrix logarithm contracts the affine-invariant distance to the Frobenius distance
(`Matrix.frobenius_norm_cfc_log_sub_cfc_log_le_riemDist`). This exponential metric increasing
property gives separation and the triangle inequality for `Matrix.riemDist`. Indeed, after a
congruence moving the first vertex to the identity, the two incident distances are exactly
the norms of the logarithms of the other vertices.

We apply the infinitesimal exponential metric increasing inequality to the logarithm of
the curve `Xᴴ exp(tH) X`. The curve has constant affine-invariant speed `‖H‖`, so the mean
value inequality bounds the difference of the endpoint logarithms.

## References

* R. Bhatia, *Positive Definite Matrices*, Princeton University Press (2007), Chapter 6.
* A. Terras, *Harmonic Analysis on Symmetric Spaces — Higher Rank Spaces, Positive Definite
  Matrix Space and Generalizations*, 2nd ed., Springer (2016), Theorem 1.1.1.
-/

public section

open NormedSpace
open scoped MatrixOrder ComplexOrder Topology

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
variable {A B C H X : Matrix n n 𝕜}

open scoped Matrix.Norms.Frobenius

/-- The Frobenius speed of the logarithm of a curve in the positive definite cone is bounded
by its affine-invariant speed. It suffices that the curve stay in the cone near `t`.
If its logarithm is not differentiable there, the left side vanishes by convention. -/
theorem frobenius_norm_deriv_cfc_log_le (γ : ℝ → Matrix n n 𝕜) {t : ℝ}
    (hp : ∀ᶠ s in 𝓝 t, (γ s).PosDef) :
    ‖deriv (fun s ↦ cfc Real.log (γ s)) t‖ ≤
      ‖(CFC.sqrt (γ t))⁻¹ * deriv γ t * (CFC.sqrt (γ t))⁻¹‖ := by
  let η := fun s ↦ cfc Real.log (γ s)
  by_cases hd : DifferentiableAt ℝ η t
  case neg =>
    exact (congrArg norm (deriv_zero_of_not_differentiableAt hd)).trans_le
      (norm_zero.trans_le (norm_nonneg _))
  have hη : ∀ s, (η s).IsHermitian := fun s ↦
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (γ s))
  have hK : (deriv η t).IsHermitian := by
    apply isHermitian_iff_isSelfAdjoint.mpr
    refine (deriv.star (f := η) (x := t)).symm.trans ?_
    exact congrArg (fun f ↦ deriv f t) (funext fun s ↦ (hη s).isSelfAdjoint.star_eq)
  have hexp_eq {M : Matrix n n 𝕜} (h : M.IsHermitian) : cfc Real.exp M = exp M := by
    open scoped Matrix.Norms.L2Operator in
      let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
      exact CFC.real_exp_eq_normedSpace_exp h.isSelfAdjoint
  have ht := hp.self_of_nhds
  have he : cfc (fun x ↦ Real.exp (-x / 2)) (η t) = (CFC.sqrt (γ t))⁻¹ := by
    have hs := (hη t).smul (IsSelfAdjoint.all (-(1 / 2) : ℝ))
    rw [CFC.sqrt_eq_rpow, ht.rpow_eq_exp_smul_cfc_log, ← Matrix.exp_neg, ← neg_smul]
    refine Eq.trans ?_ (hexp_eq hs)
    refine Eq.trans ?_ (cfc_comp_const_mul (-(1 / 2)) Real.exp (η t)
      (ha := (hη t).isSelfAdjoint))
    exact cfc_congr fun x _ ↦ congrArg Real.exp (by ring)
  -- The exponential has the same derivative along η and its tangent line at t.
  have hD : deriv (fun u : ℝ ↦ cfc Real.exp (η t + u • deriv η t)) 0 = deriv γ t := by
    have hexp := (exp_analytic (𝕂 := ℝ) (η t)).differentiableAt.hasFDerivAt
    have hline : HasDerivAt (fun u : ℝ ↦ η t + u • deriv η t) (deriv η t) 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).smul_const (deriv η t)).const_add (η t)
      rw [one_smul] at h
      exact h
    have h₁ := hexp.comp_hasDerivAt_of_eq 0 hline (by simp)
    have h₂ := hexp.comp_hasDerivAt t hd.hasDerivAt
    refine ((h₁.congr_of_eventuallyEq (.of_forall fun u ↦
      hexp_eq ((hη t).add (hK.smul (IsSelfAdjoint.all u))))).deriv).trans ?_
    exact (h₂.congr_of_eventuallyEq (hp.mono fun s hs ↦ hs.exp_cfc_log.symm)).deriv.symm
  simpa only [he, hD] using
    (hη t).frobenius_norm_le_frobenius_norm_cfc_mul_deriv_cfc_exp_mul hK

/-- Congruence by an invertible matrix preserves the affine-invariant speed at a positive
definite matrix, for any velocity matrix `V`. -/
theorem PosDef.frobenius_norm_inv_sqrt_mul_conjTranspose_mul_mul_mul_inv_sqrt
    (hA : A.PosDef) (hX : IsUnit X) (V : Matrix n n 𝕜) :
    ‖(CFC.sqrt (Xᴴ * A * X))⁻¹ * (Xᴴ * V * X) * (CFC.sqrt (Xᴴ * A * X))⁻¹‖ =
      ‖(CFC.sqrt A)⁻¹ * V * (CFC.sqrt A)⁻¹‖ := by
  let P := Xᴴ * A * X
  have hP : P.PosDef := hA.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hX)
  have hstar := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq
  -- The normalized factor is unitary since P is the Gram matrix of √A X.
  let U := (CFC.sqrt P)⁻¹ * Xᴴ * CFC.sqrt A
  have hU : U ∈ unitaryGroup n 𝕜 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    simp only [U, conjTranspose_mul, hstar, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt A) (CFC.sqrt A), CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
    simpa only [P, Matrix.mul_assoc] using hP.inv_sqrt_mul_mul_conjTranspose_inv_sqrt
  have hvel : (CFC.sqrt P)⁻¹ * (Xᴴ * V * X) * (CFC.sqrt P)⁻¹ =
      U * ((CFC.sqrt A)⁻¹ * V * (CFC.sqrt A)⁻¹) * Uᴴ := by
    simp only [U, conjTranspose_mul, hstar, conjTranspose_conjTranspose,
      (isHermitian_inv_sqrt P).eq, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ hA.isUnit_det_sqrt,
      nonsing_inv_mul_cancel_left _ _ hA.isUnit_det_sqrt]
  exact (congrArg norm hvel).trans (UnitaryGroup.frobenius_norm_conj ⟨U, hU⟩ _)

/-- The curve `γ(t) = Xᴴ exp(tH) X` has constant affine-invariant speed `‖H‖` for
Hermitian `H` and invertible `X`. -/
theorem IsHermitian.frobenius_norm_inv_sqrt_mul_deriv_conjTranspose_mul_exp_smul_mul_mul_inv_sqrt
    (hH : H.IsHermitian) (hX : IsUnit X) (t : ℝ) :
    let γ := fun s : ℝ ↦ Xᴴ * NormedSpace.exp (s • H) * X
    ‖(CFC.sqrt (γ t))⁻¹ * deriv γ t * (CFC.sqrt (γ t))⁻¹‖ = ‖H‖ := by
  intro γ
  have hd : HasDerivAt γ (Xᴴ * (NormedSpace.exp (t • H) * H) * X) t :=
    ((hasDerivAt_exp_smul_const H t).const_mul Xᴴ).mul_const X
  let P := NormedSpace.exp (t • H)
  have hP : P.PosDef := (hH.smul (IsSelfAdjoint.all t)).posDef_exp
  have hcomm : Commute (CFC.sqrt P) H := ((Commute.refl H).smul_right t).exp_right.symm.cfcSqrt
  have hvel : P * H = CFC.sqrt P * (H * CFC.sqrt P) := by
    rw [← hcomm.eq, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  rw [hd.deriv, hP.frobenius_norm_inv_sqrt_mul_conjTranspose_mul_mul_mul_inv_sqrt hX,
    hvel, nonsing_inv_mul_cancel_left _ _ hP.isUnit_det_sqrt,
    mul_nonsing_inv_cancel_right _ _ hP.isUnit_det_sqrt]

/-- **Exponential metric increasing property**. The Frobenius distance of the logarithms of
two positive definite matrices is at most their affine-invariant distance. -/
theorem frobenius_norm_cfc_log_sub_cfc_log_le_riemDist (hA : A.PosDef) (hB : B.PosDef) :
    ‖cfc Real.log A - cfc Real.log B‖ ≤ riemDist A B := by
  let X := CFC.sqrt A
  let H := cfc Real.log (X⁻¹ * B * X⁻¹)
  have hX : IsUnit X := (isUnit_iff_isUnit_det _).mpr hA.isUnit_det_sqrt
  have hH : H.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
  let γ := fun t : ℝ ↦ Xᴴ * exp (t • H) * X
  have hp : ∀ t, (γ t).PosDef := fun t ↦
    (hH.smul (IsSelfAdjoint.all t)).posDef_exp.conjTranspose_mul_mul_same
      (mulVec_injective_of_isUnit hX)
  have hstar : Xᴴ = X := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq
  have h₀ : γ 0 = A := by
    simp only [γ, zero_smul, exp_zero, hstar, Matrix.mul_one]
    exact CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have h₁ : γ 1 = B := by
    have he : exp H = X⁻¹ * B * X⁻¹ := (hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB).exp_cfc_log
    simp only [γ, one_smul, he, hstar]
    rw [Matrix.mul_assoc X, nonsing_inv_mul_cancel_right X _ hA.isUnit_det_sqrt,
      mul_nonsing_inv_cancel_left X _ hA.isUnit_det_sqrt]
  let η := fun s ↦ cfc Real.log (γ s)
  -- Smoothness of the logarithm is available in operator norm. Differentiability
  -- uses only the common matrix topology.
  have hη : Differentiable ℝ η := by
    open scoped Matrix.Norms.L2Operator in
      let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
      have hl := (contDiffOn_cfc_log (n := n) (𝕜 := 𝕜) (k := 1)).restrict_scalars ℝ
      have hd : Differentiable ℝ γ :=
        ((differentiable_exp_smul_const ℝ H).const_mul Xᴴ).mul_const X
      exact differentiableOn_univ.mp ((hl.differentiableOn one_ne_zero).comp
        hd.differentiableOn fun s _ ↦ hp s)
  rw [norm_sub_rev]
  have hbound : ‖η 1 - η 0‖ ≤ ‖H‖ := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01' (f' := deriv η)
      (fun t _ ↦ (hη t).hasDerivAt.hasDerivWithinAt) fun t _ ↦ ?_
    exact (frobenius_norm_deriv_cfc_log_le γ (.of_forall hp)).trans_eq
      (hH.frobenius_norm_inv_sqrt_mul_deriv_conjTranspose_mul_exp_smul_mul_mul_inv_sqrt hX t)
  simpa only [η, h₁, h₀, riemDist_def, H, X] using hbound

/-- **Separation** for the affine-invariant distance on positive definite matrices. -/
@[simp]
theorem riemDist_eq_zero_iff (hA : A.PosDef) (hB : B.PosDef) : riemDist A B = 0 ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ riemDist_self hA⟩
  have hlog := sub_eq_zero.mp (norm_le_zero_iff.mp
    ((frobenius_norm_cfc_log_sub_cfc_log_le_riemDist hA hB).trans_eq h))
  exact hA.exp_cfc_log.symm.trans ((congrArg exp hlog).trans hB.exp_cfc_log)

/-- **Triangle inequality** for the affine-invariant distance on positive definite matrices. -/
theorem riemDist_triangle (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) :
    riemDist A C ≤ riemDist A B + riemDist B C := by
  have hX : IsUnit (CFC.sqrt A)⁻¹ :=
    isUnit_nonsing_inv_iff.mpr ((isUnit_iff_isUnit_det _).mpr hA.isUnit_det_sqrt)
  have hcongr := riemDist_conjTranspose_mul_mul hB.posSemidef hC.isHermitian hX
  rw [(isHermitian_inv_sqrt A).eq] at hcongr
  rw [riemDist_def A C, riemDist_def A B, ← hcongr]
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add_right
    (frobenius_norm_cfc_log_sub_cfc_log_le_riemDist
      (hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB) (hA.posDef_inv_sqrt_mul_mul_inv_sqrt hC)) _)

end Matrix
