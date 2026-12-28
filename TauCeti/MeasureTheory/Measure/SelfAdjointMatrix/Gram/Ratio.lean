/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.PosDef.Ratio
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Gram.Basic
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosDef.Measurable
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# The ratio and the sum of two matrix Gamma variables

This file computes the image of a product of two matrix Gamma laws on the positive definite matrices
over `ℝ` or `ℂ` under the change of variables `(A, B) ↦ (U, S)`, where `S = A + B` and
`U = (A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` is the ratio `TauCeti.SelfAdjointMatrix.betaRatio`.
The image is a product again, of the measure
`(det U) ^ (a - h) * (det (1 - U)) ^ (b - h) dU` on `0 < U < 1` with a matrix Gamma law, where
`h = TauCeti.SelfAdjointMatrix.dimDivRank 𝕜 m`; the measures are not normalized.

The proof substitutes `S = A + B` for `B`, exchanges the two integrals, and for fixed `S` uses the
Jacobian of the congruence `U ↦ S ^ (1/2) * U * S ^ (1/2)`.

## Main definition

* `TauCeti.SelfAdjointMatrix.detBetaMeasure`: the unnormalized matrix Beta law on `0 < U < 1`.

## Main result

* `TauCeti.SelfAdjointMatrix.map_betaRatio_add_prod_detExpMeasure`: the image of a product of matrix
  Gamma laws under `(A, B) ↦ (U, S)`.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley (1982), Theorem 3.3.1.
* A. M. Mathai, S. B. Provost and H. J. Haubold, *Multivariate Statistical Analysis in the Real and
  Complex Domains*, Springer (2022), Chapter 5.
-/

public section

noncomputable section

open MeasureTheory Module Set
open _root_.Matrix (measurableSet_setOf_posDef_selfAdjoint
  measurableSet_setOf_posDef_and_one_sub_selfAdjoint)
open scoped ENNReal ComplexOrder Matrix MatrixOrder TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-- The identity matrix, as a self-adjoint matrix. -/
private def oneCoe : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) :=
  ⟨1, selfAdjoint.mem_iff.2 (star_one _)⟩

private theorem coe_oneCoe :
    ((oneCoe : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : Matrix (Fin m) (Fin m) 𝕜) =
      1 := rfl

private theorem coe_oneCoe_sub (U : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    ((oneCoe - U : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
      Matrix (Fin m) (Fin m) 𝕜) = 1 - U := by
  rw [Submodule.coe_sub, coe_oneCoe]

open scoped Classical in
/-- The density of the power `(det A) ^ a d_* A` with respect to the coordinate measure. -/
private def coneDensity (a : ℝ) (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℝ≥0∞ :=
  if (A : Matrix (Fin m) (Fin m) 𝕜).PosDef then
    ENNReal.ofReal (RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).det ^ (a - dimDivRank 𝕜 m)) else 0

/-- The exponential factor `exp (-θ tr A)`. -/
private def expTrace (θ : ℝ) (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(θ * RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).trace)))

private theorem expTrace_mul_expTrace_sub (θ : ℝ)
    (A S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    expTrace θ A * expTrace θ (S - A) = expTrace θ S := by
  rw [expTrace, expTrace, expTrace, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    Submodule.coe_sub, Matrix.trace_sub, map_sub]
  ring_nf

/-- The cone density is homogeneous under the congruence by an invertible matrix `C`: it gains the
factor `(‖det C‖ ^ 2) ^ (e - h)`. -/
private theorem coneDensity_selfAdjointConjugate {C : Matrix (Fin m) (Fin m) 𝕜} (hC : C.det ≠ 0)
    (e : ℝ) (U : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    coneDensity e (Matrix.selfAdjointConjugate ℝ C U) =
      ENNReal.ofReal ((‖C.det‖ ^ 2) ^ (e - dimDivRank 𝕜 m)) * coneDensity e U := by
  have hiff : (Matrix.selfAdjointConjugate ℝ C U : Matrix (Fin m) (Fin m) 𝕜).PosDef ↔
      (U : Matrix (Fin m) (Fin m) 𝕜).PosDef := by
    rw [Matrix.coe_selfAdjointConjugate_apply, ← Matrix.star_eq_conjTranspose]
    exact Matrix.IsUnit.posDef_star_right_conjugate_iff
      ((Matrix.isUnit_iff_isUnit_det C).2 hC.isUnit)
  by_cases hU : (U : Matrix (Fin m) (Fin m) 𝕜).PosDef
  · rw [coneDensity, coneDensity, ite_eq_left (hiff.2 hU), ite_eq_left hU,
      ← ENNReal.ofReal_mul (by positivity), Matrix.re_det_coe_selfAdjointConjugate_apply,
      Real.mul_rpow (sq_nonneg _) hU.posSemidef.re_det_nonneg]
  · rw [coneDensity, coneDensity, ite_eq_right (mt hiff.1 hU), ite_eq_right hU, mul_zero]

/-- If `S` is not positive definite, then `A` and `S - A` are not both positive definite. -/
private theorem coneDensity_mul_coneDensity_sub_eq_zero (a b : ℝ)
    {S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hS : ¬(S : Matrix (Fin m) (Fin m) 𝕜).PosDef)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    coneDensity a A * coneDensity b (S - A) = 0 := by
  by_cases hA : (A : Matrix (Fin m) (Fin m) 𝕜).PosDef
  · have hSA : ¬(S - A : Matrix (Fin m) (Fin m) 𝕜).PosDef := fun h ↦ hS (by simpa using hA.add h)
    simp [coneDensity, hSA]
  · simp [coneDensity, hA]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

variable (𝕜 m) in
/-- The measure `(det U) ^ (a - h) * (det (1 - U)) ^ (b - h) dU` on the self-adjoint matrices with
`0 < U < 1`, where `h = dimDivRank 𝕜 m` and `dU = coordVolume 𝕜 m`: an unnormalized matrix Beta
law. -/
def detBetaMeasure (a b : ℝ) : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :=
  ((coordVolume 𝕜 m).restrict {U | (U : Matrix (Fin m) (Fin m) 𝕜).PosDef ∧
    (1 - U : Matrix (Fin m) (Fin m) 𝕜).PosDef}).withDensity fun U ↦
      ENNReal.ofReal (RCLike.re (U : Matrix (Fin m) (Fin m) 𝕜).det ^ (a - dimDivRank 𝕜 m) *
        RCLike.re (1 - U : Matrix (Fin m) (Fin m) 𝕜).det ^ (b - dimDivRank 𝕜 m))

/-- The defining formula of `detBetaMeasure`. -/
theorem detBetaMeasure_def (a b : ℝ) :
    detBetaMeasure 𝕜 m a b =
      ((coordVolume 𝕜 m).restrict {U | (U : Matrix (Fin m) (Fin m) 𝕜).PosDef ∧
        (1 - U : Matrix (Fin m) (Fin m) 𝕜).PosDef}).withDensity fun U ↦
          ENNReal.ofReal (RCLike.re (U : Matrix (Fin m) (Fin m) 𝕜).det ^ (a - dimDivRank 𝕜 m) *
            RCLike.re (1 - U : Matrix (Fin m) (Fin m) 𝕜).det ^ (b - dimDivRank 𝕜 m)) :=
  (rfl)

/-- The measure `detBetaMeasure 𝕜 m a b` is σ-finite. -/
instance sigmaFinite_detBetaMeasure (a b : ℝ) : SigmaFinite (detBetaMeasure 𝕜 m a b) := by
  rw [detBetaMeasure_def]
  infer_instance

@[fun_prop]
private theorem measurable_coneDensity (a : ℝ) :
    Measurable (coneDensity a : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :=
  Measurable.ite measurableSet_setOf_posDef_selfAdjoint (by fun_prop) measurable_const

@[fun_prop]
private theorem measurable_expTrace (θ : ℝ) :
    Measurable (expTrace θ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :=
  Measurable.ennreal_ofReal <| Continuous.measurable <| by fun_prop

private theorem lintegral_detExpMeasure (a θ : ℝ)
    {f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ A, f A ∂detExpMeasure 𝕜 m a θ =
      ∫⁻ A, coneDensity a A * expTrace θ A * f A ∂coordVolume 𝕜 m := by
  have hmul (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
      {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
        (A : Matrix (Fin m) (Fin m) 𝕜).PosDef}.indicator (fun A ↦
          ENNReal.ofReal (RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).det ^ (a - dimDivRank 𝕜 m) *
            Real.exp (-(θ * RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).trace)))) A =
        coneDensity a A * expTrace θ A := by
    by_cases hA : (A : Matrix (Fin m) (Fin m) 𝕜).PosDef
    · simp [coneDensity, expTrace, hA,
        ENNReal.ofReal_mul (Real.rpow_nonneg hA.posSemidef.re_det_nonneg _)]
    · simp [coneDensity, hA]
  rw [detExpMeasure_eq_withDensity_coordVolume,
    ← withDensity_indicator measurableSet_setOf_posDef_selfAdjoint, funext hmul,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  simp only [Pi.mul_apply]

private theorem lintegral_detBetaMeasure (a b : ℝ)
    {f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ U, f U ∂detBetaMeasure 𝕜 m a b =
      ∫⁻ U, coneDensity a U * coneDensity b (oneCoe - U) * f U
        ∂coordVolume 𝕜 m := by
  rw [detBetaMeasure_def, ← withDensity_indicator
    measurableSet_setOf_posDef_and_one_sub_selfAdjoint, lintegral_withDensity_eq_lintegral_mul _
      (Measurable.indicator (by fun_prop) measurableSet_setOf_posDef_and_one_sub_selfAdjoint) hf]
  refine lintegral_congr fun U ↦ ?_
  rw [Pi.mul_apply]
  congr 1
  by_cases hU : (U : Matrix (Fin m) (Fin m) 𝕜).PosDef
  · by_cases hU' : (1 - U : Matrix (Fin m) (Fin m) 𝕜).PosDef
    · simp [coneDensity, coe_oneCoe, hU, hU',
        ENNReal.ofReal_mul (Real.rpow_nonneg hU.posSemidef.re_det_nonneg _)]
    · simp [coneDensity, coe_oneCoe, hU']
  · simp [coneDensity, hU]

/-- For a fixed value `S` of the sum, the substitution `A = S ^ (1/2) * U * S ^ (1/2)` turns the
ratio into `U`. -/
private theorem lintegral_ratio_mul_eq (a b θ : ℝ)
    (S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))
    (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :
    ∫⁻ A, coneDensity a A * expTrace θ A * (coneDensity b (S - A) * expTrace θ (S - A) *
        f (betaRatio A (S - A))) ∂coordVolume 𝕜 m =
      ∫⁻ U, coneDensity a U * coneDensity b (oneCoe - U) *
        (coneDensity (a + b) S * expTrace θ S * f U) ∂coordVolume 𝕜 m := by
  by_cases hS : (S : Matrix (Fin m) (Fin m) 𝕜).PosDef
  · set C := CFC.sqrt (S : Matrix (Fin m) (Fin m) 𝕜)
    have hCdet : C.det ≠ 0 := hS.isUnit_det_sqrt.ne_zero
    have hr : 0 < ‖C.det‖ ^ 2 := by positivity
    have hone : Matrix.selfAdjointConjugate ℝ C oneCoe = S := Subtype.ext <| by
      rw [Matrix.coe_selfAdjointConjugate_apply, coe_oneCoe, Matrix.mul_one,
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.eq,
        CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg]
    set h : ℝ := dimDivRank 𝕜 m with hh
    -- The Jacobian `(det S) ^ h` of the congruence by `C`.
    have hjac (g : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :
        ∫⁻ A, g A ∂coordVolume 𝕜 m = ENNReal.ofReal ((‖C.det‖ ^ 2) ^ h) *
          ∫⁻ U, g (Matrix.selfAdjointConjugate ℝ C U) ∂coordVolume 𝕜 m := by
      rw [lintegral_comp_selfAdjointConjugate_coordVolume hCdet, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
        (norm_nonneg _), Nat.cast_ofNat, ← Real.rpow_add (norm_pos_iff.2 hCdet), add_neg_cancel,
        Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    have hexp : ENNReal.ofReal ((‖C.det‖ ^ 2) ^ h) * ENNReal.ofReal ((‖C.det‖ ^ 2) ^ (a - h)) *
        ENNReal.ofReal ((‖C.det‖ ^ 2) ^ (b - h)) = coneDensity (a + b) S := by
      have h1 : coneDensity (a + b) (oneCoe : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) =
          1 := by simp [coneDensity, coe_oneCoe, Matrix.PosDef.one]
      rw [← hone, coneDensity_selfAdjointConjugate hCdet, h1, mul_one, ← hh,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add hr, ← Real.rpow_add hr]
      ring_nf
    rw [hjac, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun U ↦ ?_
    have hsub : S - Matrix.selfAdjointConjugate ℝ C U =
        Matrix.selfAdjointConjugate ℝ C (oneCoe - U) := by rw [map_sub, hone]
    rw [hS.betaRatio_selfAdjointConjugate_sqrt,
      ← expTrace_mul_expTrace_sub θ (Matrix.selfAdjointConjugate ℝ C U) S, ← hexp, hsub,
      coneDensity_selfAdjointConjugate hCdet, coneDensity_selfAdjointConjugate hCdet]
    ring
  · refine lintegral_congr fun A ↦ ?_
    rw [coneDensity.eq_def (a + b), ite_eq_right hS, zero_mul, zero_mul, mul_zero, mul_mul_mul_comm,
      ← mul_assoc (coneDensity a A), coneDensity_mul_coneDensity_sub_eq_zero a b hS, zero_mul,
      zero_mul]

/-- **The ratio and the sum.** Under the change of variables from two positive definite matrices
`(A, B)` to their ratio `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` and their sum `A + B`, the product
of the measures `(det A) ^ a * exp (-θ tr A) d_* A` and `(det B) ^ b * exp (-θ tr B) d_* B` becomes
the product of the unnormalized matrix Beta law `detBetaMeasure 𝕜 m a b` and of
`(det S) ^ (a + b) * exp (-θ tr S) d_* S`. -/
theorem map_betaRatio_add_prod_detExpMeasure (a b θ : ℝ) :
    ((detExpMeasure 𝕜 m a θ).prod (detExpMeasure 𝕜 m b θ)).map
        (fun p ↦ (betaRatio p.1 p.2, p.1 + p.2)) =
      (detBetaMeasure 𝕜 m a b).prod (detExpMeasure 𝕜 m (a + b) θ) := by
  have hφ : Measurable fun p : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ×
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦ (betaRatio p.1 p.2, p.1 + p.2) := by
    fun_prop
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  have hF' : Measurable fun p : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ×
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦ F (betaRatio p.1 p.2, p.1 + p.2) :=
    hF.comp hφ
  rw [lintegral_map hF hφ, lintegral_prod _ hF'.aemeasurable, lintegral_prod _ hF.aemeasurable,
    lintegral_detExpMeasure _ _ hF'.lintegral_prod_right', lintegral_detBetaMeasure _ _
    hF.lintegral_prod_right']
  calc
    _ = ∫⁻ A, ∫⁻ S, coneDensity a A * expTrace θ A * (coneDensity b (S - A) * expTrace θ (S - A) *
          F (betaRatio A (S - A), S)) ∂coordVolume 𝕜 m ∂coordVolume 𝕜 m := by
        refine lintegral_congr fun A ↦ ?_
        rw [lintegral_detExpMeasure b θ (f := fun B ↦ F (betaRatio A B, A + B)) (by fun_prop),
          ← lintegral_const_mul _ (by fun_prop)]
        have h := lintegral_sub_right_eq_self (μ := coordVolume 𝕜 m) (fun B ↦
          coneDensity a A * expTrace θ A * (coneDensity b B * expTrace θ B *
            F (betaRatio A B, A + B))) A
        simpa only [add_sub_cancel] using h.symm
    _ = ∫⁻ S, ∫⁻ A, coneDensity a A * expTrace θ A * (coneDensity b (S - A) * expTrace θ (S - A) *
          F (betaRatio A (S - A), S)) ∂coordVolume 𝕜 m ∂coordVolume 𝕜 m := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        fun_prop
    _ = ∫⁻ S, ∫⁻ U, coneDensity a U * coneDensity b (oneCoe - U) *
          (coneDensity (a + b) S * expTrace θ S * F (U, S)) ∂coordVolume 𝕜 m ∂coordVolume 𝕜 m :=
        lintegral_congr fun S ↦ lintegral_ratio_mul_eq a b θ S fun U ↦ F (U, S)
    _ = ∫⁻ U, ∫⁻ S, coneDensity a U * coneDensity b (oneCoe - U) *
          (coneDensity (a + b) S * expTrace θ S * F (U, S)) ∂coordVolume 𝕜 m ∂coordVolume 𝕜 m := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        fun_prop
    _ = _ := by
        refine lintegral_congr fun U ↦ ?_
        rw [lintegral_const_mul _ (by fun_prop), lintegral_detExpMeasure _ _ (by fun_prop)]

end TauCeti.SelfAdjointMatrix
