/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Gram
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Congruence

/-!
# The ratio of two positive definite matrices

For two positive definite matrices `A` and `B` over `ℝ` or `ℂ`, the ratio
`U = (A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` satisfies `0 < U < 1`, and `(A, B)` is determined by
`U` and the sum `S = A + B`. This file computes the image of a product of two matrix Gamma laws
under the change of variables `(A, B) ↦ (U, S)`. The image is a product again, of the measure
`(det U) ^ (a - h) * (det (1 - U)) ^ (b - h) dU` on `0 < U < 1` with a matrix Gamma law, where
`h = TauCeti.SelfAdjointMatrix.dimDivRank 𝕜 m`; the measures are not normalized.

The proof substitutes `S = A + B` for `B`, exchanges the two integrals, and for fixed `S` uses the
Jacobian of the congruence `U ↦ S ^ (1/2) * U * S ^ (1/2)`.

## Main definitions

* `TauCeti.SelfAdjointMatrix.betaRatio`: the ratio `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)`.
* `TauCeti.SelfAdjointMatrix.detBetaMeasure`: the unnormalized matrix Beta law on `0 < U < 1`.

## Main results

* `TauCeti.SelfAdjointMatrix.posDef_betaRatio`, `TauCeti.SelfAdjointMatrix.one_sub_coe_betaRatio`:
  for positive definite `A` and `B` the ratio `U` is positive definite, and `1 - U` is the ratio of
  `B` and `A`.
* `TauCeti.SelfAdjointMatrix.measurable_betaRatio`: the ratio is jointly measurable.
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
open scoped ENNReal ComplexOrder Matrix MatrixOrder TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-! ### The ratio -/

/-- The **ratio** `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` of two self-adjoint matrices, as a
self-adjoint matrix. The inverse square root is Lean's totalized one, which is `0` when `A + B` is
not positive definite. -/
def betaRatio (A B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) :=
  Matrix.selfAdjointConjugate ℝ (CFC.sqrt ((A + B : selfAdjoint.submodule ℝ _) :
    Matrix (Fin m) (Fin m) 𝕜))⁻¹ A

/-- The defining formula of `betaRatio`, as a congruence. -/
theorem betaRatio_def (A B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    betaRatio A B = Matrix.selfAdjointConjugate ℝ (CFC.sqrt ((A + B : selfAdjoint.submodule ℝ _) :
      Matrix (Fin m) (Fin m) 𝕜))⁻¹ A :=
  (rfl)

/-- The underlying matrix of `betaRatio A B` is `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)`. -/
@[simp]
theorem coe_betaRatio (A B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    (betaRatio A B : Matrix (Fin m) (Fin m) 𝕜) =
      (CFC.sqrt (A + B : Matrix (Fin m) (Fin m) 𝕜))⁻¹ * A *
        (CFC.sqrt (A + B : Matrix (Fin m) (Fin m) 𝕜))⁻¹ := by
  rw [betaRatio_def, Matrix.coe_selfAdjointConjugate_apply, (Matrix.isHermitian_inv_sqrt _).eq,
    Submodule.coe_add]

/-- The ratio of two positive definite matrices is positive definite. -/
theorem posDef_betaRatio {A B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hA : (A : Matrix (Fin m) (Fin m) 𝕜).PosDef) (hB : (B : Matrix (Fin m) (Fin m) 𝕜).PosDef) :
    (betaRatio A B : Matrix (Fin m) (Fin m) 𝕜).PosDef := by
  rw [coe_betaRatio]
  exact (hA.add hB).posDef_inv_sqrt_mul_mul_inv_sqrt hA

/-- Exchanging the two matrices replaces the ratio `U` by `1 - U`. With `posDef_betaRatio` this
gives `U < 1` for positive definite `A` and `B`. -/
theorem one_sub_coe_betaRatio {A B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hAB : (A + B : Matrix (Fin m) (Fin m) 𝕜).PosDef) :
    (1 - betaRatio A B : Matrix (Fin m) (Fin m) 𝕜) = betaRatio B A := by
  rw [coe_betaRatio, coe_betaRatio, add_comm (B : Matrix (Fin m) (Fin m) 𝕜), sub_eq_iff_eq_add',
    ← Matrix.add_mul, ← Matrix.mul_add]
  exact ((hAB.inv_sqrt_mul_mul_inv_sqrt_eq_one_iff _).2 rfl).symm

section Measure

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- The inverse square root is measurable: it is continuous on the open cone of positive definite
matrices and vanishes off it. -/
private theorem measurable_inv_sqrt :
    Measurable fun S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      (CFC.sqrt (S : Matrix (Fin m) (Fin m) 𝕜))⁻¹ := by
  classical
  have h : (fun S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      (CFC.sqrt (S : Matrix (Fin m) (Fin m) 𝕜))⁻¹) =
      {S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
        (S : Matrix (Fin m) (Fin m) 𝕜).PosDef}.piecewise
        (fun S ↦ (CFC.sqrt (S : Matrix (Fin m) (Fin m) 𝕜))⁻¹) fun _ ↦ 0 := by
    funext S
    by_cases hS : (S : Matrix (Fin m) (Fin m) 𝕜).PosDef
    · rw [piecewise_eq_of_mem _ _ _ (by exact hS)]
    · rw [piecewise_eq_of_notMem _ _ _ (by exact hS), Matrix.inv_sqrt_eq_zero_of_not_posDef hS]
  rw [h]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const measurableSet_setOf_posDef
  exact Matrix.continuousOn_inv_sqrt_posDef.comp continuous_subtypeVal.continuousOn fun S hS ↦ hS

/-- The ratio is jointly measurable. -/
@[fun_prop]
theorem measurable_betaRatio :
    Measurable fun p : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ×
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦ betaRatio p.1 p.2 :=
  Matrix.continuous_selfAdjointConjugate_apply.measurable.comp
    ((measurable_inv_sqrt.comp (measurable_fst.add measurable_snd)).prodMk measurable_fst)

/-! ### The unnormalized matrix Beta law -/

/-- The self-adjoint matrices `U` with `0 < U < 1` form a measurable set. -/
theorem measurableSet_setOf_posDef_and_one_sub :
    MeasurableSet {U : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
      (U : Matrix (Fin m) (Fin m) 𝕜).PosDef ∧ (1 - U : Matrix (Fin m) (Fin m) 𝕜).PosDef} := by
  have hsub : Measurable fun U : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      (⟨1, selfAdjoint.mem_iff.2 (star_one _)⟩ :
        selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) - U :=
    measurable_const.sub measurable_id
  exact measurableSet_setOf_posDef.inter (measurableSet_setOf_posDef.preimage hsub)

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

/-- The identity matrix, as a self-adjoint matrix. -/
private def oneCoe : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) :=
  ⟨1, selfAdjoint.mem_iff.2 (star_one _)⟩

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private theorem coe_oneCoe :
    ((oneCoe : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : Matrix (Fin m) (Fin m) 𝕜) =
      1 := rfl

/-- The density of the power `(det A) ^ a d_* A` with respect to the coordinate measure. -/
private def coneDensity (a : ℝ) (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℝ≥0∞ :=
  {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
    (A : Matrix (Fin m) (Fin m) 𝕜).PosDef}.indicator
    (fun A ↦ ENNReal.ofReal (RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).det ^
      (a - dimDivRank 𝕜 m))) A

private theorem measurable_re_det :
    Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).det :=
  (RCLike.continuous_re.comp continuous_subtypeVal.matrix_det).measurable

@[fun_prop]
private theorem measurable_coneDensity (a : ℝ) :
    Measurable (coneDensity a : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :=
  (measurable_re_det.pow_const _).ennreal_ofReal.indicator measurableSet_setOf_posDef

/-- The exponential factor `exp (-θ tr A)`. -/
private def expTrace (θ : ℝ) (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(θ * RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).trace)))

@[fun_prop]
private theorem measurable_expTrace (θ : ℝ) :
    Measurable (expTrace θ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :=
  Measurable.ennreal_ofReal <| Continuous.measurable <| by fun_prop

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private theorem expTrace_mul_expTrace_sub (θ : ℝ)
    (A S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    expTrace θ A * expTrace θ (S - A) = expTrace θ S := by
  rw [expTrace, expTrace, expTrace, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    Submodule.coe_sub, Matrix.trace_sub, map_sub]
  ring_nf

private theorem lintegral_detExpMeasure (a θ : ℝ)
    {f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ A, f A ∂detExpMeasure 𝕜 m a θ =
      ∫⁻ A, coneDensity a A * expTrace θ A * f A ∂coordVolume 𝕜 m := by
  have hmeas : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      coneDensity a A * expTrace θ A := by fun_prop
  have hmul (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
      {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
        (A : Matrix (Fin m) (Fin m) 𝕜).PosDef}.indicator (fun A ↦
          ENNReal.ofReal (RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).det ^ (a - dimDivRank 𝕜 m) *
            Real.exp (-(θ * RCLike.re (A : Matrix (Fin m) (Fin m) 𝕜).trace)))) A =
        coneDensity a A * expTrace θ A := by
    by_cases hA : (A : Matrix (Fin m) (Fin m) 𝕜).PosDef
    · rw [indicator_of_mem (by exact hA), coneDensity, indicator_of_mem (by exact hA), expTrace,
        ENNReal.ofReal_mul (Real.rpow_nonneg hA.posSemidef.re_det_nonneg _)]
    · rw [indicator_of_notMem (by exact hA), coneDensity, indicator_of_notMem (by exact hA),
        zero_mul]
  rw [detExpMeasure_eq_withDensity_coordVolume, ← withDensity_indicator measurableSet_setOf_posDef,
    funext hmul, lintegral_withDensity_eq_lintegral_mul _ hmeas hf]
  simp only [Pi.mul_apply]

private theorem lintegral_detBetaMeasure (a b : ℝ)
    {f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ U, f U ∂detBetaMeasure 𝕜 m a b =
      ∫⁻ U, coneDensity a U * coneDensity b (oneCoe - U) * f U
        ∂coordVolume 𝕜 m := by
  have hsub : Measurable fun U : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      oneCoe - U :=
    measurable_const.sub measurable_id
  rw [detBetaMeasure_def, ← withDensity_indicator
    measurableSet_setOf_posDef_and_one_sub, lintegral_withDensity_eq_lintegral_mul _ ?_ hf]
  · refine lintegral_congr fun U ↦ ?_
    rw [Pi.mul_apply]
    congr 1
    by_cases hU : (U : Matrix (Fin m) (Fin m) 𝕜).PosDef
    · by_cases hU' : (1 - U : Matrix (Fin m) (Fin m) 𝕜).PosDef
      · rw [indicator_of_mem (by exact ⟨hU, hU'⟩), coneDensity, indicator_of_mem (by exact hU),
          coneDensity, indicator_of_mem (by exact hU'),
          ENNReal.ofReal_mul (Real.rpow_nonneg hU.posSemidef.re_det_nonneg _)]
        rfl
      · rw [indicator_of_notMem (by exact fun h ↦ hU' h.2), coneDensity, coneDensity,
          indicator_of_notMem (s := {A | _}) (a := _ - U) (by exact hU'), mul_zero]
    · rw [indicator_of_notMem (by exact fun h ↦ hU h.1), coneDensity,
        indicator_of_notMem (by exact hU), zero_mul]
  · exact ((measurable_re_det.pow_const _).mul
      ((measurable_re_det.comp hsub).pow_const _)).ennreal_ofReal.indicator
        measurableSet_setOf_posDef_and_one_sub

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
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
  · rw [coneDensity, coneDensity, indicator_of_mem (by exact hiff.2 hU),
      indicator_of_mem (by exact hU), ← ENNReal.ofReal_mul (by positivity),
      Matrix.re_det_coe_selfAdjointConjugate_apply,
      Real.mul_rpow (sq_nonneg _) hU.posSemidef.re_det_nonneg]
  · rw [coneDensity, coneDensity, indicator_of_notMem (by exact mt hiff.1 hU),
      indicator_of_notMem (by exact hU), mul_zero]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- If the sum `S` is positive definite, the ratio of `S ^ (1/2) * U * S ^ (1/2)` to `S` is `U`. -/
private theorem betaRatio_selfAdjointConjugate_sqrt
    {S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hS : (S : Matrix (Fin m) (Fin m) 𝕜).PosDef)
    (U : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    betaRatio (Matrix.selfAdjointConjugate ℝ (CFC.sqrt (S : Matrix (Fin m) (Fin m) 𝕜)) U)
      (S - Matrix.selfAdjointConjugate ℝ (CFC.sqrt (S : Matrix (Fin m) (Fin m) 𝕜)) U) = U := by
  refine Subtype.ext ?_
  rw [betaRatio_def, add_sub_cancel, Matrix.coe_selfAdjointConjugate_apply,
    Matrix.coe_selfAdjointConjugate_apply, Matrix.conjTranspose_nonsing_inv,
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.eq, Matrix.mul_assoc (CFC.sqrt _),
    Matrix.nonsing_inv_mul_cancel_left _ _ hS.isUnit_det_sqrt,
    Matrix.mul_nonsing_inv_cancel_right _ _ hS.isUnit_det_sqrt]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- If `S` is not positive definite, then `A` and `S - A` are not both positive definite. -/
private theorem coneDensity_mul_coneDensity_sub_eq_zero (a b : ℝ)
    {S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hS : ¬(S : Matrix (Fin m) (Fin m) 𝕜).PosDef)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    coneDensity a A * coneDensity b (S - A) = 0 := by
  by_cases hA : (A : Matrix (Fin m) (Fin m) 𝕜).PosDef
  · have hSA : ¬((S - A : selfAdjoint.submodule ℝ _) : Matrix (Fin m) (Fin m) 𝕜).PosDef :=
      fun h ↦ hS (by simpa using hA.add h)
    rw [coneDensity, coneDensity, indicator_of_notMem (a := S - A) (by exact hSA), mul_zero]
  · rw [coneDensity, indicator_of_notMem (by exact hA), zero_mul]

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
          1 := by
        rw [coneDensity, indicator_of_mem (by exact Matrix.PosDef.one), coe_oneCoe,
          Matrix.det_one, RCLike.one_re, Real.one_rpow, ENNReal.ofReal_one]
      rw [← hone, coneDensity_selfAdjointConjugate hCdet, h1, mul_one, ← hh,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add hr, ← Real.rpow_add hr]
      ring_nf
    rw [hjac, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun U ↦ ?_
    have hsub : S - Matrix.selfAdjointConjugate ℝ C U =
        Matrix.selfAdjointConjugate ℝ C (oneCoe - U) := by rw [map_sub, hone]
    rw [betaRatio_selfAdjointConjugate_sqrt hS,
      ← expTrace_mul_expTrace_sub θ (Matrix.selfAdjointConjugate ℝ C U) S, ← hexp, hsub,
      coneDensity_selfAdjointConjugate hCdet, coneDensity_selfAdjointConjugate hCdet]
    ring
  · refine lintegral_congr fun A ↦ ?_
    have hS' : coneDensity (a + b) S = 0 := indicator_of_notMem (by exact hS) _
    rw [hS', zero_mul, zero_mul, mul_zero, mul_mul_mul_comm, ← mul_assoc (coneDensity a A),
      coneDensity_mul_coneDensity_sub_eq_zero a b hS, zero_mul, zero_mul]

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
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦ (betaRatio p.1 p.2, p.1 + p.2) :=
    measurable_betaRatio.prodMk (measurable_fst.add measurable_snd)
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  have hF' : Measurable fun p : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ×
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦ F (betaRatio p.1 p.2, p.1 + p.2) :=
    hF.comp hφ
  have hsub : Measurable fun p : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ×
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦ p.2 - p.1 :=
    measurable_snd.sub measurable_fst
  rw [lintegral_map hF hφ, lintegral_prod _ hF'.aemeasurable, lintegral_prod _ hF.aemeasurable,
    lintegral_detExpMeasure _ _ hF'.lintegral_prod_right', lintegral_detBetaMeasure _ _
    hF.lintegral_prod_right']
  calc
    _ = ∫⁻ A, ∫⁻ S, coneDensity a A * expTrace θ A * (coneDensity b (S - A) * expTrace θ (S - A) *
          F (betaRatio A (S - A), S)) ∂coordVolume 𝕜 m ∂coordVolume 𝕜 m := by
        refine lintegral_congr fun A ↦ ?_
        have hFA : Measurable fun B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
            F (betaRatio A B, A + B) :=
          hF.comp ((measurable_betaRatio.comp measurable_prodMk_left).prodMk
            (measurable_const_add A))
        rw [lintegral_detExpMeasure _ _ hFA, ← lintegral_const_mul _ (by fun_prop)]
        have h := lintegral_sub_right_eq_self (μ := coordVolume 𝕜 m) (fun B ↦
          coneDensity a A * expTrace θ A * (coneDensity b B * expTrace θ B *
            F (betaRatio A B, A + B))) A
        simpa only [add_sub_cancel] using h.symm
    _ = ∫⁻ S, ∫⁻ A, coneDensity a A * expTrace θ A * (coneDensity b (S - A) * expTrace θ (S - A) *
          F (betaRatio A (S - A), S)) ∂coordVolume 𝕜 m ∂coordVolume 𝕜 m := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (((measurable_coneDensity a).comp measurable_fst).mul
          ((measurable_expTrace θ).comp measurable_fst)).mul
            ((((measurable_coneDensity b).comp hsub).mul ((measurable_expTrace θ).comp hsub)).mul
              (hF.comp ((measurable_betaRatio.comp (measurable_fst.prodMk hsub)).prodMk
                measurable_snd)))
    _ = ∫⁻ S, ∫⁻ U, coneDensity a U * coneDensity b (oneCoe - U) *
          (coneDensity (a + b) S * expTrace θ S * F (U, S)) ∂coordVolume 𝕜 m ∂coordVolume 𝕜 m :=
        lintegral_congr fun S ↦ lintegral_ratio_mul_eq a b θ S fun U ↦ F (U, S)
    _ = ∫⁻ U, ∫⁻ S, coneDensity a U * coneDensity b (oneCoe - U) *
          (coneDensity (a + b) S * expTrace θ S * F (U, S)) ∂coordVolume 𝕜 m ∂coordVolume 𝕜 m := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (((measurable_coneDensity a).comp measurable_snd).mul ((measurable_coneDensity b).comp
          (measurable_const.sub measurable_snd))).mul
            ((((measurable_coneDensity (a + b)).comp measurable_fst).mul
              ((measurable_expTrace θ).comp measurable_fst)).mul (hF.comp measurable_swap))
    _ = _ := by
        refine lintegral_congr fun U ↦ ?_
        have hFU : Measurable fun S : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
            F (U, S) :=
          hF.comp (measurable_prodMk_left (x := U))
        rw [lintegral_const_mul _ (by fun_prop), lintegral_detExpMeasure _ _ hFU]

end Measure

end TauCeti.SelfAdjointMatrix
