/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
public import TauCeti.Analysis.InnerProductSpace.Modular.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.ExpGroup

/-!
# Borel phase of a regularized unitary group

For every bounded normal operator `P`, multiplying the Borel calculus of the phase
by `P * (1 - P)` gives the continuous calculus of the regularized multiplier,
regardless of the phase values at zero and one. If `P * (1 - P)` has dense range,
this identity determines the operator given by the Borel calculus uniquely.
-/

open TauCeti TauCeti.Modular TauCeti.BoundedBorelFunction

namespace ContinuousLinearMap

section Phase

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The oscillatory phase on the spectrum. The totalized real logarithm and
division conventions give the value one at both exceptional endpoints. -/
public noncomputable def borelPhase (P : H →L[ℂ] H) (t : ℝ) :
    BoundedBorelFunction (spectrum ℂ P) :=
  compStarAlgHom' (fun z : spectrum ℂ P => Real.log ‖(1 - (z : ℂ)) / (z : ℂ)‖)
    (by fun_prop) (expSymbol t)

/-- Evaluate the Borel phase at a point of the spectrum. -/
@[simp] public theorem borelPhase_apply (P : H →L[ℂ] H) (t : ℝ) (z : spectrum ℂ P) :
    borelPhase P t z = Complex.exp
      (((t * Real.log ‖(1 - (z : ℂ)) / (z : ℂ)‖ : ℝ) : ℂ) * Complex.I) := by
  rw [borelPhase, compStarAlgHom'_apply, expSymbol_apply, Complex.ofReal_mul, mul_comm]

/-- At time zero the Borel phase is the constant one. -/
@[simp] public theorem borelPhase_zero (P : H →L[ℂ] H) : P.borelPhase 0 = 1 := by
  simp only [borelPhase, expSymbol_zero, map_one]

/-- Addition of times corresponds to multiplication of the Borel phases. -/
public theorem borelPhase_add (P : H →L[ℂ] H) (s t : ℝ) :
    P.borelPhase (s + t) = P.borelPhase s * P.borelPhase t := by
  simp only [borelPhase, expSymbol_add, map_mul]

/-- Taking the adjoint of the Borel phase reverses time. -/
@[simp] public theorem star_borelPhase (P : H →L[ℂ] H) (t : ℝ) :
    star (P.borelPhase t) = P.borelPhase (-t) := by
  simp only [borelPhase, ← map_star, star_expSymbol]

end Phase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On an eigenvector of a normal operator the phase acts by the scalar
`exp (it log |(1 - z) / z|)`, including the totalized values at zero and one. -/
public theorem borelCalculus_borelPhase_apply_of_apply_eq_smul (P : H →L[ℂ] H) [IsStarNormal P]
    {x : H} {z : ℂ} (hx : P x = z • x) (t : ℝ) :
    P.borelCalculus (P.borelPhase t) x =
      Complex.exp (((t * Real.log ‖(1 - z) / z‖ : ℝ) : ℂ) * Complex.I) • x := by
  apply P.borelCalculus_apply_of_apply_eq_smul hx
  intro w hw
  rw [borelPhase_apply, hw]

/-- The modular phase fixes the half-eigenspace of a normal operator pointwise. -/
public theorem borelCalculus_borelPhase_apply_eq_self_of_eq_sub (P : H →L[ℂ] H) [IsStarNormal P]
    {Ω : H} (h : P Ω = Ω - P Ω) (t : ℝ) :
    P.borelCalculus (P.borelPhase t) Ω = Ω := by
  have half : P Ω = (2 : ℂ)⁻¹ • Ω := by
    rw [eq_inv_smul_iff₀ (by norm_num : (2 : ℂ) ≠ 0), two_smul]
    exact eq_sub_iff_add_eq.mp h
  rw [P.borelCalculus_borelPhase_apply_of_apply_eq_smul half]
  norm_num

/-- Multiplying by the regularizer removes endpoint values, even without dense range. -/
public theorem borelCalculus_mul_regularizer (P : H →L[ℂ] H) [IsStarNormal P]
    (t : ℝ) (f : BoundedBorelFunction (spectrum ℂ P))
    (hf : ∀ z : spectrum ℂ P, (z : ℂ) ≠ 0 → (z : ℂ) ≠ 1 → f z = P.borelPhase t z) :
    let : CStarAlgebra (H →L[ℂ] H) := CStarAlgebra.mk
    P.borelCalculus f * (P * (1 - P)) = cfc (regularizedMultiplier t) P := by
  intro inst
  have hc : ContinuousOn (regularizedMultiplier t) (spectrum ℂ P) :=
    (continuous_regularizedMultiplier.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hprod : f * (P.spectrumId * (1 - P.spectrumId)) =
      BoundedBorelFunction.ofContinuousMap
        ⟨(spectrum ℂ P).domRestrict (regularizedMultiplier t), hc.domRestrict⟩ := by
    refine BoundedBorelFunction.ext fun z => ?_
    simp only [FunLike.coe_mul, FunLike.coe_sub, FunLike.coe_one, Pi.mul_apply, Pi.sub_apply,
      Pi.one_apply, BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.coe_mk,
      Set.domRestrict_apply]
    rw [P.spectrumId_apply, regularizedMultiplier_apply]
    by_cases hz : (z : ℂ) = 0
    · simp [hz]
    by_cases hz' : (z : ℂ) = 1
    · simp [hz']
    rw [hf z hz hz', borelPhase_apply, mul_comm]
  have h := congrArg P.borelCalculus hprod
  rw [map_mul, map_mul, map_sub, map_one, P.borelCalculus_spectrumId,
    P.borelCalculus_ofContinuousMap_domRestrict (regularizedMultiplier t) hc] at h
  exact h

/-- On a dense regularized range the multiplier determines the operator uniquely.
The representing symbol may take arbitrary values at zero and one. -/
public theorem eq_borelCalculus_of_regularized (P : H →L[ℂ] H) [IsStarNormal P]
    (hdense : DenseRange (fun v : H => P (v - P v))) (U : H →L[ℂ] H) (t : ℝ)
    (hg : let : CStarAlgebra (H →L[ℂ] H) := CStarAlgebra.mk
          ∀ v, U (P (v - P v)) = cfc (regularizedMultiplier t) P v)
    (f : BoundedBorelFunction (spectrum ℂ P))
    (hf : ∀ z : spectrum ℂ P, (z : ℂ) ≠ 0 → (z : ℂ) ≠ 1 → f z = borelPhase P t z) :
    U = P.borelCalculus f := by
  let _ : CStarAlgebra (H →L[ℂ] H) := CStarAlgebra.mk
  have hreg := P.borelCalculus_mul_regularizer t f hf
  refine DFunLike.coe_injective (hdense.equalizer U.continuous (P.borelCalculus f).continuous
    (funext fun x => ?_))
  simp only [Function.comp_apply, hg, ← hreg, mul_apply_eq_comp, sub_apply, one_apply_eq_self]

end ContinuousLinearMap
