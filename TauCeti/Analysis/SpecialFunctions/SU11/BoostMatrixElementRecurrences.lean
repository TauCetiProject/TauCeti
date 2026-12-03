/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Derivatives, ladder relations and recurrences of `𝔓^τ_{mn}(cosh t)`

For `τ ∈ ℂ`, real `n` and `m = n + k` with `k ∈ ℤ`, the matrix elements
`𝔓^τ_{mn}(cosh t) = TauCeti.SU11.boostMatrixElement τ m n t` of the boosts of `SU(1,1)` satisfy
the differential and difference relations of Vilenkin and Klimyk [VK, §6.7.2 (5), (8)–(13),
pp. 335–336].

## Main results

* `TauCeti.SU11.hasDerivAt_boostMatrixElement_right`: the derivative in the rapidity,
  `d/dt 𝔓^τ_{mn} = ½(τ + n) 𝔓^τ_{m,n-1} + ½(τ - n) 𝔓^τ_{m,n+1}`.
* `TauCeti.SU11.hasDerivAt_boostMatrixElement_left`: the same derivative through the first index,
  `d/dt 𝔓^τ_{mn} = ½(τ - m + 1) 𝔓^τ_{m-1,n} + ½(τ + m + 1) 𝔓^τ_{m+1,n}`.
* `TauCeti.SU11.boostMatrixElement_recurrence_right`,
  `TauCeti.SU11.boostMatrixElement_recurrence_left`: the three-term recurrences in the second and
  in the first index, for `t ≠ 0`.
* `TauCeti.SU11.boostMatrixElement_ladder_lower`, `TauCeti.SU11.boostMatrixElement_ladder_raise`:
  the lowering and raising relations
  `d/dt 𝔓^τ_{mn} ± (n cosh t - m)/sinh t · 𝔓^τ_{mn} = (τ ± n) 𝔓^τ_{m,n∓1}`, for `t ≠ 0`.

## Implementation notes

The relations are proved from the circle integral directly. Differentiating the integrand
`A_t(θ)^{τ+n} A_t(-θ)^{τ-n} e^{ikθ}` in `t` multiplies it by `A_t(-θ) e^{iθ}/A_t(θ)` and by
`A_t(θ) e^{-iθ}/A_t(-θ)`, which are the integrands with `n` lowered and raised by one; this gives
the derivative through the second index, by differentiation under the integral sign. The
derivative of the integrand in the angle `θ` integrates to zero over a period, and expresses
the angular weight of the integrand through the integrands with `k` shifted by `±1`; combining
the two gives the derivative through the first index and the two recurrences. The ladder
relations are the derivative through the second index combined with the recurrence in the second
index.

The proofs are adapted from lean-SFVK (<https://github.com/bjbraams/lean-SFVK>,
`SFVK/SU11/MatrixElementRecurrences.lean`), rewritten against
`TauCeti.SU11.boostMatrixElement`.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.7.2.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace TauCeti.SU11

/-- The integer character evaluated on an angle in radians. -/
private noncomputable def phase (k : ℤ) (θ : ℝ) : ℂ := exp ((k : ℂ) * (θ : ℂ) * I)

/-- The complex cast of the hyperbolic cosine of half a boost parameter. -/
private noncomputable def halfCosh (t : ℝ) : ℂ := Real.cosh (t / 2)
/-- The complex cast of the hyperbolic sine of half a boost parameter. -/
private noncomputable def halfSinh (t : ℝ) : ℂ := Real.sinh (t / 2)

/-- The power base at the positive angular frequency. -/
private noncomputable def positiveBase (t θ : ℝ) : ℂ := halfCosh t + halfSinh t * phase 1 θ
/-- The power base at the negative angular frequency. -/
private noncomputable def negativeBase (t θ : ℝ) : ℂ := halfCosh t + halfSinh t * phase (-1) θ

/-- The positive-frequency base is `A_t(θ)`. -/
private theorem positiveBase_eq (t θ : ℝ) : positiveBase t θ = boostFactor t θ := by
  simp only [positiveBase, halfCosh, halfSinh, phase, boostFactor_def, Int.cast_one, one_mul]

/-- The negative-frequency base is `A_t(-θ)`. -/
private theorem negativeBase_eq (t θ : ℝ) : negativeBase t θ = boostFactor t (-θ) := by
  simp only [negativeBase, halfCosh, halfSinh, phase, boostFactor_def, Int.cast_neg, Int.cast_one,
    ofReal_neg, neg_mul, one_mul]

/-- The Fourier integrand of the boost coefficient at shift `k`. -/
private noncomputable def integrand (τ : ℂ) (n : ℝ) (k : ℤ) (t θ : ℝ) : ℂ :=
  phase k θ * (positiveBase t θ ^ (τ + n) * negativeBase t θ ^ (τ - n))

/-- The logarithmic derivative of the two power factors divided by `I`. -/
private noncomputable def angularWeight (τ : ℂ) (n t θ : ℝ) : ℂ :=
  (τ + n) * halfSinh t * phase 1 θ / positiveBase t θ -
    (τ - n) * halfSinh t * phase (-1) θ / negativeBase t θ

/-- Adding two frequencies multiplies their characters. -/
private theorem phase_add (j k : ℤ) (θ : ℝ) :
    phase (j + k) θ = phase j θ * phase k θ := by
  rw [phase, phase, phase, ← exp_add, Int.cast_add]
  congr 1
  ring

/-- The character at the opposite frequency is the multiplicative inverse. -/
private theorem phase_mul_phase_neg (j : ℤ) (θ : ℝ) :
    phase j θ * phase (-j) θ = 1 := by
  rw [← phase_add, add_neg_cancel]
  simp [phase]

/-- Values of the integer character agree at the two integration endpoints. -/
private theorem phase_period (k : ℤ) : phase k (2 * π) = phase k 0 := by
  have h : (k : ℂ) * ((2 * π : ℝ) : ℂ) * I = (k : ℂ) * (2 * π * I) := by
    push_cast
    ring
  rw [phase, phase, h, exp_intCast_mul, exp_two_pi_mul_I, one_zpow]
  simp

/-- The positive-frequency power uses the principal branch away from its cut. -/
private theorem positiveBase_mem_slitPlane (t θ : ℝ) : positiveBase t θ ∈ slitPlane :=
  positiveBase_eq t θ ▸ boostFactor_mem_slitPlane t θ

/-- The negative-frequency power uses the principal branch away from its cut. -/
private theorem negativeBase_mem_slitPlane (t θ : ℝ) : negativeBase t θ ∈ slitPlane :=
  negativeBase_eq t θ ▸ boostFactor_mem_slitPlane t (-θ)

/-- The positive-frequency power base is nonzero. -/
private theorem positiveBase_ne_zero (t θ : ℝ) : positiveBase t θ ≠ 0 :=
  slitPlane_ne_zero (positiveBase_mem_slitPlane t θ)

/-- The negative-frequency power base is nonzero. -/
private theorem negativeBase_ne_zero (t θ : ℝ) : negativeBase t θ ≠ 0 :=
  slitPlane_ne_zero (negativeBase_mem_slitPlane t θ)

/-- The character varies continuously in the angle. -/
private theorem continuous_phase (k : ℤ) : Continuous (phase k) := by unfold phase; fun_prop

/-- Joint continuity of the positive-frequency base. -/
private theorem continuous_positiveBase :
    Continuous (fun p : ℝ × ℝ => positiveBase p.1 p.2) := by
  dsimp only [positiveBase, halfCosh, halfSinh]
  exact (by fun_prop : Continuous (fun p : ℝ × ℝ => (↑(Real.cosh (p.1 / 2)) : ℂ))).add
    ((by fun_prop : Continuous (fun p : ℝ × ℝ => (↑(Real.sinh (p.1 / 2)) : ℂ))).mul
      ((continuous_phase 1).comp continuous_snd))

/-- Joint continuity of the negative-frequency base. -/
private theorem continuous_negativeBase :
    Continuous (fun p : ℝ × ℝ => negativeBase p.1 p.2) := by
  dsimp only [negativeBase, halfCosh, halfSinh]
  exact (by fun_prop : Continuous (fun p : ℝ × ℝ => (↑(Real.cosh (p.1 / 2)) : ℂ))).add
    ((by fun_prop : Continuous (fun p : ℝ × ℝ => (↑(Real.sinh (p.1 / 2)) : ℂ))).mul
      ((continuous_phase (-1)).comp continuous_snd))

/-- Joint continuity of the Fourier integrand in the boost and angle. -/
private theorem continuous_integrand (τ : ℂ) (n : ℝ) (k : ℤ) :
    Continuous (fun p : ℝ × ℝ => integrand τ n k p.1 p.2) := by
  exact ((continuous_phase k).comp continuous_snd).mul
    ((continuous_positiveBase.cpow continuous_const fun p => positiveBase_mem_slitPlane p.1 p.2).mul
      (continuous_negativeBase.cpow continuous_const fun p => negativeBase_mem_slitPlane p.1 p.2))

/-- Continuity of the angular integrand for a fixed boost. -/
private theorem continuous_integrand_angle (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    Continuous (integrand τ n k t) :=
  (continuous_integrand τ n k).comp (continuous_const.prodMk continuous_id)

/-- Continuity of the logarithmic derivative in the angle. -/
private theorem continuous_angularWeight (τ : ℂ) (n t : ℝ) : Continuous (angularWeight τ n t) := by
  have hp := continuous_positiveBase.comp
    (continuous_const.prodMk continuous_id : Continuous (fun θ : ℝ => (t, θ)))
  have hm := continuous_negativeBase.comp
    (continuous_const.prodMk continuous_id : Continuous (fun θ : ℝ => (t, θ)))
  exact ((continuous_const.mul (continuous_phase 1)).div hp (positiveBase_ne_zero t)).sub
    ((continuous_const.mul (continuous_phase (-1))).div hm (negativeBase_ne_zero t))

/-- The normalized angular integral recovers the boost coefficient. -/
private theorem boostMatrixElement_eq_integrand (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    boostMatrixElement τ (n + k) n t =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, integrand τ n k t θ := by
  rw [boostMatrixElement_def]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [integrand, positiveBase_eq, negativeBase_eq, phase, add_sub_cancel_left,
    ofReal_intCast]
  ring

/-- The derivative of the half-argument hyperbolic cosine. -/
private theorem hasDerivAt_halfCosh (t : ℝ) :
    HasDerivAt halfCosh (halfSinh t / 2) t := by
  have h := (Real.hasDerivAt_cosh (t / 2)).comp t
    ((hasDerivAt_id t).div_const (2 : ℝ))
  convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h using 1
  · rfl
  · simp only [halfSinh, ofRealCLM_apply, ofReal_mul, ofReal_div, ofReal_one, ofReal_ofNat]
    ring

/-- The derivative of the half-argument hyperbolic sine. -/
private theorem hasDerivAt_halfSinh (t : ℝ) :
    HasDerivAt halfSinh (halfCosh t / 2) t := by
  have h := (Real.hasDerivAt_sinh (t / 2)).comp t
    ((hasDerivAt_id t).div_const (2 : ℝ))
  convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h using 1
  · rfl
  · simp only [halfCosh, ofRealCLM_apply, ofReal_mul, ofReal_div, ofReal_one, ofReal_ofNat]
    ring

/-- The angular derivative of an integer character. -/
private theorem hasDerivAt_phase (k : ℤ) (θ : ℝ) :
    HasDerivAt (phase k) (I * k * phase k θ) θ := by
  have h : HasDerivAt (fun z : ℂ => (k : ℂ) * z * I) ((k : ℂ) * I) θ := by
    simpa only [id_eq, mul_one, one_mul] using
      (((hasDerivAt_id (θ : ℂ)).const_mul (k : ℂ)).mul_const I)
  have hd := ((Complex.hasDerivAt_exp _).comp _ h).comp_ofReal
  convert hd using 1
  · rfl
  · unfold phase
    ring

/-- The multiplicative change from lowering the second index by one. -/
private theorem integrand_lower (τ : ℂ) (n : ℝ) (k : ℤ) (t θ : ℝ) :
    integrand τ (n - 1) (k + 1) t θ =
      integrand τ n k t θ * (phase 1 θ * negativeBase t θ / positiveBase t θ) := by
  rw [integrand, integrand, phase_add, ofReal_sub, ofReal_one,
    ← show τ + (n : ℂ) - 1 = τ + ((n : ℂ) - 1) by ring,
    show τ - ((n : ℂ) - 1) = τ - n + 1 by ring]
  rw [cpow_sub _ _ (positiveBase_ne_zero t θ), cpow_add _ _ (negativeBase_ne_zero t θ), cpow_one,
    cpow_one]
  ring

/-- The multiplicative change from raising the second index by one. -/
private theorem integrand_raise (τ : ℂ) (n : ℝ) (k : ℤ) (t θ : ℝ) :
    integrand τ (n + 1) (k - 1) t θ =
      integrand τ n k t θ * (phase (-1) θ * positiveBase t θ / negativeBase t θ) := by
  rw [integrand, integrand, sub_eq_add_neg k, phase_add, ofReal_add, ofReal_one,
    ← show τ + (n : ℂ) + 1 = τ + ((n : ℂ) + 1) by ring,
    ← show τ - (n : ℂ) - 1 = τ - ((n : ℂ) + 1) by ring]
  rw [cpow_add _ _ (positiveBase_ne_zero t θ), cpow_sub _ _ (negativeBase_ne_zero t θ), cpow_one,
    cpow_one]
  ring

/-- The boost derivative of the integrand shifts the second index. -/
private theorem hasDerivAt_integrand_time (τ : ℂ) (n : ℝ) (k : ℤ) (t θ : ℝ) :
    HasDerivAt (fun t => integrand τ n k t θ)
      (((τ + n) / 2) * integrand τ (n - 1) (k + 1) t θ +
        ((τ - n) / 2) * integrand τ (n + 1) (k - 1) t θ) t := by
  have hplus : HasDerivAt (fun t => positiveBase t θ)
      (phase 1 θ * negativeBase t θ / 2) t := by
    convert (hasDerivAt_halfCosh t).add ((hasDerivAt_halfSinh t).mul_const (phase 1 θ)) using 1
    · rfl
    dsimp only [negativeBase, halfCosh, halfSinh]
    have hz : phase 1 θ * phase (-1) θ = 1 := phase_mul_phase_neg 1 θ
    have h : phase 1 θ *
        ((Real.sinh (t / 2) : ℂ) * phase (-1) θ) = (Real.sinh (t / 2) : ℂ) := by
      rw [mul_left_comm, hz, mul_one]
    rw [mul_add, h]
    ring
  have hminus : HasDerivAt (fun t => negativeBase t θ)
      (phase (-1) θ * positiveBase t θ / 2) t := by
    convert (hasDerivAt_halfCosh t).add ((hasDerivAt_halfSinh t).mul_const (phase (-1) θ)) using 1
    · rfl
    dsimp only [positiveBase, halfCosh, halfSinh]
    have hz : phase (-1) θ * phase 1 θ = 1 := by rw [mul_comm]; exact phase_mul_phase_neg 1 θ
    have h : phase (-1) θ *
        ((Real.sinh (t / 2) : ℂ) * phase 1 θ) = (Real.sinh (t / 2) : ℂ) := by
      rw [mul_left_comm, hz, mul_one]
    rw [mul_add, h]
    ring
  have hp := (hasStrictDerivAt_cpow_const (c := τ + n)
    (positiveBase_mem_slitPlane t θ)).hasDerivAt.comp t hplus
  have hm := (hasStrictDerivAt_cpow_const (c := τ - n)
    (negativeBase_mem_slitPlane t θ)).hasDerivAt.comp t hminus
  rw [cpow_sub _ _ (positiveBase_ne_zero t θ), cpow_one] at hp
  rw [cpow_sub _ _ (negativeBase_ne_zero t θ), cpow_one] at hm
  simp only [Function.comp_def] at hp hm
  convert (hp.mul hm).const_mul (phase k θ) using 1
  · rfl
  · rw [integrand_lower, integrand_raise, integrand]
    ring

/-- The angular derivative of the Fourier integrand. -/
private theorem hasDerivAt_integrand_angle (τ : ℂ) (n : ℝ) (k : ℤ) (t θ : ℝ) :
    HasDerivAt (integrand τ n k t)
      (I * (integrand τ n k t θ * ((k : ℂ) + angularWeight τ n t θ))) θ := by
  have hplus : HasDerivAt (positiveBase t) (I * halfSinh t * phase 1 θ) θ := by
    convert ((hasDerivAt_phase 1 θ).const_mul (halfSinh t)).const_add (halfCosh t) using 1
    · rfl
    · push_cast
      ring
  have hminus : HasDerivAt (negativeBase t) (-(I * halfSinh t * phase (-1) θ)) θ := by
    convert ((hasDerivAt_phase (-1) θ).const_mul (halfSinh t)).const_add (halfCosh t) using 1
    · rfl
    · push_cast
      ring
  have hp := (hasStrictDerivAt_cpow_const (c := τ + n)
    (positiveBase_mem_slitPlane t θ)).hasDerivAt.comp θ hplus
  have hm := (hasStrictDerivAt_cpow_const (c := τ - n)
    (negativeBase_mem_slitPlane t θ)).hasDerivAt.comp θ hminus
  rw [cpow_sub _ _ (positiveBase_ne_zero t θ), cpow_one] at hp
  rw [cpow_sub _ _ (negativeBase_ne_zero t θ), cpow_one] at hm
  simp only [Function.comp_def] at hp hm
  convert (hasDerivAt_phase k θ).mul (hp.mul hm) using 1
  · rfl
  · simp only [integrand, angularWeight, Pi.mul_apply]
    ring

/-- Integration of continuous functions against normalized angle measure. -/
private noncomputable def normalizedIntegral : C(ℝ, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f θ
  map_add' f g := by
    simp only [ContinuousMap.add_apply]
    rw [intervalIntegral.integral_add (f.continuous.intervalIntegrable _ _)
      (g.continuous.intervalIntegrable _ _), mul_add]
  map_smul' r f := by
    simp only [RingHom.id_apply, smul_eq_mul, ContinuousMap.smul_apply]
    rw [intervalIntegral.integral_const_mul, mul_left_comm]

/-- The Fourier integrand as a continuous function of the angle. -/
private noncomputable def fourierIntegrand (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) : C(ℝ, ℂ) :=
  ⟨integrand τ n k t, continuous_integrand_angle τ n k t⟩

/-- The Fourier integrand multiplied by the angular logarithmic derivative. -/
private noncomputable def weightedIntegrand (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) : C(ℝ, ℂ) :=
  fourierIntegrand τ n k t * ⟨angularWeight τ n t, continuous_angularWeight τ n t⟩

/-- Unfolds the normalized angular integral. -/
private theorem normalizedIntegral_apply (f : C(ℝ, ℂ)) :
    normalizedIntegral f = ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f θ :=
  rfl

/-- Evaluates the Fourier integrand. -/
private theorem fourierIntegrand_apply (τ : ℂ) (n : ℝ) (k : ℤ) (t θ : ℝ) :
    fourierIntegrand τ n k t θ = integrand τ n k t θ :=
  rfl

/-- Evaluates the weighted integrand. -/
private theorem weightedIntegrand_apply (τ : ℂ) (n : ℝ) (k : ℤ) (t θ : ℝ) :
    weightedIntegrand τ n k t θ = integrand τ n k t θ * angularWeight τ n t θ :=
  rfl

/-- Evaluation of the normalized Fourier integral. -/
private theorem normalizedIntegral_fourierIntegrand (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    normalizedIntegral (fourierIntegrand τ n k t) = boostMatrixElement τ (n + k) n t :=
  (boostMatrixElement_eq_integrand τ n k t).symm

/-- The integral of the angular derivative vanishes by periodicity. -/
private theorem normalizedIntegral_weightedIntegrand (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    normalizedIntegral (weightedIntegrand τ n k t) =
      -(k : ℂ) * boostMatrixElement τ (n + k) n t := by
  let H : C(ℝ, ℂ) := I • ((k : ℂ) • fourierIntegrand τ n k t + weightedIntegrand τ n k t)
  have hderiv (θ : ℝ) : HasDerivAt (integrand τ n k t) (H θ) θ := by
    have he : H θ = I * (integrand τ n k t θ * ((k : ℂ) + angularWeight τ n t θ)) := by
      simp only [H, ContinuousMap.smul_apply, ContinuousMap.add_apply, fourierIntegrand_apply,
        weightedIntegrand_apply, smul_eq_mul]
      ring
    rw [he]
    exact hasDerivAt_integrand_angle τ n k t θ
  have hperiod : integrand τ n k t (2 * π) = integrand τ n k t 0 := by
    simp only [integrand, positiveBase, negativeBase, phase_period]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
    (H.continuous.intervalIntegrable 0 (2 * π))
  rw [hperiod, sub_self] at h
  have hi : normalizedIntegral H = 0 := by
    rw [normalizedIntegral_apply, h, mul_zero]
  have hh : I * ((k : ℂ) * boostMatrixElement τ (n + k) n t +
      normalizedIntegral (weightedIntegrand τ n k t)) = 0 := by
    simpa only [H, map_smul, map_add, smul_eq_mul, normalizedIntegral_fourierIntegrand] using hi
  have hz := (mul_eq_zero.mp hh).resolve_left I_ne_zero
  linear_combination hz

/-- Differentiation under the circle integral gives the second-index shifts. -/
private theorem hasDerivAt_normalizedIntegral (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    HasDerivAt (fun t => boostMatrixElement τ (n + k) n t)
      (((τ + n) / 2) * boostMatrixElement τ ((n - 1) + (k + 1 : ℤ)) (n - 1) t +
        ((τ - n) / 2) * boostMatrixElement τ ((n + 1) + (k - 1 : ℤ)) (n + 1) t) t := by
  let F := integrand τ n k
  let D : ℝ → ℝ → ℂ := fun t θ =>
    ((τ + n) / 2) * integrand τ (n - 1) (k + 1) t θ +
      ((τ - n) / 2) * integrand τ (n + 1) (k - 1) t θ
  have hcD : Continuous (fun p : ℝ × ℝ => D p.1 p.2) :=
    ((continuous_integrand τ (n - 1) (k + 1)).const_mul _).add
      ((continuous_integrand τ (n + 1) (k - 1)).const_mul _)
  have hcompact : IsCompact (Icc (t - 1) (t + 1) ×ˢ Icc 0 (2 * π)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hcD.continuousOn
  have hnhds : Icc (t - 1) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hFc (x : ℝ) : Continuous (F x) := continuous_integrand_angle τ n k x
  have hDc : Continuous (D t) := hcD.comp (continuous_const.prodMk continuous_id)
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := D) (bound := fun _ => M) hnhds
    (.of_forall fun x => (hFc x).aestronglyMeasurable)
    ((hFc t).intervalIntegrable 0 (2 * π)) hDc.aestronglyMeasurable
    (ae_of_all _ fun θ hθ x hx =>
      hM (x, θ) ⟨hx, Ioc_subset_Icc_self (by simpa only [uIoc_of_le Real.two_pi_pos.le]
        using hθ)⟩) intervalIntegrable_const
    (ae_of_all _ fun θ _ x _ => hasDerivAt_integrand_time τ n k x θ)).2
  let H : C(ℝ, ℂ) := ((τ + n : ℂ) / 2) • fourierIntegrand τ (n - 1) (k + 1) t +
    ((τ - n : ℂ) / 2) • fourierIntegrand τ (n + 1) (k - 1) t
  have hh : normalizedIntegral H =
      ((τ + n) / 2) * boostMatrixElement τ ((n - 1) + (k + 1 : ℤ)) (n - 1) t +
        ((τ - n) / 2) * boostMatrixElement τ ((n + 1) + (k - 1 : ℤ)) (n + 1) t := by
    simp only [H, map_add, map_smul, normalizedIntegral_fourierIntegrand, smul_eq_mul]
  have hd' := hd.const_mul (((2 * π : ℝ) : ℂ)⁻¹)
  rw [← hh]
  convert hd' using 1
  · exact funext fun x => boostMatrixElement_eq_integrand τ n k x
  · rfl

/-- Shifting the Fourier index multiplies the integrand by a character. -/
private theorem fourierIntegrand_add_index (τ : ℂ) (n : ℝ) (k j : ℤ) (t θ : ℝ) :
    fourierIntegrand τ n (k + j) t θ = phase j θ * integrand τ n k t θ := by
  rw [fourierIntegrand_apply, integrand, integrand, phase_add]
  ring

/-- The weighted integrand transforms by the same character. -/
private theorem weightedIntegrand_add_index (τ : ℂ) (n : ℝ) (k j : ℤ) (t θ : ℝ) :
    weightedIntegrand τ n (k + j) t θ =
      phase j θ * integrand τ n k t θ * angularWeight τ n t θ := by
  rw [weightedIntegrand_apply, ← fourierIntegrand_apply,
    fourierIntegrand_add_index]

/-- The hyperbolic identity in the complex half-argument notation. -/
private theorem halfCosh_sq_sub_halfSinh_sq (t : ℝ) : halfCosh t ^ 2 - halfSinh t ^ 2 = 1 := by
  simpa only [halfCosh, halfSinh, ofReal_sub, ofReal_pow, ofReal_one] using
    congrArg Complex.ofReal (Real.cosh_sq_sub_sinh_sq (t / 2))

/-- The double-angle hyperbolic cosine in the complex half-argument notation. -/
private theorem ofReal_cosh_eq_half (t : ℝ) :
    (Real.cosh t : ℂ) = halfCosh t ^ 2 + halfSinh t ^ 2 := by
  have ht : 2 * (t / 2) = t := by ring
  simpa only [halfCosh, halfSinh, ofReal_add, ofReal_pow, ht] using
    congrArg Complex.ofReal (Real.cosh_two_mul (x := t / 2))

/-- The double-angle hyperbolic sine in the complex half-argument notation. -/
private theorem ofReal_sinh_eq_half (t : ℝ) :
    (Real.sinh t : ℂ) = 2 * (halfCosh t * halfSinh t) := by
  have h : Real.sinh t = 2 * (Real.cosh (t / 2) * Real.sinh (t / 2)) := by
    have he := Real.sinh_two_mul (x := t / 2)
    rw [show 2 * (t / 2) = t by ring] at he
    linear_combination he
  simpa only [halfCosh, halfSinh, ofReal_mul, ofReal_ofNat] using congrArg Complex.ofReal h

/-- Expressing the second-index sum through first-index shifts. -/
private theorem add_fourierIntegrand_shift (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    (τ + n : ℂ) • fourierIntegrand τ (n - 1) (k + 1) t +
        (τ - n : ℂ) • fourierIntegrand τ (n + 1) (k - 1) t =
      (τ + n : ℂ) • fourierIntegrand τ n (k + 1) t +
        (τ - n : ℂ) • fourierIntegrand τ n (k - 1) t -
        weightedIntegrand τ n (k + 1) t + weightedIntegrand τ n (k - 1) t := by
  ext θ
  simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  rw [fourierIntegrand_apply, fourierIntegrand_apply, integrand_lower, integrand_raise,
    sub_eq_add_neg k,
    fourierIntegrand_add_index, fourierIntegrand_add_index,
    weightedIntegrand_add_index, weightedIntegrand_add_index, angularWeight]
  field_simp [positiveBase_ne_zero t θ, negativeBase_ne_zero t θ]
  dsimp only [positiveBase, negativeBase, halfCosh, halfSinh]
  ring

/-- The second-index difference in terms of the angular derivative. -/
private theorem sub_fourierIntegrand_shift_right (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    (halfCosh t * halfSinh t) •
        ((τ + n : ℂ) • fourierIntegrand τ (n - 1) (k + 1) t -
          (τ - n : ℂ) • fourierIntegrand τ (n + 1) (k - 1) t) =
      (2 * (n : ℂ) * halfSinh t ^ 2) • fourierIntegrand τ n k t + weightedIntegrand τ n k t := by
  ext θ
  simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    fourierIntegrand_apply, weightedIntegrand_apply, smul_eq_mul]
  rw [integrand_lower, integrand_raise, angularWeight]
  have hA : halfCosh t + halfSinh t * phase 1 θ ≠ 0 := positiveBase_ne_zero t θ
  have hB : halfCosh t + halfSinh t * phase (-1) θ ≠ 0 := negativeBase_ne_zero t θ
  simp only [positiveBase, negativeBase]
  field_simp
  linear_combination
    (-integrand τ n k t θ * halfSinh t ^ 2 * (-2 * halfCosh t ^ 2 * (τ + n) +
      2 * halfCosh t ^ 2 * (τ - n) - halfCosh t * (τ + n) * halfSinh t * phase (-1) θ +
      halfCosh t * (τ - n) * halfSinh t * phase 1 θ + (τ + n) * halfSinh t ^ 2 + (τ + n) -
      (τ - n) * halfSinh t ^ 2 - (τ - n))) * phase_mul_phase_neg 1 θ +
    (integrand τ n k t θ * halfSinh t * (halfCosh t * (τ + n) * phase 1 θ -
      halfCosh t * (τ - n) * phase (-1) θ + (τ + n) * halfSinh t - (τ - n) * halfSinh t)) *
      halfCosh_sq_sub_halfSinh_sq t

/-- The first-index difference in terms of the angular derivative. -/
private theorem sub_fourierIntegrand_shift_left (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    (halfCosh t * halfSinh t) •
        ((τ - n : ℂ) • fourierIntegrand τ n (k - 1) t -
          (τ + n : ℂ) • fourierIntegrand τ n (k + 1) t +
          weightedIntegrand τ n (k + 1) t + weightedIntegrand τ n (k - 1) t) =
      (2 * (n : ℂ) * halfSinh t ^ 2) • fourierIntegrand τ n k t -
        (halfCosh t ^ 2 + halfSinh t ^ 2) • weightedIntegrand τ n k t := by
  ext θ
  simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    smul_eq_mul]
  rw [sub_eq_add_neg k, fourierIntegrand_add_index, fourierIntegrand_add_index,
    weightedIntegrand_add_index, weightedIntegrand_add_index, weightedIntegrand_apply,
    fourierIntegrand_apply, angularWeight]
  have hA : halfCosh t + halfSinh t * phase 1 θ ≠ 0 := positiveBase_ne_zero t θ
  have hB : halfCosh t + halfSinh t * phase (-1) θ ≠ 0 := negativeBase_ne_zero t θ
  simp only [positiveBase, negativeBase]
  field_simp
  linear_combination (-integrand τ n k t θ * halfCosh t * halfSinh t ^ 2 *
    (-halfCosh t * (τ + n) + halfCosh t * (τ - n) - (τ + n) * halfSinh t * phase (-1) θ +
      (τ - n) * halfSinh t * phase 1 θ)) * phase_mul_phase_neg 1 θ

/-- Moving an integer successor across the real cast and addition. -/
private theorem add_cast_add_one (n : ℝ) (k : ℤ) :
    n + ((k + 1 : ℤ) : ℝ) = n + k + 1 := by push_cast; ring

/-- Moving an integer predecessor across the real cast and addition. -/
private theorem add_cast_sub_one (n : ℝ) (k : ℤ) :
    n + ((k - 1 : ℤ) : ℝ) = n + k - 1 := by push_cast; ring

/-- A lowering of the second index and a raising of the shift keep the first index. -/
private theorem sub_one_add_cast_add_one (n : ℝ) (k : ℤ) :
    n - 1 + ((k + 1 : ℤ) : ℝ) = n + k := by push_cast; ring

/-- A raising of the second index and a lowering of the shift keep the first index. -/
private theorem add_one_add_cast_sub_one (n : ℝ) (k : ℤ) :
    n + 1 + ((k - 1 : ℤ) : ℝ) = n + k := by push_cast; ring

/-- The half-argument cosine and sine have nonzero product away from zero. -/
private theorem halfCosh_mul_halfSinh_ne_zero {t : ℝ} (ht : t ≠ 0) :
    halfCosh t * halfSinh t ≠ 0 := by
  have hs : (Real.sinh t : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (fun h => ht (Real.sinh_eq_zero.mp h))
  rw [ofReal_sinh_eq_half, mul_ne_zero_iff] at hs
  exact hs.2

/-- **Derivative through the second index** (Vilenkin–Klimyk, Vol. 1, §6.7.2 (8)–(13), p. 336).
`d/dt 𝔓^τ_{mn} = ½(τ + n) 𝔓^τ_{m,n-1} + ½(τ - n) 𝔓^τ_{m,n+1}`. -/
theorem hasDerivAt_boostMatrixElement_right (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    HasDerivAt (fun s => boostMatrixElement τ (n + k) n s)
      ((τ + n) / 2 * boostMatrixElement τ (n + k) (n - 1) t +
        (τ - n) / 2 * boostMatrixElement τ (n + k) (n + 1) t) t := by
  simpa only [sub_one_add_cast_add_one, add_one_add_cast_sub_one] using
    hasDerivAt_normalizedIntegral τ n k t

/-- **Derivative through the first index** (Vilenkin–Klimyk, Vol. 1, §6.7.2 (8)–(13), p. 336).
`d/dt 𝔓^τ_{mn} = ½(τ - m + 1) 𝔓^τ_{m-1,n} + ½(τ + m + 1) 𝔓^τ_{m+1,n}`. -/
theorem hasDerivAt_boostMatrixElement_left (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    HasDerivAt (fun s => boostMatrixElement τ (n + k) n s)
      ((τ - (n + k : ℝ) + 1) / 2 * boostMatrixElement τ (n + k - 1) n t +
        (τ + (n + k : ℝ) + 1) / 2 * boostMatrixElement τ (n + k + 1) n t) t := by
  have h := congrArg normalizedIntegral (add_fourierIntegrand_shift τ n k t)
  simp only [map_add, map_sub, map_smul, smul_eq_mul, normalizedIntegral_fourierIntegrand,
    normalizedIntegral_weightedIntegrand, add_cast_add_one, add_cast_sub_one] at h
  simp only [Int.cast_add, Int.cast_sub, Int.cast_one] at h
  rw [show n - 1 + (k : ℝ) + 1 = n + k by ring,
    show n + 1 + (k : ℝ) - 1 = n + k by ring] at h
  have he :
      ((τ + n) / 2) * boostMatrixElement τ (n + k) (n - 1) t +
        ((τ - n) / 2) * boostMatrixElement τ (n + k) (n + 1) t =
      ((τ - (n + k : ℝ) + 1) / 2) * boostMatrixElement τ (n + k - 1) n t +
        ((τ + (n + k : ℝ) + 1) / 2) * boostMatrixElement τ (n + k + 1) n t := by
    push_cast
    linear_combination h / 2
  rw [← he]
  exact hasDerivAt_boostMatrixElement_right τ n k t

/-- **Three-term recurrence in the second index.** For `t ≠ 0`, `m = n + k`,
`2(n cosh t - m)/sinh t · 𝔓^τ_{mn} = (τ + n) 𝔓^τ_{m,n-1} - (τ - n) 𝔓^τ_{m,n+1}`. -/
theorem boostMatrixElement_recurrence_right (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) (ht : t ≠ 0) :
    ((2 * (n * Real.cosh t - (n + k)) / Real.sinh t : ℝ) : ℂ) *
        boostMatrixElement τ (n + k) n t =
      (τ + n) * boostMatrixElement τ (n + k) (n - 1) t -
        (τ - n) * boostMatrixElement τ (n + k) (n + 1) t := by
  have h := congrArg normalizedIntegral (sub_fourierIntegrand_shift_right τ n k t)
  simp only [map_add, map_sub, map_smul, smul_eq_mul, normalizedIntegral_fourierIntegrand,
    normalizedIntegral_weightedIntegrand, sub_one_add_cast_add_one, add_one_add_cast_sub_one] at h
  have hc := halfCosh_mul_halfSinh_ne_zero ht
  have hf : (halfCosh t * halfSinh t) *
      (((2 * (n * Real.cosh t - (n + k)) / Real.sinh t : ℝ) : ℂ)) =
      2 * (n : ℂ) * halfSinh t ^ 2 - (k : ℂ) := by
    push_cast
    rw [← ofReal_cosh, ← ofReal_sinh, ofReal_cosh_eq_half, ofReal_sinh_eq_half]
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0), ← mul_div_assoc,
      mul_div_cancel_left₀ _ hc]
    linear_combination (n : ℂ) * (halfCosh_sq_sub_halfSinh_sq t)
  apply mul_left_cancel₀ hc
  rw [← mul_assoc, hf, h]
  ring

/-- **Three-term recurrence in the first index.** For `t ≠ 0`, `m = n + k`,
`2(m cosh t - n)/sinh t · 𝔓^τ_{mn} = (τ - m + 1) 𝔓^τ_{m-1,n} - (τ + m + 1) 𝔓^τ_{m+1,n}`. -/
theorem boostMatrixElement_recurrence_left (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) (ht : t ≠ 0) :
    ((2 * ((n + k) * Real.cosh t - n) / Real.sinh t : ℝ) : ℂ) *
        boostMatrixElement τ (n + k) n t =
      (τ - (n + k : ℝ) + 1) * boostMatrixElement τ (n + k - 1) n t -
        (τ + (n + k : ℝ) + 1) * boostMatrixElement τ (n + k + 1) n t := by
  have h := congrArg normalizedIntegral (sub_fourierIntegrand_shift_left τ n k t)
  simp only [map_add, map_sub, map_smul, smul_eq_mul, normalizedIntegral_fourierIntegrand,
    normalizedIntegral_weightedIntegrand, add_cast_add_one, add_cast_sub_one] at h
  simp only [Int.cast_add, Int.cast_sub, Int.cast_one] at h
  have hc := halfCosh_mul_halfSinh_ne_zero ht
  have hf : (halfCosh t * halfSinh t) *
      (((2 * ((n + k) * Real.cosh t - n) / Real.sinh t : ℝ) : ℂ)) =
      2 * (n : ℂ) * halfSinh t ^ 2 + (k : ℂ) * (halfCosh t ^ 2 + halfSinh t ^ 2) := by
    push_cast
    rw [← ofReal_cosh, ← ofReal_sinh, ofReal_cosh_eq_half, ofReal_sinh_eq_half]
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0), ← mul_div_assoc,
      mul_div_cancel_left₀ _ hc]
    linear_combination (n : ℂ) * (halfCosh_sq_sub_halfSinh_sq t)
  apply mul_left_cancel₀ hc
  rw [← mul_assoc, hf]
  push_cast
  linear_combination -h

/-- **Lowering relation.** For `t ≠ 0`, `m = n + k`,
`d/dt 𝔓 + (n cosh t - m)/sinh t · 𝔓 = (τ + n) 𝔓^τ_{m,n-1}`. -/
theorem boostMatrixElement_ladder_lower (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) (ht : t ≠ 0) :
    deriv (fun s => boostMatrixElement τ (n + k) n s) t +
        (((n * Real.cosh t - (n + k)) / Real.sinh t : ℝ) : ℂ) * boostMatrixElement τ (n + k) n t =
      (τ + n) * boostMatrixElement τ (n + k) (n - 1) t := by
  rw [(hasDerivAt_boostMatrixElement_right τ n k t).deriv]
  have h := boostMatrixElement_recurrence_right τ n k t ht
  push_cast at h ⊢
  linear_combination h / 2

/-- **Raising relation.** For `t ≠ 0`, `m = n + k`,
`d/dt 𝔓 - (n cosh t - m)/sinh t · 𝔓 = (τ - n) 𝔓^τ_{m,n+1}`. -/
theorem boostMatrixElement_ladder_raise (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) (ht : t ≠ 0) :
    deriv (fun s => boostMatrixElement τ (n + k) n s) t -
        (((n * Real.cosh t - (n + k)) / Real.sinh t : ℝ) : ℂ) * boostMatrixElement τ (n + k) n t =
      (τ - n) * boostMatrixElement τ (n + k) (n + 1) t := by
  rw [(hasDerivAt_boostMatrixElement_right τ n k t).deriv]
  have h := boostMatrixElement_recurrence_right τ n k t ht
  push_cast at h ⊢
  linear_combination -h / 2

end TauCeti.SU11
