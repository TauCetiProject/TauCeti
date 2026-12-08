/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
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

/-- The logarithmic derivative of the two power factors divided by `I`. -/
private noncomputable def angularWeight (τ : ℂ) (n t θ : ℝ) : ℂ :=
  (τ + n) * (Real.sinh (t / 2) : ℂ) * phase 1 θ / boostFactor t θ -
    (τ - n) * (Real.sinh (t / 2) : ℂ) * phase (-1) θ / boostFactor t (-θ)

/-- Adding two frequencies multiplies their characters. -/
private theorem phase_add (j k : ℤ) (θ : ℝ) :
    phase (j + k) θ = phase j θ * phase k θ := by
  rw [phase, phase, phase, ← exp_add, Int.cast_add]
  congr 1
  ring

/-- The character varies continuously in the angle. -/
private theorem continuous_phase (k : ℤ) : Continuous (phase k) := by unfold phase; fun_prop

/-- Continuity of the logarithmic derivative in the angle. -/
private theorem continuous_angularWeight (τ : ℂ) (n t : ℝ) : Continuous (angularWeight τ n t) := by
  have hp := continuous_boostFactor t
  have hm := hp.comp continuous_neg
  exact ((continuous_const.mul (continuous_phase 1)).div hp (boostFactor_ne_zero t)).sub
    ((continuous_const.mul (continuous_phase (-1))).div hm
      (fun θ => boostFactor_ne_zero t (-θ)))

/-- The angular derivative of an integer character. -/
private theorem hasDerivAt_phase (k : ℤ) (θ : ℝ) :
    HasDerivAt (phase k) (I * k * phase k θ) θ := by
  have h : HasDerivAt (fun z : ℂ => (k : ℂ) * z * I) ((k : ℂ) * I) θ := by
    simpa only [id_eq, mul_one, one_mul] using
      (((hasDerivAt_id (θ : ℂ)).const_mul (k : ℂ)).mul_const I)
  have hd := ((Complex.hasDerivAt_exp _).comp _ h).comp_ofReal
  convert hd using 1
  · unfold phase
    rfl
  · unfold phase
    ring

/-- The power factors along a real-parameter curve of boost bases. -/
private theorem hasDerivAt_boostFactor_cpow (p : ℝ → ℝ × ℝ) (c : ℂ) {d : ℂ} {x : ℝ}
    (hp : HasDerivAt (fun y => boostFactor (p y).1 (p y).2) d x) :
    HasDerivAt (fun y => boostFactor (p y).1 (p y).2 ^ c)
      (c * (boostFactor (p x).1 (p x).2 ^ c / boostFactor (p x).1 (p x).2) * d) x := by
  have hd := (hasStrictDerivAt_cpow_const (c := c)
    (boostFactor_mem_slitPlane (p x).1 (p x).2)).hasDerivAt.comp x hp
  simpa only [Function.comp_def, cpow_sub _ _ (boostFactor_ne_zero (p x).1 (p x).2),
    cpow_one] using hd

/-- The boost derivative of the integrand shifts the second index. -/
theorem hasDerivAt_boostIntegrand_radius (τ : ℂ) (n : ℝ) (k : ℤ) (t θ : ℝ) :
    HasDerivAt (fun t => boostIntegrand τ n k t θ)
      (((τ + n) / 2) * boostIntegrand τ (n - 1) (k + 1) t θ +
        ((τ - n) / 2) * boostIntegrand τ (n + 1) (k - 1) t θ) t := by
  have hp := hasDerivAt_boostFactor_cpow (fun s => (s, θ)) (τ + n)
    (hasDerivAt_boostFactor_left t θ)
  have hm := hasDerivAt_boostFactor_cpow (fun s => (s, -θ)) (τ - n)
    (hasDerivAt_boostFactor_left t (-θ))
  convert (hp.mul hm).mul_const (phase k θ) using 1
  · ext x
    simp only [boostIntegrand_def, Pi.mul_apply, phase]
  · rw [boostIntegrand_lower, boostIntegrand_raise]
    simp only [boostIntegrand_def, phase, neg_mul, ofReal_neg, neg_neg]
    ring

/-- The angular derivative of the Fourier integrand. -/
theorem hasDerivAt_boostIntegrand_angle (τ : ℂ) (n : ℝ) (k : ℤ) (t θ : ℝ) :
    HasDerivAt (boostIntegrand τ n k t)
      (I * (boostIntegrand τ n k t θ * ((k : ℂ) +
        ((τ + n) * (Real.sinh (t / 2) : ℂ) * exp (θ * I) / boostFactor t θ -
          (τ - n) * (Real.sinh (t / 2) : ℂ) * exp (-(θ * I)) / boostFactor t (-θ))))) θ := by
  have hp := hasDerivAt_boostFactor_cpow (fun φ => (t, φ)) (τ + n)
    (hasDerivAt_boostFactor_right t θ)
  have hminus := (hasDerivAt_boostFactor_right t (-θ)).scomp θ (hasDerivAt_neg θ)
  have hm := hasDerivAt_boostFactor_cpow (fun φ => (t, -φ)) (τ - n) hminus
  convert (hp.mul hm).mul (hasDerivAt_phase k θ) using 1
  · ext x
    simp only [boostIntegrand_def, Pi.mul_apply, phase]
  · simp only [boostIntegrand_def, phase, neg_mul, ofReal_neg, neg_smul, one_smul, Pi.mul_apply]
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
  ⟨boostIntegrand τ n k t, continuous_boostIntegrand_angle τ n k t⟩

/-- The Fourier integrand multiplied by the angular logarithmic derivative. -/
private noncomputable def weightedIntegrand (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) : C(ℝ, ℂ) :=
  fourierIntegrand τ n k t * ⟨angularWeight τ n t, continuous_angularWeight τ n t⟩

/-- Unfolds the normalized angular integral. -/
private theorem normalizedIntegral_apply (f : C(ℝ, ℂ)) :
    normalizedIntegral f = ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f θ :=
  rfl

/-- Evaluates the Fourier integrand. -/
private theorem fourierIntegrand_apply (τ : ℂ) (n : ℝ) (k : ℤ) (t θ : ℝ) :
    fourierIntegrand τ n k t θ = boostIntegrand τ n k t θ :=
  rfl

/-- Evaluates the weighted integrand. -/
private theorem weightedIntegrand_apply (τ : ℂ) (n : ℝ) (k : ℤ) (t θ : ℝ) :
    weightedIntegrand τ n k t θ = boostIntegrand τ n k t θ * angularWeight τ n t θ :=
  rfl

/-- Evaluation of the normalized Fourier integral. -/
private theorem normalizedIntegral_fourierIntegrand (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    normalizedIntegral (fourierIntegrand τ n k t) = boostMatrixElement τ (n + k) n t :=
  (boostMatrixElement_eq_boostIntegrand τ n k t).symm

/-- The integral of the angular derivative vanishes by periodicity. -/
private theorem normalizedIntegral_weightedIntegrand (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    normalizedIntegral (weightedIntegrand τ n k t) =
      -(k : ℂ) * boostMatrixElement τ (n + k) n t := by
  let H : C(ℝ, ℂ) := I • ((k : ℂ) • fourierIntegrand τ n k t + weightedIntegrand τ n k t)
  have hderiv (θ : ℝ) : HasDerivAt (boostIntegrand τ n k t) (H θ) θ := by
    have he : H θ = I * (boostIntegrand τ n k t θ * ((k : ℂ) + angularWeight τ n t θ)) := by
      simp only [H, ContinuousMap.smul_apply, ContinuousMap.add_apply, fourierIntegrand_apply,
        weightedIntegrand_apply, smul_eq_mul]
      ring
    rw [he]
    simpa only [angularWeight, phase, Int.cast_one, Int.cast_neg, one_mul, neg_mul] using
      hasDerivAt_boostIntegrand_angle τ n k t θ
  have hperiod : boostIntegrand τ n k t (2 * π) = boostIntegrand τ n k t 0 := by
    simpa only [zero_add] using periodic_boostIntegrand τ n k t 0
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
  let F := boostIntegrand τ n k
  let D : ℝ → ℝ → ℂ := fun t θ =>
    ((τ + n) / 2) * boostIntegrand τ (n - 1) (k + 1) t θ +
      ((τ - n) / 2) * boostIntegrand τ (n + 1) (k - 1) t θ
  have hcD : Continuous (fun p : ℝ × ℝ => D p.1 p.2) :=
    ((continuous_boostIntegrand τ (n - 1) (k + 1)).const_mul _).add
      ((continuous_boostIntegrand τ (n + 1) (k - 1)).const_mul _)
  have hcompact : IsCompact (Icc (t - 1) (t + 1) ×ˢ Icc 0 (2 * π)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hcD.continuousOn
  have hnhds : Icc (t - 1) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hFc (x : ℝ) : Continuous (F x) := continuous_boostIntegrand_angle τ n k x
  have hDc : Continuous (D t) := hcD.comp (continuous_const.prodMk continuous_id)
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := D) (bound := fun _ => M) hnhds
    (.of_forall fun x => (hFc x).aestronglyMeasurable)
    ((hFc t).intervalIntegrable 0 (2 * π)) hDc.aestronglyMeasurable
    (ae_of_all _ fun θ hθ x hx =>
      hM (x, θ) ⟨hx, Ioc_subset_Icc_self (by simpa only [uIoc_of_le Real.two_pi_pos.le]
        using hθ)⟩) intervalIntegrable_const
    (ae_of_all _ fun θ _ x _ => hasDerivAt_boostIntegrand_radius τ n k x θ)).2
  let H : C(ℝ, ℂ) := ((τ + n : ℂ) / 2) • fourierIntegrand τ (n - 1) (k + 1) t +
    ((τ - n : ℂ) / 2) • fourierIntegrand τ (n + 1) (k - 1) t
  have hh : normalizedIntegral H =
      ((τ + n) / 2) * boostMatrixElement τ ((n - 1) + (k + 1 : ℤ)) (n - 1) t +
        ((τ - n) / 2) * boostMatrixElement τ ((n + 1) + (k - 1 : ℤ)) (n + 1) t := by
    simp only [H, map_add, map_smul, normalizedIntegral_fourierIntegrand, smul_eq_mul]
  have hd' := hd.const_mul (((2 * π : ℝ) : ℂ)⁻¹)
  rw [← hh]
  convert hd' using 1
  · exact funext fun x => boostMatrixElement_eq_boostIntegrand τ n k x
  · rw [normalizedIntegral_apply]
    simp only [H, ContinuousMap.add_apply, ContinuousMap.smul_apply, fourierIntegrand_apply,
      smul_eq_mul, D]

/-- Shifting the Fourier index multiplies the integrand by a character. -/
private theorem fourierIntegrand_add_index (τ : ℂ) (n : ℝ) (k j : ℤ) (t θ : ℝ) :
    fourierIntegrand τ n (k + j) t θ = phase j θ * boostIntegrand τ n k t θ := by
  rw [fourierIntegrand_apply, boostIntegrand_def, boostIntegrand_def, ← phase, ← phase, phase_add]
  ring

/-- The weighted integrand transforms by the same character. -/
private theorem weightedIntegrand_add_index (τ : ℂ) (n : ℝ) (k j : ℤ) (t θ : ℝ) :
    weightedIntegrand τ n (k + j) t θ =
      phase j θ * boostIntegrand τ n k t θ * angularWeight τ n t θ := by
  rw [weightedIntegrand_apply, ← fourierIntegrand_apply,
    fourierIntegrand_add_index]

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
  rw [fourierIntegrand_apply, fourierIntegrand_apply, boostIntegrand_lower, boostIntegrand_raise,
    sub_eq_add_neg k,
    fourierIntegrand_add_index, fourierIntegrand_add_index,
    weightedIntegrand_add_index, weightedIntegrand_add_index, angularWeight]
  field_simp [boostFactor_ne_zero t θ, boostFactor_ne_zero t (-θ)]
  simp only [boostFactor_def, phase, Int.cast_one, Int.cast_neg, one_mul, neg_mul, ofReal_neg]
  ring

/-- The second-index difference in terms of the angular derivative. -/
private theorem sub_fourierIntegrand_shift_right (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    ((Real.cosh (t / 2) : ℂ) * (Real.sinh (t / 2) : ℂ)) •
        ((τ + n : ℂ) • fourierIntegrand τ (n - 1) (k + 1) t -
          (τ - n : ℂ) • fourierIntegrand τ (n + 1) (k - 1) t) =
      (2 * (n : ℂ) * (Real.sinh (t / 2) : ℂ) ^ 2) • fourierIntegrand τ n k t +
        weightedIntegrand τ n k t := by
  ext θ
  simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    fourierIntegrand_apply, weightedIntegrand_apply, smul_eq_mul]
  rw [boostIntegrand_lower, boostIntegrand_raise, angularWeight]
  field_simp [boostFactor_ne_zero t θ, boostFactor_ne_zero t (-θ)]
  simp only [boostFactor_def, phase, Int.cast_one, Int.cast_neg, one_mul, neg_mul, ofReal_neg]
  have hc := Complex.cosh_sq_sub_sinh_sq ((t / 2 : ℝ) : ℂ)
  simp only [← ofReal_cosh, ← ofReal_sinh] at hc
  grind only [Complex.exp_neg, Complex.exp_ne_zero]

/-- The first-index difference in terms of the angular derivative. -/
private theorem sub_fourierIntegrand_shift_left (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    ((Real.cosh (t / 2) : ℂ) * (Real.sinh (t / 2) : ℂ)) •
        ((τ - n : ℂ) • fourierIntegrand τ n (k - 1) t -
          (τ + n : ℂ) • fourierIntegrand τ n (k + 1) t +
          weightedIntegrand τ n (k + 1) t + weightedIntegrand τ n (k - 1) t) =
      (2 * (n : ℂ) * (Real.sinh (t / 2) : ℂ) ^ 2) • fourierIntegrand τ n k t -
        ((Real.cosh (t / 2) : ℂ) ^ 2 + (Real.sinh (t / 2) : ℂ) ^ 2) •
          weightedIntegrand τ n k t := by
  ext θ
  simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    smul_eq_mul]
  rw [sub_eq_add_neg k, fourierIntegrand_add_index, fourierIntegrand_add_index,
    weightedIntegrand_add_index, weightedIntegrand_add_index, weightedIntegrand_apply,
    fourierIntegrand_apply, angularWeight]
  field_simp [boostFactor_ne_zero t θ, boostFactor_ne_zero t (-θ)]
  simp only [boostFactor_def, phase, Int.cast_one, Int.cast_neg, one_mul, neg_mul, ofReal_neg]
  grind only [Complex.exp_neg, Complex.exp_ne_zero]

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

/-- The two recurrences use the same double-angle normalization of their integrated shifts. -/
private theorem boostMatrixElement_recurrences (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ)
    (ht : t ≠ 0) :
    (((2 * (n * Real.cosh t - (n + k)) / Real.sinh t : ℝ) : ℂ) *
        boostMatrixElement τ (n + k) n t =
      (τ + n) * boostMatrixElement τ (n + k) (n - 1) t -
        (τ - n) * boostMatrixElement τ (n + k) (n + 1) t) ∧
    (((2 * ((n + k) * Real.cosh t - n) / Real.sinh t : ℝ) : ℂ) *
        boostMatrixElement τ (n + k) n t =
      (τ - (n + k : ℝ) + 1) * boostMatrixElement τ (n + k - 1) n t -
        (τ + (n + k : ℝ) + 1) * boostMatrixElement τ (n + k + 1) n t) := by
  have hs : (Real.sinh t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr ht)
  have hcosh := Complex.cosh_two_mul (x := ((t / 2 : ℝ) : ℂ))
  have hsinh := Complex.sinh_two_mul (x := ((t / 2 : ℝ) : ℂ))
  have hunit := Complex.cosh_sq_sub_sinh_sq ((t / 2 : ℝ) : ℂ)
  have hdouble : (2 : ℂ) * ((t / 2 : ℝ) : ℂ) = t := by push_cast; ring
  rw [hdouble] at hcosh hsinh
  push_cast at hs hcosh hsinh hunit
  constructor
  · have h := congrArg normalizedIntegral (sub_fourierIntegrand_shift_right τ n k t)
    simp only [map_add, map_sub, map_smul, smul_eq_mul, normalizedIntegral_fourierIntegrand,
      normalizedIntegral_weightedIntegrand, sub_one_add_cast_add_one, add_one_add_cast_sub_one] at h
    push_cast at h ⊢
    field_simp [hs]
    rw [hcosh, hsinh]
    linear_combination -2 * h + 2 * (n : ℂ) * boostMatrixElement τ (n + k) n t * hunit
  · have h := congrArg normalizedIntegral (sub_fourierIntegrand_shift_left τ n k t)
    simp only [map_add, map_sub, map_smul, smul_eq_mul, normalizedIntegral_fourierIntegrand,
      normalizedIntegral_weightedIntegrand, add_cast_add_one, add_cast_sub_one] at h
    simp only [Int.cast_add, Int.cast_sub, Int.cast_one] at h
    push_cast at h ⊢
    field_simp [hs]
    rw [hcosh, hsinh]
    linear_combination -2 * h + 2 * (n : ℂ) * boostMatrixElement τ (n + k) n t * hunit

/-- **Three-term recurrence in the second index.** For `t ≠ 0`, `m = n + k`,
`2(n cosh t - m)/sinh t · 𝔓^τ_{mn} = (τ + n) 𝔓^τ_{m,n-1} - (τ - n) 𝔓^τ_{m,n+1}`. -/
theorem boostMatrixElement_recurrence_right (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) (ht : t ≠ 0) :
    ((2 * (n * Real.cosh t - (n + k)) / Real.sinh t : ℝ) : ℂ) *
        boostMatrixElement τ (n + k) n t =
      (τ + n) * boostMatrixElement τ (n + k) (n - 1) t -
        (τ - n) * boostMatrixElement τ (n + k) (n + 1) t :=
  (boostMatrixElement_recurrences τ n k t ht).1

/-- **Three-term recurrence in the first index.** For `t ≠ 0`, `m = n + k`,
`2(m cosh t - n)/sinh t · 𝔓^τ_{mn} = (τ - m + 1) 𝔓^τ_{m-1,n} - (τ + m + 1) 𝔓^τ_{m+1,n}`. -/
theorem boostMatrixElement_recurrence_left (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) (ht : t ≠ 0) :
    ((2 * ((n + k) * Real.cosh t - n) / Real.sinh t : ℝ) : ℂ) *
        boostMatrixElement τ (n + k) n t =
      (τ - (n + k : ℝ) + 1) * boostMatrixElement τ (n + k - 1) n t -
        (τ + (n + k : ℝ) + 1) * boostMatrixElement τ (n + k + 1) n t :=
  (boostMatrixElement_recurrences τ n k t ht).2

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
