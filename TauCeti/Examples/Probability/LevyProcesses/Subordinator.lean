/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Affine
public import TauCeti.Probability.InfinitelyDivisible.Gaussian
public import TauCeti.Probability.LevyProcesses.Poisson.Basic
public import TauCeti.Probability.LevyProcesses.Subordinator
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Update
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.InfinitelyDivisible.Gamma

/-!
# Examples: subordinators and their Laplace transforms

## Which Lévy processes are subordinators

The criterion `TauCeti.IsLevyProcess.ae_monotone_iff` on three Lévy processes, where the drift that
decides is `b - ∫_{(0, 1]} x dν` and not `b`, and a Lévy process in law for which it fails.

* A Lévy process with the triplet `(r, 0, r δ₁)` of a Poisson process has almost surely
  nondecreasing paths: the drift that remains is `r - r = 0`.
* The compensated Poisson process `X t - r t` has the triplet `(0, 0, r δ₁)`. The drift that
  remains is `-r`, so for `r > 0` its paths are not almost surely nondecreasing, although `b = 0`.
* The drift `t ↦ -t` has the triplet `(-1, 0, 0)`, and its paths are not almost surely
  nondecreasing.
* Changing the value of a Poisson process to `-1` at a random time whose law has no atoms gives a
  Lévy process in law whose triplet satisfies the four conditions and almost none of whose paths is
  nondecreasing. So the criterion fails without the càdlàg paths of a Lévy process.

The criterion is also restated with the conditions on the Lévy measure written as `ν (-∞, 0] = 0`
and `∫⁻ min 1 x dν < ∞`.

## Laplace transforms

The formula `E e^{-s X_t} = exp (-t Φ(s))` of `TauCeti.IsLevyProcessInLaw.integral_exp_neg`, for a
Lévy process in law with `X 1 ≥ 0` almost surely, `s ≥ 0` and `Φ = TauCeti.laplaceExponent T`.

* Poisson process of rate `r`: `Φ(s) = r (1 - e^{-s})`, and the formula sums the exponential series
  `∑ e^{-tr} (t r)^k / k! e^{-s k}`.
* Gamma process with `X 1` exponential of mean `1`: `Φ(s) = log (1 + s)`, and `X t` has the gamma
  law of shape `t`, whose Laplace transform is `(1 + s) ^ (-t)`.
* The Lévy measure `x ^ (-3 / 2) dx` on `(0, ∞)`, with no remaining drift, the stable subordinator
  of index `1 / 2`: `Φ(s) = 2 √π √s`.
* The formula fails for Brownian motion, which takes negative values: there `Φ(s) = 0`, but
  `E e^{-s B_t} = e^{s² t / 2}`.
* The formula fails for `s < 0`: if `X 1` is exponential of mean `1` and `s = -2`, then `e^{2 X_1}`
  is not integrable.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press,
  1999, Theorems 21.5 and 24.11.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Examples.Subordinator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {T : LevyTriplet} {r : ℝ≥0}

/-- The criterion with the conditions on the Lévy measure written as `ν (-∞, 0] = 0` and
`∫⁻ min 1 x dν < ∞`. -/
example (hX : IsLevyProcess X P) (hT : HasLevyTriplet (P.map (X 1)) T) :
    (∀ᵐ ω ∂P, Monotone fun t ↦ X t ω) ↔ T.gaussVar = 0 ∧ T.levyMeasure (Iic 0) = 0 ∧
      ∫⁻ x, ENNReal.ofReal (min 1 x) ∂T.levyMeasure < ∞ ∧
      0 ≤ T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure := by
  -- A Lévy measure has no atom at `0`.
  have hIic : T.levyMeasure (Iic 0) = 0 ↔ ∀ᵐ x ∂T.levyMeasure, 0 ≤ x := by
    rw [← Iio_union_right, measure_union_null_iff, and_iff_left T.measure_zero, ae_iff]
    simp only [not_le, Iio_def]
  rw [hX.ae_monotone_iff hT, hIic]
  refine and_congr_right fun _ ↦ and_congr_right fun hν ↦ and_congr_left fun _ ↦ ?_
  rw [← hasFiniteIntegral_iff_ofReal (hν.mono fun x hx ↦ le_min zero_le_one hx)]
  exact and_iff_right (by fun_prop)

/-- **The Poisson process.** The triplet `(r, 0, r δ₁)` satisfies the four conditions: the drift
that remains is `r - r = 0`. A Lévy process with this triplet has almost surely nondecreasing
paths. -/
example (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) (LevyTriplet.poisson r)) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω := by
  refine (hX.ae_monotone_iff hT).2 ⟨LevyTriplet.poisson_gaussVar r, ?_⟩
  rw [LevyTriplet.poisson_levyMeasure]
  exact ⟨Measure.ae_smul_measure (by simp) r, (integrable_dirac (by simp)).smul_measure_nnreal,
    by simp [setIntegral_dirac, NNReal.smul_def]⟩

/-- **The compensated Poisson process.** If `X` is a Lévy process with the triplet `(r, 0, r δ₁)`,
`r > 0`, then `X t - r t` has the triplet `(0, 0, r δ₁)`, whose drift is nonnegative, and its paths
are not almost surely nondecreasing: the drift that remains is `-r`. -/
example (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) (LevyTriplet.poisson r)) (hr : 0 < r) :
    ∃ T : LevyTriplet, HasLevyTriplet (P.map fun ω ↦ X 1 ω - r * (1 : ℝ≥0)) T ∧
      T.drift = 0 ∧ T.gaussVar = 0 ∧ T.levyMeasure = r • Measure.dirac 1 ∧
      ¬ ∀ᵐ ω ∂P, Monotone fun t : ℝ≥0 ↦ X t ω - r * t := by
  have hY : IsLevyProcess (fun t ω ↦ X t ω - r * t) P := by
    simpa [neg_add_eq_sub] using hX.affine (-r) 1
  let T := (LevyTriplet.poisson r).mapAffine one_ne_zero (-r)
  have hYT : HasLevyTriplet (P.map fun ω ↦ X 1 ω - r * (1 : ℝ≥0)) T := by
    have h := hT.map_mul_add one_ne_zero (-r : ℝ)
    rw [Measure.map_map (by fun_prop) (hX.measurable 1)] at h
    simpa [Function.comp_def, ← sub_eq_add_neg] using h
  have hb : T.drift = 0 := by simp [T]
  have hσ : T.gaussVar = 0 := by simp [T, LevyTriplet.mapAffine_gaussVar]
  have hν : T.levyMeasure = r • Measure.dirac 1 := by simp [T]
  refine ⟨T, hYT, hb, hσ, hν, fun h ↦ ?_⟩
  have hdrift : (r : ℝ) ≤ 0 := by
    simpa [hb, hν, setIntegral_dirac, NNReal.smul_def] using ((hY.ae_monotone_iff hYT).1 h).2.2.2
  exact hdrift.not_gt (NNReal.coe_pos.2 hr)

/-- **Negative drift.** The Lévy process `t ↦ -t` has the triplet `(-1, 0, 0)`, whose drift is
negative, and its paths are not almost surely nondecreasing. -/
example [IsProbabilityMeasure P] : ¬ ∀ᵐ _ω : Ω ∂P, Monotone fun t : ℝ≥0 ↦ (-1 : ℝ) * t := fun h ↦ by
  have hdrift := (((IsLevyProcess.drift (P := P) (-1)).ae_monotone_iff
    (T := LevyTriplet.gaussian (-1) 0) (by simp)).1 h).2.2.2
  norm_num at hdrift

/-- **The càdlàg paths matter.** Let `X` be a Poisson process of rate `r` and `U` a random time
whose law has no atoms, for example a uniform time independent of `X`. The process `Y` equal to `X`
except at the time `U`, where it is `-1`, is a Lévy process in law with the triplet `(r, 0, r δ₁)`,
which satisfies the four conditions. Almost none of its paths is nondecreasing, since
`Y U = -1 < 0 = Y 0`. -/
example {ℱ : Filtration ℝ≥0 mΩ} (hX : Probability.IsFilteredPoissonProcess ℱ r X P)
    {U : Ω → ℝ≥0} (hU : Measurable U) (hU₀ : ∀ t, P (U ⁻¹' {t}) = 0) :
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ Function.update (X · ω) (U ω) (-1) t
    IsLevyProcessInLaw Y P ∧ HasLevyTriplet (P.map (Y 1)) (LevyTriplet.poisson r) ∧
      ∀ᵐ ω ∂P, ¬ Monotone fun t ↦ Y t ω := by
  intro Y
  refine ⟨hX.isLevyProcessInLaw.update hU hU₀ measurable_const, ?_, ?_⟩
  · rw [Measure.map_congr (update_ae_eq_of_measure_zero X U (fun _ ↦ -1) (hU₀ 1))]
    simpa using hasLevyTriplet_poisson_iff.2 (hX.hasLaw_eval 1).map_eq
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hU₀ 0), hX.eval_zero_ae_eq_zero]
      with ω hω h0 hmono
    have h := hmono (zero_le : 0 ≤ U ω)
    simp only [Y, Function.update_self, Function.update_of_ne (Ne.symm hω), h0] at h
    norm_num at h

/-! ### Laplace transforms -/

/-- **The Poisson process.** The triplet `(r, 0, r δ₁)` has the Laplace exponent `r (1 - e^{-s})`.
For a Poisson process of rate `r` and `s ≥ 0`, the Laplace transform of `X t` is
`exp (-t r (1 - e^{-s}))` by the formula. Summing the exponential series gives the same value for
`∑ e^{-tr} (t r)^k / k! e^{-s k}`, the Laplace transform of the Poisson law of mean `t r`. -/
example {ℱ : Filtration ℝ≥0 mΩ} (hX : Probability.IsFilteredPoissonProcess ℱ r X P) (t : ℝ≥0)
    {s : ℝ} (hs : 0 ≤ s) :
    laplaceExponent (.poisson r) s = r * (1 - Real.exp (-s)) ∧
      ∫ ω, Real.exp (-(s * X t ω)) ∂P = Real.exp (-(t * (r * (1 - Real.exp (-s))))) ∧
      ∑' k : ℕ, Real.exp (-(t * r)) * (t * r) ^ k / k.factorial * Real.exp (-(s * k)) =
        Real.exp (-(t * (r * (1 - Real.exp (-s))))) := by
  have h1 : P.map (X 1) = (poissonMeasure r).map (Nat.cast : ℕ → ℝ) := by
    simpa using (hX.hasLaw_eval 1).map_eq
  have h0 : ∀ᵐ ω ∂P, 0 ≤ X 1 ω :=
    (hX.ae_exists_nat_eq 1).mono fun _ ⟨n, hn⟩ ↦ hn ▸ n.cast_nonneg
  have h := hX.isLevyProcessInLaw.integral_exp_neg (hasLevyTriplet_poisson_iff.2 h1) h0 t hs
  have hΦ : laplaceExponent (.poisson r) s = r * (1 - Real.exp (-s)) := by
    simp [laplaceExponent_apply, setIntegral_dirac, NNReal.smul_def]
  rw [hΦ] at h
  refine ⟨hΦ, h, ?_⟩
  convert (Probability.hasSum_pow_poissonMeasure (t * r) (Real.exp (-s))).tsum_eq using 1
  · simp [← Real.exp_natCast_mul, mul_comm]
  · congr 1
    push_cast
    ring

/-- **The gamma process.** The triplet `(1 - e^{-1}, 0, x⁻¹ e^{-x} dx on (0, ∞))` of the exponential
law of mean `1` has no remaining drift, and its Laplace exponent is `log (1 + s)`. -/
example {s : ℝ} (hs : 0 ≤ s) :
    HasLevyTriplet (expMeasure 1) (.gamma 1 one_pos) ∧
      (LevyTriplet.gamma 1 one_pos).drift = 1 - Real.exp (-1) ∧
      (LevyTriplet.gamma 1 one_pos).gaussVar = 0 ∧
      (LevyTriplet.gamma 1 one_pos).levyMeasure =
        (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (x⁻¹ * Real.exp (-x))) ∧
      (LevyTriplet.gamma 1 one_pos).drift -
        ∫ x in Ioc 0 1, x ∂(LevyTriplet.gamma 1 one_pos).levyMeasure = 0 ∧
      laplaceExponent (.gamma 1 one_pos) s = Real.log (1 + s) := by
  refine ⟨?_, by simp, by simp, by simp [gammaLevyMeasure_def],
    LevyTriplet.gamma_drift_sub_setIntegral_eq_zero 1 one_pos, ?_⟩
  · simp [expMeasure]
  · simpa using laplaceExponent_gamma 1 one_pos (by linarith)

/-- **The gamma process.** If `X 1` is exponential of mean `1`, then `X t` has the gamma law of
shape `t` for `t > 0`. For `s ≥ 0` its Laplace transform is `exp (-t log (1 + s))` by the formula,
and it is `(1 + s) ^ (-t)` by the moment-generating function of the gamma law. -/
example (hX : IsLevyProcessInLaw X P) (h1 : P.map (X 1) = expMeasure 1) {t : ℝ≥0} (ht : 0 < t)
    {s : ℝ} (hs : 0 ≤ s) :
    P.map (X t) = gammaMeasure t 1 ∧
      ∫ ω, Real.exp (-(s * X t ω)) ∂P = Real.exp (-(t * Real.log (1 + s))) ∧
      ∫ ω, Real.exp (-(s * X t ω)) ∂P = (1 + s) ^ (-t : ℝ) := by
  have hT : HasLevyTriplet (P.map (X 1)) (.gamma 1 one_pos) := by
    simp [h1, expMeasure]
  have h0 : ∀ᵐ ω ∂P, 0 ≤ X 1 ω :=
    (Probability.ae_pos_of_hasLaw_expMeasure ⟨hX.aemeasurable 1, h1⟩).mono fun _ ↦ le_of_lt
  have ht1 : P.map (X t) = gammaMeasure t 1 := by
    simpa [ht] using hX.hasLevyTriplet_map hT t
  refine ⟨ht1, ?_, ?_⟩
  · rw [hX.integral_exp_neg hT h0 t hs, laplaceExponent_gamma 1 one_pos (by linarith)]
    simp
  · have h := Probability.mgf_id_gammaMeasure (NNReal.coe_pos.2 ht) one_pos (t := -s) (by linarith)
    rw [← ht1, mgf_id_map (hX.aemeasurable t)] at h
    simpa [mgf] using h

/-- **The stable subordinator of index `1 / 2`.** There is a triplet without Gaussian part, with
Lévy measure `x ^ (-3 / 2) dx` on `(0, ∞)`, and with no remaining drift. Its Laplace exponent is
`2 √π √s` for `s ≥ 0`. -/
example : ∃ T : LevyTriplet, T.gaussVar = 0 ∧
    T.levyMeasure =
      (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (x ^ (-3 / 2 : ℝ))) ∧
    T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure = 0 ∧
    ∀ s, 0 ≤ s → laplaceExponent T s = 2 * √Real.pi * √s := by
  let ν : Measure ℝ :=
    (volume.restrict (Ioi 0)).withDensity fun x ↦ ENNReal.ofReal (x ^ (-3 / 2 : ℝ))
  have hnn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ x ^ (-3 / 2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    positivity
  have hexp : (-3 / 2 : ℝ) = -(1 / 2 + 1) := by norm_num
  have hpos : ∀ᵐ x ∂ν, 0 ≤ x :=
    (withDensity_absolutelyContinuous _ _).ae_le <|
      (ae_restrict_mem measurableSet_Ioi).mono fun _ ↦ le_of_lt
  -- `min 1 x ≤ 2 (1 - e^{-x})` on `(0, ∞)`, and `1 - e^{-x}` is integrable.
  have hint : Integrable (fun x ↦ 1 - Real.exp (-x)) ν := by
    refine (MeasureTheory.integrable_withDensity_ofReal_iff (by fun_prop) hnn).2 ?_
    simpa [hexp, IntegrableOn] using
      integrableOn_rpow_neg_mul_one_sub_exp_neg_rpow (p := 1) (q := 1 / 2) (by norm_num)
        (by norm_num)
  have hmin : Integrable (fun x ↦ min 1 x) ν :=
    (hint.const_mul 2).mono' (by fun_prop) <| hpos.mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (le_min zero_le_one hx)]
      linarith [min_one_div_two_le_one_sub_exp_neg hx]
  refine ⟨⟨∫ x in Ioc 0 1, x ∂ν, 0, ν, by simp [ν],
    lintegral_min_one_sq_lt_top_of_integrable_min_one hmin⟩, rfl, rfl,
    sub_self _, fun s hs ↦ ?_⟩
  have h := integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow (p := 1) (q := 1 / 2) hs
    (by norm_num) (by norm_num)
  rw [laplaceExponent_apply, sub_self, zero_mul, zero_add,
    MeasureTheory.integral_withDensity_ofReal (by fun_prop) hnn]
  simp only [hexp, smul_eq_mul]
  simp only [Real.rpow_one] at h
  rw [h, div_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
    ← Real.sqrt_eq_rpow]
  ring

/-- **The condition `X 1 ≥ 0`.** Brownian motion has the triplet `(0, 1, 0)`, whose Laplace exponent
is `0`, so the formula would give `1`. But `E e^{-s B_t} = e^{s² t / 2} ≠ 1` for `s, t > 0`. -/
example {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {t : ℝ≥0} (ht : 0 < t) {s : ℝ}
    (hs : 0 < s) :
    HasLevyTriplet (P.map (B 1)) (.gaussian 0 1) ∧ laplaceExponent (.gaussian 0 1) s = 0 ∧
      ∫ ω, Real.exp (-(s * B t ω)) ∂P = Real.exp (s ^ 2 * t / 2) ∧
      ∫ ω, Real.exp (-(s * B t ω)) ∂P ≠
        Real.exp (-(t * laplaceExponent (.gaussian 0 1) s)) := by
  have hΦ : laplaceExponent (.gaussian 0 1) s = 0 := by
    simp [laplaceExponent_apply]
  have hB' : ∫ ω, Real.exp (-(s * B t ω)) ∂P = Real.exp (s ^ 2 * t / 2) := by
    have h := mgf_gaussianReal (hB.hasLaw_eval t) (-s)
    simpa [mgf, mul_comm] using h
  refine ⟨hasLevyTriplet_gaussian_iff.2 (hB.hasLaw_eval 1).map_eq, hΦ, hB', ?_⟩
  rw [hB', hΦ, mul_zero, neg_zero, Ne, Real.exp_eq_exp]
  have := NNReal.coe_pos.2 ht
  positivity

/-- **The condition `s ≥ 0`.** If `X 1` is exponential of mean `1` and `s = -2`, then `e^{2 X_1}` is
not integrable. Its Bochner integral is `0`, while the right side of the formula is positive. -/
example (hX : AEMeasurable (X 1) P) (h1 : P.map (X 1) = expMeasure 1) (T : LevyTriplet) :
    ¬ Integrable (fun ω ↦ Real.exp (-(-2 * X 1 ω))) P ∧
      ∫ ω, Real.exp (-(-2 * X 1 ω)) ∂P ≠ Real.exp (-((1 : ℝ≥0) * laplaceExponent T (-2))) := by
  have hint : ¬ Integrable (fun ω ↦ Real.exp (-(-2 * X 1 ω))) P := by
    have h := HasLaw.integrable_exp_mul_expMeasure_iff (t := 2) ⟨hX, h1⟩ one_pos
    simpa using mt h.1 (by norm_num)
  exact ⟨hint, by rw [integral_undef hint]; exact (Real.exp_pos _).ne⟩

end TauCeti.Examples.Subordinator
