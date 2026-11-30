/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Flux.Variance
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Normed.Ring.Multiset
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.NewtonMoments

/-!
# Dilated plane vortices converge to the counting measure of their zeros

Let `x` be a smooth framed degree-`m` plane vortex with zero divisor `D`, and let
`μ = (1 - |α|²) / (16π) dw` be its normalized flux density, a nonnegative measure of mass `m`
(`TauCeti.Vortex.integral_one_sub_normSq_eq_mul_card`). Dilate it by a factor `ε`, `W = ε w`.
In Taubes's analysis of Seiberg–Witten solutions near a pseudoholomorphic curve, `ε = h / a` is
the ratio of the vortex scale to the size of the zero set in the normal direction, the dilated
density models a normal slice of the normalized curvature current, and its zeros lie in a disc of
fixed radius `R` in the coordinate `W`. This file proves that the dilated density is close to the
counting measure of the dilated divisor `ε D` in the bounded-Lipschitz distance, uniformly over all
such vortices, as `ε → 0` (`TauCeti.Vortex.exists_forall_abs_integral_mul_sub_sum_map_le`): for
every `η > 0` there is `ε₀ > 0`, depending only on `m`, `R` and `η`, such that

`|∫ f(ε w) (1 - |α(w)|²) / (16π) dw - ∑_{a ∈ D} f(ε a)| ≤ η`

for every `1`-Lipschitz `f : ℂ → ℝ` bounded by `1`, every `0 < ε ≤ ε₀` and every such vortex with
`ε |a| ≤ R` on its zeros. No separation of the zeros is assumed: collisions and every
intermediate separation scale are included. The mass near a cluster of zeros is the number of
zeros in it, which is not visible from the decay of the density alone; it follows from the
moments.

The proof applies the moment lemma for measures with small tails
(`TauCeti.exists_forall_abs_integral_sub_sum_roots_le_of_setIntegral_compl_le`) to the dilated
density, on the disc of radius `R + 1`. Its hypotheses are:

* the moments of the dilated density are the power sums of `ε D`, so its Newton polynomial is
  `∏_{a ∈ D} (W - ε a)`, with roots `ε D`
  (`TauCeti.Vortex.newtonPolynomial_integral_one_sub_normSq_smul_mul_pow`);
* its Newton variance is at most `C ε²`
  (`TauCeti.Vortex.exists_integral_norm_eval_newtonPolynomial_sq_mul_le`);
* its tails `∫_{|W| > R + 1} |W|ᵏ`, `k ≤ m`, are at most `C ε`: a point `w` with `|ε w| > R + 1`
  is at distance at least `|w| / (R + 1) ≥ 1 / ε` from every zero, where the modulus defect
  `1 - |α|²` decays exponentially
  (`TauCeti.Vortex.exists_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub`), and
  `exp (-1 / (8 ε)) ≤ 8 ε`.

## Main results

* `TauCeti.Vortex.exists_forall_abs_integral_mul_sub_sum_map_le`: the dilated flux density of a
  framed degree-`m` vortex is uniformly close to the counting measure of its dilated zeros in the
  bounded-Lipschitz distance, as the dilation factor tends to `0`.

## References

* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

open Complex Filter Metric MeasureTheory Polynomial Set Topology
open scoped ContDiff Real

namespace TauCeti.Vortex

/-! ### Exponential decay away from the dilated zeros -/

/-- **Decay of the modulus defect in `|w|`.** For every degree `m` there is `K ≥ 0` with the
following property. If `x` is a smooth framed degree-`m` vortex with zero divisor `D` and
`ε |a| ≤ R` for every zero `a`, with `ε > 0`, then `1 - |α(w)|² ≤ K exp (-(|w| - R / ε) / 4)`. -/
private lemma exists_one_sub_normSq_le_mul_exp_norm (m : ℕ) (R : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ ε : ℝ, 0 < ε → (∀ a ∈ D, ε * ‖a‖ ≤ R) → ∀ w,
        1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2) ≤ K * Real.exp (-(1 / 4 * (‖w‖ - R / ε))) := by
  obtain ⟨K, hK₀, hK⟩ := exists_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub m
    (c := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨K, hK₀, fun x D hx hsol hframe hD ε hε hR w ↦ hK x D hx hsol hframe hD w _ ?_⟩
  intro a ha
  have ha' : ‖a‖ ≤ R / ε := by rw [le_div_iff₀ hε, mul_comm]; exact hR a ha
  linarith [norm_sub_norm_le w a]

/-- A continuous function `u` with `0 ≤ u ≤ K exp (-(|w| - T) / 4)` has `(|w| + c)ⁿ u(w)`
integrable for every `c ≥ 0` and `n`. -/
private lemma integrable_add_pow_mul {u : ℂ → ℝ} (hu : Continuous u) (hu₀ : ∀ w, 0 ≤ u w)
    {K T : ℝ} (hK : ∀ w, u w ≤ K * Real.exp (-(1 / 4 * (‖w‖ - T)))) {c : ℝ} (hc : 0 ≤ c)
    (n : ℕ) : Integrable (fun w ↦ (‖w‖ + c) ^ n * u w) := by
  refine (((integrable_exp_neg_mul_norm volume (by norm_num : (0 : ℝ) < 1 / 8)).const_mul
    (K * Real.exp (T / 4) * (n.factorial / (1 / 8) ^ n * Real.exp (c / 8))))).mono'
    (by fun_prop) (Eventually.of_forall fun w ↦ ?_)
  have hw : 0 ≤ ‖w‖ + c := by positivity
  have hK₀ : 0 ≤ K := nonneg_of_mul_nonneg_left ((hu₀ w).trans (hK w)) (Real.exp_pos _)
  -- Half of the decay rate absorbs the polynomial factor.
  have hpoly := pow_mul_exp_neg_mul_le (by norm_num : (0 : ℝ) < 1 / 8) hw n
  have hsplit : Real.exp (-(1 / 4 * (‖w‖ - T))) = Real.exp (T / 4) *
      (Real.exp (-(1 / 8) * (‖w‖ + c)) * (Real.exp (c / 8) * Real.exp (-(1 / 8 * ‖w‖)))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hw n) (hu₀ w))]
  calc (‖w‖ + c) ^ n * u w ≤ (‖w‖ + c) ^ n * (K * Real.exp (-(1 / 4 * (‖w‖ - T)))) :=
        mul_le_mul_of_nonneg_left (hK w) (pow_nonneg hw n)
    _ = K * Real.exp (T / 4) * (((‖w‖ + c) ^ n * Real.exp (-(1 / 8) * (‖w‖ + c))) *
          (Real.exp (c / 8) * Real.exp (-(1 / 8 * ‖w‖)))) := by rw [hsplit]; ring
    _ ≤ K * Real.exp (T / 4) * (n.factorial / (1 / 8) ^ n *
          (Real.exp (c / 8) * Real.exp (-(1 / 8 * ‖w‖)))) := by gcongr
    _ = _ := by ring

/-- **The tail of a dilated vortex.** For every degree `m` and radius `R ≥ 0` there is `C ≥ 0`
with the following property. Let `x` be a smooth framed degree-`m` vortex with zero divisor `D`,
`0 < ε ≤ 1` and `ε |a| ≤ R` for every zero `a`. Then the part of `|ε w|ᵏ (1 - |α(w)|²)` where
`|ε w| > R + 1` is at most `C ε` pointwise after the factor `exp (-|w| / (16 (R + 1)))`, for every
`k ≤ m`: `|ε w|ᵏ (1 - |α(w)|²) ≤ C ε exp (-|w| / (16 (R + 1)))`. -/
private lemma exists_pow_mul_one_sub_normSq_le (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∀ a ∈ D, ε * ‖a‖ ≤ R) → ∀ k ≤ m, ∀ w : ℂ,
        R + 1 < ‖(ε : ℂ) * w‖ →
        ‖(ε : ℂ) * w‖ ^ k * (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) ≤
          C * ε * Real.exp (-(1 / (16 * (R + 1)) * ‖w‖)) := by
  obtain ⟨K, hK₀, hK⟩ := exists_one_sub_normSq_le_mul_exp_norm m R
  set s : ℝ := 1 / (16 * (R + 1))
  have hs : 0 < s := by positivity
  have hs₁ : s ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨K * 8 * (m.factorial / s ^ m), by positivity,
    fun x D hx hsol hframe hD ε hε hε₁ hRD k hk w hw ↦ ?_⟩
  rw [norm_mul, Complex.norm_of_nonneg hε.le] at hw ⊢
  set t := ‖w‖
  have ht : 0 ≤ t := norm_nonneg w
  -- At `|ε w| > R + 1` the distance to the zeros is at least `16 s t = t / (R + 1) ≥ 1 / ε`.
  have hdist : 16 * s * t ≤ t - R / ε := by
    have h₁ : R / ε ≤ R * t / (R + 1) := by
      rw [div_le_div_iff₀ hε (by positivity)]
      nlinarith
    have h₂ : 16 * s * t + R * t / (R + 1) = t := by
      simp only [s]
      field_simp
      ring
    linarith
  have hst : 1 / (8 * ε) ≤ 2 * s * t := by
    rw [div_le_iff₀ (by positivity)]
    have : 16 * s * (R + 1) = 1 := by simp only [s]; field_simp
    nlinarith
  -- `exp (-2 s t) ≤ 8 ε`, since `exp (-y) ≤ 1 / y` for `y > 0`.
  have hexp : Real.exp (-(2 * s * t)) ≤ 8 * ε := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    calc (8 * ε)⁻¹ = 1 / (8 * ε) := (one_div _).symm
      _ ≤ 2 * s * t := hst
      _ ≤ Real.exp (2 * s * t) := by linarith [Real.add_one_le_exp (2 * s * t)]
  have hpoly : t ^ k * Real.exp (-s * t) ≤ m.factorial / s ^ m :=
    (pow_mul_exp_neg_mul_le hs ht k).trans (div_le_div₀ (by positivity)
      (by exact_mod_cast Nat.factorial_le hk) (by positivity) (pow_le_pow_of_le_one hs.le hs₁ hk))
  have hdec := (hK x D hx hsol hframe hD ε hε hRD w).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (by linarith : -(1 / 4 * (t - R / ε)) ≤ -(4 * s * t))) hK₀)
  have hsplit : Real.exp (-(4 * s * t)) =
      Real.exp (-(2 * s * t)) * (Real.exp (-s * t) * Real.exp (-(s * t))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hu₀ : 0 ≤ 1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2) := by
    rw [← sq_norm_sectionValue]
    exact one_sub_sq_norm_sectionValue_nonneg (hx.of_le (by simp)) hsol
      (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe) w
  calc (ε * t) ^ k * (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2))
      ≤ t ^ k * (K * Real.exp (-(4 * s * t))) := by
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ k) hdec hu₀ (by positivity)
        nlinarith
    _ = K * Real.exp (-(2 * s * t)) * (t ^ k * Real.exp (-s * t)) * Real.exp (-(s * t)) := by
        rw [hsplit]; ring
    _ ≤ K * (8 * ε) * (m.factorial / s ^ m) * Real.exp (-(s * t)) := by gcongr
    _ = _ := by ring

/-! ### The dilated density as a measure -/

/-- The measure `u(w) dw` dilated by `ε`, the push-forward of `u(w) dw` under `w ↦ ε w`. -/
private noncomputable def dilatedMeasure (u : ℂ → ℝ) (ε : ℝ) : Measure ℂ :=
  (volume.withDensity fun w ↦ ENNReal.ofReal (u w)).map fun w ↦ (ε : ℂ) * w

private lemma isFiniteMeasure_dilatedMeasure {u : ℂ → ℝ} (hu : Integrable u) (ε : ℝ) :
    IsFiniteMeasure (dilatedMeasure u ε) := by
  have := isFiniteMeasure_withDensity_ofReal hu.hasFiniteIntegral
  unfold dilatedMeasure
  infer_instance

/-- Integrals against the dilated measure, for a continuous density `u ≥ 0`. -/
private lemma integral_dilatedMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℂ → ℝ} (hu : Continuous u) (hu₀ : ∀ w, 0 ≤ u w) (ε : ℝ) {φ : ℂ → E}
    (hφ : StronglyMeasurable φ) :
    ∫ W, φ W ∂dilatedMeasure u ε = ∫ w, u w • φ (ε * w) := by
  rw [dilatedMeasure, integral_map (by fun_prop : Measurable fun w : ℂ ↦ (ε : ℂ) * w).aemeasurable
    hφ.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul
      hu.measurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hu₀ _)]

/-- Integrability against the dilated measure, for a continuous density `u ≥ 0`. -/
private lemma integrable_dilatedMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℂ → ℝ} (hu : Continuous u) (hu₀ : ∀ w, 0 ≤ u w) (ε : ℝ) {φ : ℂ → E}
    (hφ : StronglyMeasurable φ) :
    Integrable φ (dilatedMeasure u ε) ↔ Integrable fun w ↦ u w • φ (ε * w) := by
  rw [dilatedMeasure, integrable_map_measure hφ.aestronglyMeasurable
    (by fun_prop : Measurable fun w : ℂ ↦ (ε : ℂ) * w).aemeasurable,
    integrable_withDensity_iff_integrable_smul' hu.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [Function.comp_def, ENNReal.toReal_ofReal (hu₀ _)]

/-! ### The dilated flux density of a vortex -/

section Vortex

variable {m : ℕ} {x : ℂ → EuclideanSpace ℝ (Fin 4)} {D : Multiset ℂ}

/-- The modulus defect `1 - |α|²` of a smooth vortex with `|α| → 1` is continuous, nonnegative and
integrable. -/
private lemma continuous_nonneg_integrable_one_sub (hx : ContDiff ℝ ∞ x)
    (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1)) :
    Continuous (fun w ↦ 1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) ∧
      (∀ w, 0 ≤ 1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) ∧
      Integrable (fun w ↦ 1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) := by
  have hxi (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := ((contDiff_piLp 2).1 hx i).of_le (by simp)
  have hlim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe
  refine ⟨by have := (hxi 2).continuous; have := (hxi 3).continuous; fun_prop, fun w ↦ ?_,
    integrable_one_sub_normSq volume (hxi 2) (hxi 3) hsol hlim⟩
  rw [← sq_norm_sectionValue]
  exact one_sub_sq_norm_sectionValue_nonneg (hx.of_le (by simp)) hsol hlim w

/-- The dilated normalized flux density of a framed degree-`m` vortex: its mass is `m`, its
moments are the power sums of `ε D`, so that its Newton polynomial is `∏_{a ∈ D} (W - ε a)`, and
`|W|ᵐ` is integrable against it. -/
private lemma dilatedMeasure_flux (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    (hD : IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z)) {R ε : ℝ} (hε : 0 < ε)
    (hRD : ∀ a ∈ D, ε * ‖a‖ ≤ R) :
    let μ := dilatedMeasure (fun w ↦ (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π)) ε
    ∃ _ : IsFiniteMeasure μ, μ.real univ = m ∧ Integrable (fun W ↦ ‖W‖ ^ m) μ ∧
      newtonPolynomial (fun k ↦ ∫ W, W ^ k ∂μ) m =
        ((D.map fun a ↦ (ε : ℂ) * a).map fun z ↦ X - C z).prod := by
  intro μ
  obtain ⟨hv, hv₀, hvi⟩ := continuous_nonneg_integrable_one_sub hx hsol hframe
  have hu₀ (w : ℂ) : 0 ≤ (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π) :=
    div_nonneg (hv₀ w) (by positivity)
  have hm : Multiset.card D = m := hD.card_eq_of_tendsto_mul_inv_pow hframe
  have hxi (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := ((contDiff_piLp 2).1 hx i).of_le (by simp)
  refine ⟨isFiniteMeasure_dilatedMeasure (hvi.div_const _) ε, ?_, ?_, ?_⟩
  · have h := integral_dilatedMeasure (hv.div_const (16 * π)) hu₀ ε
      (stronglyMeasurable_const (b := (1 : ℝ)))
    rw [integral_const, smul_eq_mul, mul_one] at h
    simp only [smul_eq_mul, mul_one] at h
    rw [h, integral_div, integral_one_sub_normSq_eq_mul_card (hxi 0) (hxi 1) (hxi 2) (hxi 3) hsol
      (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe) hD, hm]
    field_simp
  · -- `|ε w|ᵐ (1 - |α(w)|²) = εᵐ |w|ᵐ (1 - |α(w)|²)` is integrable by the exponential decay.
    rw [integrable_dilatedMeasure_iff (hv.div_const _) hu₀ ε (by fun_prop : Continuous
      fun W : ℂ ↦ ‖W‖ ^ m).stronglyMeasurable]
    obtain ⟨K, -, hK⟩ := exists_one_sub_normSq_le_mul_exp_norm m R
    have h := (integrable_add_pow_mul hv hv₀ (hK x D hx hsol hframe hD ε hε hRD) le_rfl m).const_mul
      (ε ^ m / (16 * π))
    refine h.congr (Eventually.of_forall fun w ↦ ?_)
    simp only [smul_eq_mul, norm_mul, Complex.norm_of_nonneg hε.le, add_zero, mul_pow]
    ring
  · have hmom : (fun k ↦ ∫ W, W ^ k ∂μ) = fun k ↦ (16 * π : ℂ)⁻¹ *
        ∫ w, (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) • ((ε : ℂ) * w) ^ k := by
      funext k
      rw [integral_dilatedMeasure (hv.div_const _) hu₀ ε (continuous_pow k).stronglyMeasurable,
        ← integral_const_mul]
      congr 1
      funext w
      simp only [Complex.real_smul]
      push_cast
      ring
    rw [hmom, ← hm, newtonPolynomial_integral_one_sub_normSq_smul_mul_pow (hxi 0) (hxi 1) (hxi 2)
      (hxi 3) hsol (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe) hD,
      Multiset.map_map]
    rfl

/-- **The tails of a dilated vortex.** For every degree `m` and radius `R ≥ 0` there is `C ≥ 0`
with the following property. For a framed degree-`m` vortex with zero divisor `D`, `0 < ε ≤ 1`
with `ε |a| ≤ R` for every zero `a`, and `k ≤ m`, the dilated flux density `μ_ε` satisfies
`∫_{|W| > R + 1} |W|ᵏ dμ_ε(W) ≤ C ε`. -/
private lemma exists_setIntegral_compl_closedBall_le (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∀ a ∈ D, ε * ‖a‖ ≤ R) → ∀ k ≤ m,
        ∫ W in (closedBall 0 (R + 1))ᶜ, ‖W‖ ^ k
          ∂dilatedMeasure (fun w ↦ (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π)) ε ≤ C * ε := by
  obtain ⟨C, hC₀, hC⟩ := exists_pow_mul_one_sub_normSq_le m hR
  set s : ℝ := 1 / (16 * (R + 1))
  have hs : 0 < s := by positivity
  set I := ∫ w : ℂ, Real.exp (-(s * ‖w‖))
  refine ⟨C * I / (16 * π), by positivity, fun x D hx hsol hframe hD ε hε hε₁ hRD k hk ↦ ?_⟩
  obtain ⟨hv, hv₀, -⟩ := continuous_nonneg_integrable_one_sub hx hsol hframe
  have hB := measurableSet_closedBall (x := (0 : ℂ)) (ε := R + 1)
  rw [← integral_indicator hB.compl, integral_dilatedMeasure (hv.div_const (16 * π))
    (fun w ↦ div_nonneg (hv₀ w) (by positivity)) ε
    ((by fun_prop : Continuous fun W : ℂ ↦ ‖W‖ ^ k).measurable.indicator
      hB.compl).stronglyMeasurable]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun w ↦ ?_)
    ((integrable_exp_neg_mul_norm volume hs).const_mul (C * ε / (16 * π)))
    (Eventually.of_forall fun w ↦ ?_)).trans_eq ?_
  · exact smul_nonneg (div_nonneg (hv₀ w) (by positivity))
      (indicator_nonneg (fun _ _ ↦ by positivity) _)
  · by_cases hw : (ε : ℂ) * w ∈ (closedBall 0 (R + 1))ᶜ
    · have h := hC x D hx hsol hframe hD ε hε hε₁ hRD k hk w
        (by rwa [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw)
      rw [indicator_of_mem hw, smul_eq_mul]
      calc (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π) * ‖(ε : ℂ) * w‖ ^ k
          = ‖(ε : ℂ) * w‖ ^ k * (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π) := by ring
        _ ≤ C * ε * Real.exp (-(s * ‖w‖)) / (16 * π) := by gcongr
        _ = _ := by ring
    · rw [indicator_of_notMem hw, smul_zero]
      positivity
  · rw [integral_const_mul]
    ring

/-- **The Newton variance of a dilated vortex on a disc.** For every degree `m` and radius
`R ≥ 0` there is `C ≥ 0` with the following property. For a framed degree-`m` vortex with zero
divisor `D` and `0 < ε ≤ 1` with `ε |a| ≤ R` for every zero `a`, the Newton polynomial `P` of the
moments of the dilated flux density `μ_ε` satisfies `∫_{|W| ≤ R + 1} |P(W)|² dμ_ε(W) ≤ C ε²`. -/
private lemma exists_setIntegral_norm_eval_newtonPolynomial_sq_le (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∀ a ∈ D, ε * ‖a‖ ≤ R) →
        let μ := dilatedMeasure (fun w ↦ (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π)) ε
        ∫ W in closedBall 0 (R + 1), ‖(newtonPolynomial (fun k ↦ ∫ W, W ^ k ∂μ) m).eval W‖ ^ 2
          ∂μ ≤ C * ε ^ 2 := by
  obtain ⟨C, hC₀, hC⟩ := exists_integral_norm_prod_sq_mul_one_sub_normSq_le m R
  obtain ⟨K, -, hK⟩ := exists_one_sub_normSq_le_mul_exp_norm m R
  refine ⟨C / (16 * π), by positivity, fun x D hx hsol hframe hD ε hε hε₁ hRD ↦ ?_⟩
  intro μ
  obtain ⟨hv, hv₀, -⟩ := continuous_nonneg_integrable_one_sub hx hsol hframe
  obtain ⟨-, -, -, hP⟩ := dilatedMeasure_flux hx hsol hframe hD hε hRD
  have hm : Multiset.card D = m := hD.card_eq_of_tendsto_mul_inv_pow hframe
  -- `P(ε w) = ∏_{a ∈ D} (ε w - ε a)`, of norm at most `(|w| + R)ᵐ`.
  have heval (w : ℂ) : (newtonPolynomial (fun k ↦ ∫ W, W ^ k ∂μ) m).eval ((ε : ℂ) * w) =
      (D.map fun a ↦ (ε : ℂ) * w - ε * a).prod := by
    rw [hP, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    simp
  have hbound (w : ℂ) : ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 ≤ (‖w‖ + R) ^ (2 * m) := by
    rw [pow_mul', ← hm]
    refine pow_le_pow_left₀ (norm_nonneg _) (D.norm_prod_map_le_pow_card _ fun a ha ↦ ?_) 2
    calc ‖(ε : ℂ) * w - ε * a‖ ≤ ε * ‖w‖ + ε * ‖a‖ := by
          rw [← mul_sub, norm_mul, Complex.norm_of_nonneg hε.le, ← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hε.le
      _ ≤ ‖w‖ + R := add_le_add (mul_le_of_le_one_left (norm_nonneg _) hε₁) (hRD a ha)
  have hint : Integrable fun w ↦ ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 *
      ((1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π)) := by
    have hcont : Continuous fun w : ℂ ↦ (D.map fun a ↦ (ε : ℂ) * w - ε * a).prod :=
      continuous_multiset_prod _ fun a _ ↦ by fun_prop
    refine ((integrable_add_pow_mul hv hv₀ (hK x D hx hsol hframe hD ε hε hRD) hR
      (2 * m)).div_const (16 * π)).mono'
      ((hcont.norm.pow 2).mul (hv.div_const _)).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (div_nonneg (hv₀ w) (by positivity))),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (hbound w) (div_nonneg (hv₀ w) (by positivity))
  have hB := measurableSet_closedBall (x := (0 : ℂ)) (ε := R + 1)
  rw [← integral_indicator hB, integral_dilatedMeasure (hv.div_const (16 * π))
    (fun w ↦ div_nonneg (hv₀ w) (by positivity)) ε
    ((by fun_prop : Continuous fun W ↦ ‖(newtonPolynomial (fun k ↦ ∫ W, W ^ k ∂μ) m).eval W‖ ^ 2
      ).measurable.indicator hB).stronglyMeasurable]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun w ↦ ?_) hint
    (Eventually.of_forall fun w ↦ ?_)).trans ?_
  · exact smul_nonneg (div_nonneg (hv₀ w) (by positivity))
      (indicator_nonneg (fun _ _ ↦ by positivity) _)
  · rw [smul_eq_mul, mul_comm]
    dsimp only
    rw [← heval w]
    exact mul_le_mul_of_nonneg_right (indicator_le_self' (fun _ _ ↦ by positivity) _)
      (div_nonneg (hv₀ w) (by positivity))
  · simp_rw [mul_div_assoc', integral_div]
    rw [div_le_iff₀ (by positivity)]
    refine (hC x D hx hsol hframe hD ε hε.le hε₁ hRD).trans_eq ?_
    field_simp

/-! ### Convergence to the counting measure of the zeros -/

/-- **Dilated plane vortices converge to the counting measure of their zeros.** For every degree
`m`, radius `R` and accuracy `η > 0` there is `ε₀ > 0` with the following property. Let `x` be a
smooth framed degree-`m` plane vortex with zero divisor `D`, and let `0 < ε ≤ ε₀` with
`ε |a| ≤ R` for every zero `a`. Then for every `1`-Lipschitz `f : ℂ → ℝ` bounded by `1`,

`|∫ f(ε w) (1 - |α(w)|²) / (16π) dw - ∑_{a ∈ D} f(ε a)| ≤ η`,

with the zeros counted with multiplicity: the flux density dilated by `ε` is within `η` of the
counting measure of `ε D` in the bounded-Lipschitz distance. The threshold `ε₀` depends only on
`m`, `R` and `η`, not on the vortex or on the configuration of its zeros. -/
theorem exists_forall_abs_integral_mul_sub_sum_map_le (m : ℕ) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → (∀ a ∈ D, ε * ‖a‖ ≤ R) →
      ∀ f : ℂ → ℝ, LipschitzWith 1 f → (∀ w, |f w| ≤ 1) →
        |(∫ w, (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π) * f (ε * w)) -
          (D.map fun a ↦ f (ε * a)).sum| ≤ η := by
  -- Apply the moment lemma with small tails on the disc of radius `R' + 1`, `R' = max R 0`: the
  -- tails are `O(ε)` and the Newton variance is `O(ε²)`.
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  obtain ⟨δ, hδ, hgen⟩ := exists_forall_abs_integral_sub_sum_roots_le_of_setIntegral_compl_le m
    (R := R' + 1) (by positivity) hη
  obtain ⟨Ct, hCt₀, hCt⟩ := exists_setIntegral_compl_closedBall_le m hR'
  obtain ⟨Cv, hCv₀, hCv⟩ := exists_setIntegral_norm_eval_newtonPolynomial_sq_le m hR'
  refine ⟨min 1 (δ / (Ct + Cv + 1)), by positivity,
    fun x D hx hsol hframe hD ε hε hε₀ hRD f hf hfb ↦ ?_⟩
  have hε₁ : ε ≤ 1 := hε₀.trans (min_le_left _ _)
  have hεδ : (Ct + Cv + 1) * ε ≤ δ := by
    have := hε₀.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hRD' (a : ℂ) (ha : a ∈ D) : ε * ‖a‖ ≤ R' := (hRD a ha).trans (le_max_left R 0)
  obtain ⟨hv, hv₀, -⟩ := continuous_nonneg_integrable_one_sub hx hsol hframe
  obtain ⟨_, hmass, hint, hP⟩ := dilatedMeasure_flux hx hsol hframe hD hε hRD'
  have h := hgen _ hmass hint
    (fun k hk ↦ (hCt x D hx hsol hframe hD ε hε hε₁ hRD' k hk).trans (by nlinarith))
    ((hCv x D hx hsol hframe hD ε hε hε₁ hRD').trans (by nlinarith)) f hf hfb
  rw [hP, roots_multiset_prod_X_sub_C, Multiset.map_map,
    integral_dilatedMeasure (hv.div_const (16 * π)) (fun w ↦ div_nonneg (hv₀ w) (by positivity))
      ε hf.continuous.stronglyMeasurable] at h
  simpa only [smul_eq_mul, Function.comp_def] using h

end Vortex

end TauCeti.Vortex
