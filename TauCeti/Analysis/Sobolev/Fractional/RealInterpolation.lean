/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Basic
public import TauCeti.Analysis.Sobolev.Fractional.Basic
public import TauCeti.Analysis.Sobolev.GraphStep.RealInterpolation
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The real interpolation space of `(Lᵖ, W^{1,p})` is `W^{s,p}`

Let `μ` be an additive Haar measure on a real normed space `E` of finite dimension `d`, let `F` be a
real Banach space and `1 ≤ p < ∞`. For the couple `(Lᵖ(μ; F), W^{1,p}(μ; F))`
(`TauCeti.CompatibleCouple.lpWeakDerivStep`), the translation increments of `f ∈ Lᵖ` are bounded by
the `K`-functional, `‖f(· + h) - f‖ₚ ≤ 2 K(‖h‖, f)`. Integrating this bound against
`‖h‖ ^ -(d + s p)` in polar coordinates turns the Gagliardo–Slobodeckij energy into the `K`-method
norm for the measure `dt / t`:

`[f]_{s,p}ᵖ ≤ 2ᵖ d μ(B(0, 1)) ‖f‖_{s,p}ᵖ`,

where `‖f‖_{s,p} = ‖t ↦ t ^ (-s) K(t, f)‖_{Lᵖ(dt / t)}`
(`TauCeti.slobodeckijEnergy_le_kMethodENorm_lpWeakDerivStep`). Together with the bound of the `Lᵖ`
norm by the `K`-method norm, this gives the continuous inclusion of the real interpolation space
`(Lᵖ, W^{1,p})_{s,p}` in the fractional Sobolev space `W^{s,p}(μ; F)`
(`TauCeti.FractionalSobolev.ofKMethod`).

Conversely, mollification at scale `t` bounds `K(t, f)` by `t ‖f‖ₚ` plus the average of the
increments `‖f(· + h) - f‖ₚ` over `‖h‖ < t`
(`TauCeti.CompatibleCouple.exists_kFunctional_lpWeakDerivStep_fstToSum_le`), and `K(t, f) ≤ ‖f‖ₚ`.
For `0 < s < 1`, Jensen's inequality on each ball and an exchange of the two integrals bound the
`K`-method norm by the fractional Sobolev norm, `‖f‖_{s,p} ≤ A (‖f‖ₚ + [f]_{s,p})`
(`TauCeti.exists_kMethodENorm_lpWeakDerivStep_le`). So the two spaces consist of the same `Lᵖ`
classes, with equivalent norms (`TauCeti.FractionalSobolev.kMethodEquiv`), for every Banach space
`F` and every `1 ≤ p < ∞`, including `p = 1`.

## Main statements

* `TauCeti.slobodeckijEnergy_le_kMethodENorm_lpWeakDerivStep`: the energy bound above.
* `TauCeti.slobodeckijEnergy_lt_top_of_kMethodENorm_lt_top`: an `Lᵖ` class in the real
  interpolation space has finite energy.
* `TauCeti.FractionalSobolev.ofKMethod`: the continuous inclusion
  `(Lᵖ, W^{1,p})_{s,p} → W^{s,p}`, with the norm bound
  `TauCeti.FractionalSobolev.norm_ofKMethod_le`.
* `TauCeti.exists_kMethodENorm_lpWeakDerivStep_le`: the reverse norm bound, and
  `TauCeti.kMethodENorm_lpWeakDerivStep_lt_top_iff`: the two spaces have the same `Lᵖ` classes.
* `TauCeti.FractionalSobolev.toKMethod`, `TauCeti.FractionalSobolev.kMethodEquiv`: the inverse
  inclusion and the resulting isomorphism `(Lᵖ, W^{1,p})_{s,p} ≃ W^{s,p}`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223, Springer,
  1976, §3.1 (the `K`-method).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Chapter 2 (Banach-valued fractional Sobolev spaces) and Appendix C (the real
  method).
* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. **136** (2012), 521–573, §2.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Module Metric Set
open scoped ENNReal NNReal

namespace TauCeti

/-- The radial weight identity behind the energy bound: for `r > 0`, `d ≥ 1` and `k ≥ 0`,
`r ^ (d - 1) (2 k) ^ P / r ^ (d + s P) = 2 ^ P r⁻¹ (r ^ (-s) k) ^ P`. -/
private theorem ofReal_pow_mul_rpow_div_rpow_eq {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 1 ≤ d) (s : ℝ)
    {P : ℝ} (hP : 0 ≤ P) {k : ℝ} (hk : 0 ≤ k) :
    ENNReal.ofReal (r ^ (d - 1)) *
        (ENNReal.ofReal (2 * k) ^ P / ENNReal.ofReal r ^ ((d : ℝ) + s * P)) =
      2 ^ P * (ENNReal.ofReal r⁻¹ * ‖r ^ (-s) * k‖ₑ ^ P) := by
  have hreal : r ^ (d - 1) * ((2 * k) ^ P / r ^ ((d : ℝ) + s * P)) =
      2 ^ P * (r⁻¹ * (r ^ (-s) * k) ^ P) := by
    rw [Real.mul_rpow (by positivity) hk, Real.mul_rpow (by positivity) hk, ← Real.rpow_mul hr.le,
      Real.rpow_add hr, pow_sub₀ _ hr.ne' hd, Real.rpow_natCast, neg_mul, Real.rpow_neg hr.le]
    field_simp
  rw [← ENNReal.ofReal_ofNat 2, Real.eNorm_of_nonneg (by positivity)]
  simp (disch := positivity) only [ENNReal.ofReal_rpow_of_pos, ENNReal.ofReal_rpow_of_nonneg,
    ← ENNReal.ofReal_div_of_pos, ← ENNReal.ofReal_mul, hreal]

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The Gagliardo–Slobodeckij energy is bounded by the `K`-method norm.** For an additive Haar
measure on a space of dimension `d`, `1 ≤ p < ∞` and every order `s`, the energy of `f ∈ Lᵖ(μ; F)`
is at most `2ᵖ d μ(B(0, 1))` times the `p`-th power of its `K`-method norm
`‖t ↦ t ^ (-s) K(t, f)‖_{Lᵖ(dt / t)}` for the couple `(Lᵖ, W^{1,p})`. -/
theorem slobodeckijEnergy_le_kMethodENorm_lpWeakDerivStep (hp : p ≠ ∞) (s : ℝ) (f : Lp F p μ) :
    slobodeckijEnergy μ s p f ≤
      2 ^ p.toReal * (finrank ℝ E * μ (ball 0 1)) *
        (CompatibleCouple.lpWeakDerivStep F μ p).kMethodENorm s p
          ((CompatibleCouple.lpWeakDerivStep F μ p).fstToSum f) ^ p.toReal := by
  set C := CompatibleCouple.lpWeakDerivStep F μ p
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact (slobodeckijEnergy_eq_zero_of_subsingleton hP).trans_le bot_le
  have hd : 1 ≤ finrank ℝ E := Module.finrank_pos
  -- the radial majorant `r ↦ (2 K(r, f)) ^ p / r ^ (d + s p)`
  set K : ℝ → ℝ := fun r ↦ C.kFunctional (max r 0) (C.fstToSum f)
  have hK : Measurable K := Monotone.measurable fun a b hab ↦
    C.kFunctional_mono (le_max_right a 0) (max_le_max_right 0 hab) _
  set σ : ℝ := (finrank ℝ E : ℝ) + s * p.toReal
  set G : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (2 * K r) ^ p.toReal / ENNReal.ofReal r ^ σ
  have hG : Measurable G :=
    ((hK.const_mul 2).ennreal_ofReal.pow_const _).div (measurable_id.ennreal_ofReal.pow_const _)
  have hbound (h : E) :
      eLpNorm (fun x ↦ f (x + h) - f x) p μ ^ p.toReal / ‖h‖ₑ ^ σ ≤ G ‖h‖ := by
    have hKh : K ‖h‖ = C.kFunctional ‖h‖ (C.fstToSum f) := by
      simp only [K, max_eq_left (norm_nonneg h)]
    simp only [G, hKh, ← Measure.enorm_translateLp_sub, ← ofReal_norm]
    gcongr
    exact CompatibleCouple.norm_translateLp_sub_le_kFunctional_lpWeakDerivStep h f
  -- on the ray, the majorant is `2 ^ p` times the `K`-method integrand for `dt / t`
  have hray : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * G r =
      2 ^ p.toReal * (ENNReal.ofReal r⁻¹ *
        ‖r ^ (-s) * C.kFunctional r (C.fstToSum f)‖ₑ ^ p.toReal) := by
    intro r hr
    have hKr : K r = C.kFunctional r (C.fstToSum f) := by simp only [K, max_eq_left (le_of_lt hr)]
    rw [← hKr]
    exact ofReal_pow_mul_rpow_div_rpow_eq hr hd s hP.le (C.kFunctional_nonneg (le_max_right r 0))
  calc slobodeckijEnergy μ s p f
      = ∫⁻ h, eLpNorm (fun x ↦ f (x + h) - f x) p μ ^ p.toReal / ‖h‖ₑ ^ σ ∂μ :=
        slobodeckijEnergy_eq_lintegral_eLpNorm_rpow hp0 hp (Lp.aestronglyMeasurable f)
    _ ≤ ∫⁻ h, G ‖h‖ ∂μ := lintegral_mono hbound
    _ = finrank ℝ E * μ (ball 0 1) *
          ∫⁻ r in Ioi 0, ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * G r :=
        lintegral_fun_norm_addHaar hG
    _ = finrank ℝ E * μ (ball 0 1) * (2 ^ p.toReal *
          ∫⁻ r, ‖r ^ (-s) * C.kFunctional r (C.fstToSum f)‖ₑ ^ p.toReal ∂multHaar)
          := by
        rw [setLIntegral_congr_fun measurableSet_Ioi hray, lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hP.le ENNReal.ofNat_ne_top),
          lintegral_multHaar_eq_setLIntegral]
    _ = _ := by
        rw [lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp
          (CompatibleCouple.aestronglyMeasurable_rpow_neg_mul_kFunctional s _),
          ← CompatibleCouple.kMethodENorm_def]
        ring

/-- **The fractional seminorm is bounded by the `K`-method norm.** For an additive Haar measure on a
space of dimension `d` and `1 ≤ p < ∞`, the seminorm `[f]_{s,p}` of `f ∈ Lᵖ(μ; F)` is at most
`2 (d μ(B(0, 1))) ^ (1 / p)` times its `K`-method norm for the couple `(Lᵖ, W^{1,p})`. -/
theorem slobodeckijEnergy_rpow_one_div_le_kMethodENorm_lpWeakDerivStep (hp : p ≠ ∞) (s : ℝ)
    (f : Lp F p μ) :
    slobodeckijEnergy μ s p f ^ (1 / p.toReal) ≤
      2 * (finrank ℝ E * μ (ball 0 1)) ^ (1 / p.toReal) *
        (CompatibleCouple.lpWeakDerivStep F μ p).kMethodENorm s p
          ((CompatibleCouple.lpWeakDerivStep F μ p).fstToSum f) := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hP' : 0 ≤ 1 / p.toReal := by positivity
  have hcancel (x : ℝ≥0∞) : (x ^ p.toReal) ^ (1 / p.toReal) = x := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hP.ne', ENNReal.rpow_one]
  calc slobodeckijEnergy μ s p f ^ (1 / p.toReal)
      ≤ (2 ^ p.toReal * (finrank ℝ E * μ (ball 0 1)) *
          (CompatibleCouple.lpWeakDerivStep F μ p).kMethodENorm s p
            ((CompatibleCouple.lpWeakDerivStep F μ p).fstToSum f) ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (slobodeckijEnergy_le_kMethodENorm_lpWeakDerivStep hp s f) hP'
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hP', ENNReal.mul_rpow_of_nonneg _ _ hP', hcancel,
          hcancel]

/-- An `Lᵖ` class of finite `K`-method norm for the couple `(Lᵖ, W^{1,p})` has finite
Gagliardo–Slobodeckij energy, for an additive Haar measure and `1 ≤ p < ∞`. -/
theorem slobodeckijEnergy_lt_top_of_kMethodENorm_lt_top (hp : p ≠ ∞) {s : ℝ} {f : Lp F p μ}
    (hf : (CompatibleCouple.lpWeakDerivStep F μ p).kMethodENorm s p
      ((CompatibleCouple.lpWeakDerivStep F μ p).fstToSum f) < ∞) :
    slobodeckijEnergy μ s p f < ∞ := by
  have hP : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  refine (slobodeckijEnergy_le_kMethodENorm_lpWeakDerivStep hp s f).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ?_) (ENNReal.rpow_lt_top_of_nonneg hP hf.ne)
  · exact ENNReal.rpow_lt_top_of_nonneg hP ENNReal.ofNat_ne_top
  · exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top


/-! ### The reverse inclusion -/

section Reverse

omit [CompleteSpace F] in
variable (μ) in
/-- **Jensen's inequality on a ball.** For `t > 0`, the `p`-th power of `t ^ (-s)` times the
average over `B(0, t)` of the translation increments `ω(h) = ‖f(· + h) - f‖ₚ` is at most
`t ^ (-(d + s p)) / μ(B(0, 1))` times `∫_{B(0, t)} ω ^ p`. -/
private theorem ofReal_rpow_neg_mul_setAverage_rpow_le (hp : p ≠ ∞) (s : ℝ) (f : Lp F p μ)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ (-s) * ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ) ^ p.toReal ≤
      ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + s * p.toReal)) / μ.real (ball 0 1)) *
        ∫⁻ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ₑ ^ p.toReal ∂μ := by
  set P := p.toReal
  have hP : 1 ≤ P := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hω : Continuous fun h : E ↦ ‖μ.translateLp p h f - f‖ :=
    ((Measure.continuous_translateLp hp f).sub continuous_const).norm
  have hωP : Continuous fun h : E ↦ ‖μ.translateLp p h f - f‖ ^ P :=
    hω.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hP)
  have hint : IntegrableOn (fun h : E ↦ ‖μ.translateLp p h f - f‖) (ball 0 t) μ :=
    (hω.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 t)).mono_set
      ball_subset_closedBall
  have hintP : IntegrableOn (fun h : E ↦ ‖μ.translateLp p h f - f‖ ^ P) (ball 0 t) μ :=
    (hωP.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 t)).mono_set
      ball_subset_closedBall
  have hjensen : (⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ) ^ P ≤
      ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ^ P ∂μ :=
    (convexOn_rpow hP).map_set_average_le
      (Real.continuous_rpow_const (zero_le_one.trans hP)).continuousOn isClosed_Ici
      (measure_ball_pos μ 0 ht).ne' measure_ball_lt_top.ne
      (.of_forall fun _ ↦ Set.mem_Ici.2 (norm_nonneg _)) hint hintP
  have hA : 0 ≤ ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ :=
    average_nonneg fun _ ↦ norm_nonneg _
  have hμ1 : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have hlint : ∫⁻ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ₑ ^ P ∂μ =
      ENNReal.ofReal (∫ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ^ P ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hintP (.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun h ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
  rw [hlint, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (t ^ (-s) * ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ) ^ P
      = t ^ (-s * P) * (⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ) ^ P := by
        rw [Real.mul_rpow (by positivity) hA, ← Real.rpow_mul ht.le]
    _ ≤ t ^ (-s * P) * ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ^ P ∂μ := by gcongr
    _ = _ := by
        rw [setAverage_eq, smul_eq_mul, μ.addHaar_real_ball_of_pos 0 ht,
          show -((finrank ℝ E : ℝ) + s * P) = -s * P + -(finrank ℝ E : ℝ) by ring,
          Real.rpow_add ht, Real.rpow_neg ht.le (finrank ℝ E : ℝ), Real.rpow_natCast]
        field_simp

omit [MeasurableSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The inner integral of the reverse estimate: for `h ≠ 0`,
`∫_{‖h‖}^∞ t ^ (-σ - 1) dt = ‖h‖ ^ (-σ) / σ`, here with the weight `a / m` and in the form
needed after the exchange of the two integrals. At `h = 0` the weight `a` vanishes. -/
private theorem setLIntegral_Ioi_rpow_mul_indicator_eq {σ m : ℝ} (hσ : 0 < σ) (hm : 0 < m)
    {a : ℝ≥0∞} {h : E} (ha : h = 0 → a = 0) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-σ - 1) / m) *
        {q : ℝ × E | ‖q.2‖ < q.1}.indicator (fun _ ↦ a) (t, h) =
      ENNReal.ofReal ((m * σ)⁻¹) * (a / ‖h‖ₑ ^ σ) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [ha rfl]
  have hh' : 0 < ‖h‖ := norm_pos_iff.2 hh
  have hind (t : ℝ) : ENNReal.ofReal (t ^ (-σ - 1) / m) *
      {q : ℝ × E | ‖q.2‖ < q.1}.indicator (fun _ ↦ a) (t, h) =
        (Ioi ‖h‖).indicator
          (fun t ↦ ENNReal.ofReal (t ^ (-σ - 1)) * (ENNReal.ofReal m⁻¹ * a)) t := by
    by_cases ht : ‖h‖ < t
    · rw [Set.indicator_of_mem (show (t, h) ∈ {q : ℝ × E | ‖q.2‖ < q.1} from ht),
        Set.indicator_of_mem (Set.mem_Ioi.2 ht), div_eq_mul_inv,
        ENNReal.ofReal_mul (Real.rpow_nonneg (hh'.trans ht).le _), mul_assoc]
    · rw [Set.indicator_of_notMem (show (t, h) ∉ {q : ℝ × E | ‖q.2‖ < q.1} from ht),
        Set.indicator_of_notMem (fun h' ↦ ht (Set.mem_Ioi.1 h')), mul_zero]
  simp_rw [hind]
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.2 (Set.Ioi_subset_Ioi hh'.le),
    lintegral_mul_const _ (by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (-σ - 1))),
    lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hh', show -σ - 1 + 1 = -σ by ring,
    neg_div_neg_eq, Real.rpow_neg hh'.le, div_eq_mul_inv a, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg h) hσ.le,
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  calc ENNReal.ofReal ((‖h‖ ^ σ)⁻¹ / σ) * (ENNReal.ofReal m⁻¹ * a)
      = ENNReal.ofReal ((‖h‖ ^ σ)⁻¹ / σ * m⁻¹) * a := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ = ENNReal.ofReal ((m * σ)⁻¹ * (‖h‖ ^ σ)⁻¹) * a := by
        congr 2
        field_simp
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), mul_assoc, mul_comm a]

omit [CompleteSpace F] in
/-- Jensen's inequality on `B(0, t)`, written as an integral over the steps `h` against
`dt / t`, ready for the exchange of the two integrals. -/
private theorem ofReal_inv_mul_rpow_le_lintegral (hp : p ≠ ∞) (s : ℝ) (f : Lp F p μ) {t : ℝ}
    (ht : 0 < t) :
    ENNReal.ofReal t⁻¹ * ENNReal.ofReal
        (t ^ (-s) * ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ) ^ p.toReal ≤
      ∫⁻ h, ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + s * p.toReal) - 1) / μ.real (ball 0 1)) *
        {q : ℝ × E | ‖q.2‖ < q.1}.indicator
          (fun q ↦ ‖μ.translateLp p q.2 f - f‖ₑ ^ p.toReal) (t, h) ∂μ := by
  have hg : Measurable fun h : E ↦ ‖μ.translateLp p h f - f‖ₑ ^ p.toReal :=
    ((Measure.continuous_translateLp hp f).sub continuous_const).eNorm.measurable.pow_const _
  have hind (h : E) : {q : ℝ × E | ‖q.2‖ < q.1}.indicator
      (fun q ↦ ‖μ.translateLp p q.2 f - f‖ₑ ^ p.toReal) (t, h) =
        (ball 0 t).indicator (fun h ↦ ‖μ.translateLp p h f - f‖ₑ ^ p.toReal) h := by
    by_cases hh : ‖h‖ < t
    · rw [Set.indicator_of_mem (show (t, h) ∈ {q : ℝ × E | ‖q.2‖ < q.1} from hh),
        Set.indicator_of_mem (mem_ball_zero_iff.2 hh)]
    · rw [Set.indicator_of_notMem (show (t, h) ∉ {q : ℝ × E | ‖q.2‖ < q.1} from hh),
        Set.indicator_of_notMem (fun h' ↦ hh (mem_ball_zero_iff.1 h'))]
  simp_rw [hind]
  rw [lintegral_const_mul _ (hg.indicator measurableSet_ball),
    lintegral_indicator measurableSet_ball]
  refine (mul_le_mul_right (ofReal_rpow_neg_mul_setAverage_rpow_le μ hp s f ht) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le), Real.rpow_sub ht, Real.rpow_one]
  congr 2
  field_simp

omit [CompleteSpace F] in
/-- **The averaged translation modulus is controlled by the energy.** For `s > 0` and `1 ≤ p < ∞`,
`∫₀^∞ (t ^ (-s) ⨍_{B(0, t)} ‖f(· + h) - f‖ₚ dh) ^ p dt / t ≤ [f]_{s,p}ᵖ / (μ(B(0, 1)) (d + s p))`.
After Jensen's inequality on each ball, exchanging the two integrals leaves
`∫_{‖h‖}^∞ t ^ (-(d + s p) - 1) dt = ‖h‖ ^ (-(d + s p)) / (d + s p)` against `‖f(· + h) - f‖ₚᵖ`. -/
private theorem lintegral_ofReal_rpow_neg_mul_setAverage_rpow_le (hp : p ≠ ∞) {s : ℝ}
    (hs : 0 < s) (f : Lp F p μ) :
    ∫⁻ t, ENNReal.ofReal (t ^ (-s) * ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ) ^
        p.toReal ∂multHaar ≤
      ENNReal.ofReal ((μ.real (ball 0 1) * ((finrank ℝ E : ℝ) + s * p.toReal))⁻¹) *
        slobodeckijEnergy μ s p f := by
  set P := p.toReal
  set σ : ℝ := (finrank ℝ E : ℝ) + s * P
  set m := μ.real (ball (0 : E) 1)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hP : 0 < P := ENNReal.toReal_pos hp0 hp
  have hσ : 0 < σ := by positivity
  have hm : 0 < m := ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  set g : E → ℝ≥0∞ := fun h ↦ ‖μ.translateLp p h f - f‖ₑ ^ P
  have hg : Measurable g :=
    ((Measure.continuous_translateLp hp f).sub continuous_const).eNorm.measurable.pow_const P
  -- the integrand after Jensen's inequality, as a function of the radius and the step
  set G : ℝ → E → ℝ≥0∞ := fun t h ↦
    ENNReal.ofReal (t ^ (-σ - 1) / m) * {q : ℝ × E | ‖q.2‖ < q.1}.indicator (fun q ↦ g q.2) (t, h)
  have hGm : Measurable (Function.uncurry G) :=
    ((measurable_fst.pow_const _).div_const _).ennreal_ofReal.mul
      ((hg.comp measurable_snd).indicator (measurableSet_lt measurable_snd.norm measurable_fst))
  have hle (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) := ofReal_inv_mul_rpow_le_lintegral hp s f ht
  -- the inner integral in `t`, for a fixed step `h`
  have hinner (h : E) : ∫⁻ t in Ioi (0 : ℝ), G t h =
      ENNReal.ofReal ((m * σ)⁻¹) * (eLpNorm (fun x ↦ f (x + h) - f x) p μ ^ P / ‖h‖ₑ ^ σ) := by
    have hgh : g h = eLpNorm (fun x ↦ f (x + h) - f x) p μ ^ P := by
      simp only [g, Measure.enorm_translateLp_sub]
    rw [← hgh]
    refine setLIntegral_Ioi_rpow_mul_indicator_eq (a := g h) hσ hm fun h0 ↦ ?_
    simp only [g, h0, Measure.translateLp_zero, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hP]
  rw [lintegral_multHaar_eq_setLIntegral]
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal t⁻¹ * ENNReal.ofReal
          (t ^ (-s) * ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ) ^ P
      ≤ ∫⁻ t in Ioi 0, ∫⁻ h, G t h ∂μ := setLIntegral_mono' measurableSet_Ioi hle
    _ = ∫⁻ h, (∫⁻ t in Ioi 0, G t h) ∂μ := lintegral_lintegral_swap hGm.aemeasurable
    _ = ∫⁻ h, ENNReal.ofReal ((m * σ)⁻¹) *
          (eLpNorm (fun x ↦ f (x + h) - f x) p μ ^ P / ‖h‖ₑ ^ σ) ∂μ := lintegral_congr hinner
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          slobodeckijEnergy_eq_lintegral_eLpNorm_rpow hp0 hp (Lp.aestronglyMeasurable f)]

/-- The pointwise form of the reverse estimate: if `K(t, f) ≤ B (t ‖f‖ₚ + A(t))`, where `A(t)` is
the average of the increments `‖f(· + h) - f‖ₚ` over `B(0, t)`, then, since also `K(t, f) ≤ ‖f‖ₚ`,
with `B' = max B 1` and `w(t) = t ^ (-s) min 1 t`,
`(t ^ (-s) K(t, f)) ^ p ≤ B' ^ p 2 ^ (p - 1) (w(t) ^ p ‖f‖ₚ ^ p + (t ^ (-s) A(t)) ^ p)`. -/
private theorem enorm_rpow_neg_mul_kFunctional_rpow_le (hp : p ≠ ∞) {s B : ℝ} (f : Lp F p μ)
    {t : ℝ} (ht : 0 < t) (hB : (CompatibleCouple.lpWeakDerivStep F μ p).kFunctional t
        ((CompatibleCouple.lpWeakDerivStep F μ p).fstToSum f) ≤
      B * (t * ‖f‖ + ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ)) :
    ‖t ^ (-s) * (CompatibleCouple.lpWeakDerivStep F μ p).kFunctional t
        ((CompatibleCouple.lpWeakDerivStep F μ p).fstToSum f)‖ₑ ^ p.toReal ≤
      ENNReal.ofReal (max B 1) ^ p.toReal * 2 ^ (p.toReal - 1) *
        (ENNReal.ofReal (t ^ (-s) * min 1 t) ^ p.toReal * ‖f‖ₑ ^ p.toReal +
          ENNReal.ofReal (t ^ (-s) * ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ) ^
            p.toReal) := by
  set C := CompatibleCouple.lpWeakDerivStep F μ p
  set A := ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ
  have hP1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hP : 0 < p.toReal := zero_lt_one.trans_le hP1
  have hA : 0 ≤ A := average_nonneg fun _ ↦ norm_nonneg _
  have hB' : 0 ≤ max B 1 := zero_le_one.trans (le_max_right _ _)
  have hts : 0 ≤ t ^ (-s) := Real.rpow_nonneg ht.le _
  -- for `t ≤ 1` use the hypothesis, for `t ≥ 1` the bound `K(t, f) ≤ ‖f‖ₚ`
  have hK : C.kFunctional t (C.fstToSum f) ≤ max B 1 * (min 1 t * ‖f‖ + A) := by
    rcases le_total t 1 with ht1 | ht1
    · rw [min_eq_right ht1]
      exact hB.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · rw [min_eq_left ht1, one_mul]
      refine (C.kFunctional_fstToSum_le ht.le f).trans ?_
      nlinarith [le_max_right B 1, norm_nonneg f]
  rw [Real.eNorm_of_nonneg (mul_nonneg hts (C.kFunctional_nonneg ht.le))]
  calc ENNReal.ofReal (t ^ (-s) * C.kFunctional t (C.fstToSum f)) ^ p.toReal
      ≤ (ENNReal.ofReal (max B 1) * (ENNReal.ofReal (t ^ (-s) * min 1 t) * ‖f‖ₑ +
          ENNReal.ofReal (t ^ (-s) * A))) ^ p.toReal := by
        gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hB']
        refine ENNReal.ofReal_le_ofReal ?_
        calc t ^ (-s) * C.kFunctional t (C.fstToSum f)
            ≤ t ^ (-s) * (max B 1 * (min 1 t * ‖f‖ + A)) := mul_le_mul_of_nonneg_left hK hts
          _ = _ := by ring
    _ ≤ _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le, mul_assoc]
        gcongr
        refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hP1).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le]

/-- The `p`-th power of the reverse estimate: if `K(t, f) ≤ B (t ‖f‖ₚ + A(t))` for all `t > 0`, then
`‖f‖_{s,p} ^ p ≤ M (‖f‖ₚ ^ p + [f]_{s,p} ^ p)` with
`M = max B 1 ^ p 2 ^ (p - 1) max (c_{s,p} ^ p) ((μ(B(0, 1)) (d + s p))⁻¹)`. -/
private theorem kMethodENorm_lpWeakDerivStep_rpow_le (hp : p ≠ ∞) {s : ℝ} (hs : 0 < s) {B : ℝ}
    (f : Lp F p μ) (hB : ∀ t, 0 < t → (CompatibleCouple.lpWeakDerivStep F μ p).kFunctional t
        ((CompatibleCouple.lpWeakDerivStep F μ p).fstToSum f) ≤
      B * (t * ‖f‖ + ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ)) :
    (CompatibleCouple.lpWeakDerivStep F μ p).kMethodENorm s p
        ((CompatibleCouple.lpWeakDerivStep F μ p).fstToSum f) ^ p.toReal ≤
      ENNReal.ofReal (max B 1) ^ p.toReal * 2 ^ (p.toReal - 1) *
          max (CompatibleCouple.kMethodConst s p ^ p.toReal)
            (ENNReal.ofReal ((μ.real (ball 0 1) * ((finrank ℝ E : ℝ) + s * p.toReal))⁻¹)) *
        (‖f‖ₑ ^ p.toReal + slobodeckijEnergy μ s p f) := by
  set P := p.toReal
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hP1 : 1 ≤ P := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hP : 0 < P := zero_lt_one.trans_le hP1
  have hmin : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (-s) * min 1 t) ^ P := by fun_prop
  have hc : ∫⁻ t, ENNReal.ofReal (t ^ (-s) * min 1 t) ^ P ∂multHaar =
      CompatibleCouple.kMethodConst s p ^ P := by
    rw [CompatibleCouple.kMethodConst_def,
      ← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pos_multHaar] with t ht
    rw [Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (le_min zero_le_one ht.le))]
  rw [CompatibleCouple.kMethodENorm_def, ← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp
    (CompatibleCouple.aestronglyMeasurable_rpow_neg_mul_kFunctional s _)]
  calc _ ≤ ∫⁻ t, ENNReal.ofReal (max B 1) ^ P * 2 ^ (P - 1) *
          (ENNReal.ofReal (t ^ (-s) * min 1 t) ^ P * ‖f‖ₑ ^ P + ENNReal.ofReal
            (t ^ (-s) * ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ) ^ P) ∂multHaar := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_pos_multHaar] with t ht
        exact enorm_rpow_neg_mul_kFunctional_rpow_le hp f ht (hB t ht)
    _ = ENNReal.ofReal (max B 1) ^ P * 2 ^ (P - 1) *
          (CompatibleCouple.kMethodConst s p ^ P * ‖f‖ₑ ^ P + ∫⁻ t, ENNReal.ofReal
            (t ^ (-s) * ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ) ^ P ∂multHaar) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg hP.le ENNReal.ofReal_ne_top)
            (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)),
          lintegral_add_left (hmin.mul_const _), lintegral_mul_const _ hmin, hc]
    _ ≤ ENNReal.ofReal (max B 1) ^ P * 2 ^ (P - 1) *
          (CompatibleCouple.kMethodConst s p ^ P * ‖f‖ₑ ^ P +
            ENNReal.ofReal ((μ.real (ball 0 1) * ((finrank ℝ E : ℝ) + s * P))⁻¹) *
              slobodeckijEnergy μ s p f) := by
        gcongr
        exact lintegral_ofReal_rpow_neg_mul_setAverage_rpow_le hp hs f
    _ ≤ _ := by
        refine ((mul_add _ _ _).trans_le (add_le_add ?_ ?_)).trans_eq (mul_add _ _ _).symm
        · rw [← mul_assoc]
          gcongr
          exact le_max_left _ _
        · rw [← mul_assoc]
          gcongr
          exact le_max_right _ _

/-- **The `K`-method norm is bounded by the fractional Sobolev norm.** For an additive Haar measure
on a finite-dimensional space, `1 ≤ p < ∞` and `0 < s < 1`, there is a constant `A` such that for
every Banach space `F` and every `f ∈ Lᵖ(μ; F)`, the `K`-method norm of `f` for the couple
`(Lᵖ, W^{1,p})` satisfies `‖f‖_{s,p} ≤ A (‖f‖ₚ + [f]_{s,p})`, where `[f]_{s,p}ᵖ` is the
Gagliardo–Slobodeckij energy. This is the reverse of
`TauCeti.slobodeckijEnergy_rpow_one_div_le_kMethodENorm_lpWeakDerivStep`. -/
theorem exists_kMethodENorm_lpWeakDerivStep_le (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    ∃ A : ℝ≥0, ∀ f : Lp F p μ,
      (CompatibleCouple.lpWeakDerivStep F μ p).kMethodENorm s p
          ((CompatibleCouple.lpWeakDerivStep F μ p).fstToSum f) ≤
        A * (‖f‖ₑ + slobodeckijEnergy μ s p f ^ (1 / p.toReal)) := by
  obtain ⟨B, hB⟩ :=
    CompatibleCouple.exists_kFunctional_lpWeakDerivStep_fstToSum_le (F := F) (μ := μ) hp
  set P := p.toReal
  have hP1 : 1 ≤ P := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hP : 0 < P := zero_lt_one.trans_le hP1
  set M : ℝ≥0∞ := ENNReal.ofReal (max (B : ℝ) 1) ^ P * 2 ^ (P - 1) *
    max (CompatibleCouple.kMethodConst s p ^ P)
      (ENNReal.ofReal ((μ.real (ball 0 1) * ((finrank ℝ E : ℝ) + s * P))⁻¹))
  have hM : M ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) (max_ne_top ?_ ENNReal.ofReal_ne_top)
    · exact ENNReal.rpow_ne_top_of_nonneg hP.le ENNReal.ofReal_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg hP.le (CompatibleCouple.kMethodConst_lt_top hs p).ne
  refine ⟨(M ^ (1 / P)).toNNReal, fun f ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hM)]
  have hpow := kMethodENorm_lpWeakDerivStep_rpow_le hp hs.1 f fun t ht ↦ hB f ht
  -- `‖f‖ₚ ^ p + [f]_{s,p} ^ p ≤ (‖f‖ₚ + [f]_{s,p}) ^ p`, then take `p`-th roots
  have hroot : ‖f‖ₑ ^ P + slobodeckijEnergy μ s p f ≤
      (‖f‖ₑ + slobodeckijEnergy μ s p f ^ (1 / P)) ^ P := by
    refine le_of_eq_of_le ?_ (ENNReal.add_rpow_le_rpow_add _ _ hP1)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hP.ne', ENNReal.rpow_one]
  calc (CompatibleCouple.lpWeakDerivStep F μ p).kMethodENorm s p
        ((CompatibleCouple.lpWeakDerivStep F μ p).fstToSum f)
      = ((CompatibleCouple.lpWeakDerivStep F μ p).kMethodENorm s p
          ((CompatibleCouple.lpWeakDerivStep F μ p).fstToSum f) ^ P) ^ (1 / P) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hP.ne', ENNReal.rpow_one]
    _ ≤ (M * (‖f‖ₑ + slobodeckijEnergy μ s p f ^ (1 / P)) ^ P) ^ (1 / P) :=
        ENNReal.rpow_le_rpow (hpow.trans (by gcongr)) (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hP.ne', ENNReal.rpow_one]

/-- **The real interpolation space of `(Lᵖ, W^{1,p})` is `W^{s,p}`.** For an additive Haar measure,
`1 ≤ p < ∞` and `0 < s < 1`, an `Lᵖ` class has finite `K`-method norm for the couple
`(Lᵖ, W^{1,p})` exactly when its Gagliardo–Slobodeckij energy is finite. -/
theorem kMethodENorm_lpWeakDerivStep_lt_top_iff (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1)
    {f : Lp F p μ} :
    (CompatibleCouple.lpWeakDerivStep F μ p).kMethodENorm s p
        ((CompatibleCouple.lpWeakDerivStep F μ p).fstToSum f) < ∞ ↔
      slobodeckijEnergy μ s p f < ∞ := by
  refine ⟨slobodeckijEnergy_lt_top_of_kMethodENorm_lt_top hp, fun hf ↦ ?_⟩
  obtain ⟨A, hA⟩ := exists_kMethodENorm_lpWeakDerivStep_le (F := F) (μ := μ) hp hs
  refine (hA f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2
    ⟨eNorm_lt_top, ENNReal.rpow_lt_top_of_nonneg (by positivity) hf.ne⟩))

end Reverse

namespace FractionalSobolev

open CompatibleCouple

private theorem slobodeckijEnergy_sumSpaceEmbed_lt_top (hp : p ≠ ∞) {s : ℝ}
    (u : (lpWeakDerivStep F μ p).KMethodSpace s p) :
    slobodeckijEnergy μ s p ((lpWeakDerivStep F μ p).sumSpaceEmbed (KMethodSpace.toSumₗ u)) < ∞ :=
  slobodeckijEnergy_lt_top_of_kMethodENorm_lt_top hp <| by
    rw [fstToSum_sumSpaceEmbed_lpWeakDerivStep]
    exact mem_kMethod_iff.1 (KMethodSpace.toSumₗ_mem u)

private theorem norm_mk_sumSpaceEmbed_le (hp : p ≠ ∞) {s : ℝ}
    (u : (lpWeakDerivStep F μ p).KMethodSpace s p) :
    ‖mk (𝕜 := ℝ) hp _ (slobodeckijEnergy_sumSpaceEmbed_lt_top hp u)‖ ≤
      ((CompatibleCouple.kMethodConst s p).toReal⁻¹ +
        2 * ((finrank ℝ E * μ (ball 0 1)) ^ (1 / p.toReal)).toReal) * ‖u‖ := by
  set f := (lpWeakDerivStep F μ p).sumSpaceEmbed (KMethodSpace.toSumₗ u)
  have hfu : (lpWeakDerivStep F μ p).fstToSum f = KMethodSpace.toSumₗ u :=
    fstToSum_sumSpaceEmbed_lpWeakDerivStep _
  have hA : (finrank ℝ E * μ (ball 0 1)) ^ (1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne)
  have hLp : ‖f‖ ≤ (CompatibleCouple.kMethodConst s p).toReal⁻¹ * ‖u‖ := by
    rw [← norm_lpWeakDerivStep_fstToSum, hfu]
    exact KMethodSpace.norm_toSumₗ_le u
  have hE : (slobodeckijEnergy μ s p f ^ (1 / p.toReal)).toReal ≤
      2 * ((finrank ℝ E * μ (ball 0 1)) ^ (1 / p.toReal)).toReal * ‖u‖ := by
    have h := slobodeckijEnergy_rpow_one_div_le_kMethodENorm_lpWeakDerivStep hp s f
    rw [hfu, ← KMethodSpace.ofReal_norm] at h
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal hA]
  rw [norm_eq hp, toLp_mk, add_mul]
  exact add_le_add hLp hE

variable (F μ) in
/-- **The real interpolation space of `(Lᵖ, W^{1,p})` embeds in `W^{s,p}`.** For an additive Haar
measure on a space of dimension `d` and `1 ≤ p < ∞`, an element of `(Lᵖ, W^{1,p})_{s,p}` is an `Lᵖ`
class of finite Gagliardo–Slobodeckij energy, and the inclusion is bounded:
`‖f‖ₚ + [f]_{s,p} ≤ (c_{s,p}⁻¹ + 2 (d μ(B(0, 1))) ^ (1 / p)) ‖f‖_{s,p}`
(`TauCeti.FractionalSobolev.norm_ofKMethod_le`), where `c_{s,p}` is
`TauCeti.CompatibleCouple.kMethodConst`. -/
def ofKMethod (hp : p ≠ ∞) (s : ℝ) :
    (lpWeakDerivStep F μ p).KMethodSpace s p →L[ℝ] FractionalSobolev ℝ F μ s p :=
  LinearMap.mkContinuous
    { toFun u := mk hp _ (slobodeckijEnergy_sumSpaceEmbed_lt_top hp u)
      map_add' u v := ext <| by simp only [toLp_mk, map_add]
      map_smul' c u := ext <| by simp only [toLp_mk, map_smul, RingHom.id_apply] }
    _ (norm_mk_sumSpaceEmbed_le hp)

/-- The `Lᵖ` class of the image of `u` under `TauCeti.FractionalSobolev.ofKMethod` is `u`, viewed in
the ambient space `Lᵖ(μ; F)` of the couple. -/
@[simp]
theorem toLp_ofKMethod (hp : p ≠ ∞) {s : ℝ} (u : (lpWeakDerivStep F μ p).KMethodSpace s p) :
    toLp ℝ F μ s p (ofKMethod F μ hp s u) =
      (lpWeakDerivStep F μ p).sumSpaceEmbed (KMethodSpace.toSumₗ u) :=
  toLp_mk hp _ _

/-- The norm bound for the inclusion `(Lᵖ, W^{1,p})_{s,p} → W^{s,p}`. -/
theorem norm_ofKMethod_le (hp : p ≠ ∞) {s : ℝ} (u : (lpWeakDerivStep F μ p).KMethodSpace s p) :
    ‖ofKMethod F μ hp s u‖ ≤
      ((CompatibleCouple.kMethodConst s p).toReal⁻¹ +
        2 * ((finrank ℝ E * μ (ball 0 1)) ^ (1 / p.toReal)).toReal) * ‖u‖ :=
  norm_mk_sumSpaceEmbed_le hp u

/-- The `Lᵖ` class of an element of `W^{s,p}` lies in the real interpolation space of
`(Lᵖ, W^{1,p})`. -/
private theorem fstToSum_toLp_mem_kMethod (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (u : FractionalSobolev ℝ F μ s p) :
    (lpWeakDerivStep F μ p).fstToSum (toLp ℝ F μ s p u) ∈ (lpWeakDerivStep F μ p).kMethod s p :=
  mem_kMethod_iff.2 <| (kMethodENorm_lpWeakDerivStep_lt_top_iff hp hs).2 <|
    (mem_range_toLp_iff hp).1 ⟨u, rfl⟩

variable (F μ) in
/-- **`W^{s,p}` embeds in the real interpolation space of `(Lᵖ, W^{1,p})`.** For an additive Haar
measure, `1 ≤ p < ∞` and `0 < s < 1`, the `Lᵖ` class of an element of the fractional Sobolev space
`W^{s,p}(μ; F)` lies in `(Lᵖ, W^{1,p})_{s,p}`, and the inclusion is bounded
(`TauCeti.exists_kMethodENorm_lpWeakDerivStep_le`). It is the inverse of
`TauCeti.FractionalSobolev.ofKMethod` (`TauCeti.FractionalSobolev.kMethodEquiv`). -/
def toKMethod (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    FractionalSobolev ℝ F μ s p →L[ℝ] (lpWeakDerivStep F μ p).KMethodSpace s p :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := KMethodSpace.mk _ (fstToSum_toLp_mem_kMethod hp hs u)
      map_add' u v := KMethodSpace.ext <| by simp only [KMethodSpace.toSumₗ_mk, map_add]
      map_smul' c u := KMethodSpace.ext <| by
        simp only [KMethodSpace.toSumₗ_mk, map_smul, RingHom.id_apply] } <| by
    obtain ⟨A, hA⟩ := exists_kMethodENorm_lpWeakDerivStep_le (F := F) (μ := μ) hp hs
    refine ⟨A, fun u ↦ ?_⟩
    have hE : slobodeckijEnergy μ s p (toLp ℝ F μ s p u) ^ (1 / p.toReal) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity)
        ((mem_range_toLp_iff hp).1 ⟨u, rfl⟩).ne
    simp only [LinearMap.coe_mk, AddHom.coe_mk, KMethodSpace.norm_mk, norm_eq hp u]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((hA _).trans_eq ?_)
    rw [ENNReal.ofReal_mul A.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_add (norm_nonneg _) ENNReal.toReal_nonneg, ofReal_norm,
      ENNReal.ofReal_toReal hE]

/-- The image of `u` under `TauCeti.FractionalSobolev.toKMethod` is the `Lᵖ` class of `u`, viewed in
the sum space of the couple `(Lᵖ, W^{1,p})`. -/
theorem toSumₗ_toKMethod (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (u : FractionalSobolev ℝ F μ s p) :
    KMethodSpace.toSumₗ (toKMethod F μ hp hs u) =
      (lpWeakDerivStep F μ p).fstToSum (toLp ℝ F μ s p u) :=
  KMethodSpace.toSumₗ_mk _ _

variable (F μ) in
/-- **The real interpolation space of `(Lᵖ, W^{1,p})` is `W^{s,p}`.** For an additive Haar measure
on a finite-dimensional space, `1 ≤ p < ∞` and `0 < s < 1`, the `K`-method space
`(Lᵖ(μ; F), W^{1,p}(μ; F))_{s,p}` and the fractional Sobolev space `W^{s,p}(μ; F)` consist of the
same `Lᵖ` classes, with equivalent norms, for every Banach space `F`, including `p = 1`. -/
def kMethodEquiv (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    (lpWeakDerivStep F μ p).KMethodSpace s p ≃L[ℝ] FractionalSobolev ℝ F μ s p :=
  .ofContinuousLinearMap (ofKMethod F μ hp s) (toKMethod F μ hp hs)
    (ContinuousLinearMap.ext fun u ↦ ext <| by
      rw [ContinuousLinearMap.comp_apply, toLp_ofKMethod, toSumₗ_toKMethod,
        sumSpaceEmbed_fstToSum, lpWeakDerivStep_embed₀, ContinuousLinearMap.id_apply])
    (ContinuousLinearMap.ext fun u ↦ KMethodSpace.ext <| by
      rw [ContinuousLinearMap.comp_apply, toSumₗ_toKMethod, toLp_ofKMethod,
        fstToSum_sumSpaceEmbed_lpWeakDerivStep, ContinuousLinearMap.id_apply])

@[simp]
theorem kMethodEquiv_apply (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (u : (lpWeakDerivStep F μ p).KMethodSpace s p) :
    kMethodEquiv F μ hp hs u = ofKMethod F μ hp s u :=
  (rfl)

@[simp]
theorem kMethodEquiv_symm_apply (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (u : FractionalSobolev ℝ F μ s p) :
    (kMethodEquiv F μ hp hs).symm u = toKMethod F μ hp hs u :=
  (rfl)

end FractionalSobolev

end TauCeti
