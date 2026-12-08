/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Basic
public import TauCeti.Analysis.Sobolev.Fractional.Basic
public import TauCeti.Analysis.Sobolev.GraphStep.RealInterpolation
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# The real interpolation space of `(Lᵖ, W^{1,p})` and `W^{1,p}` embed in `W^{s,p}`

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
(`TauCeti.FractionalSobolev.ofKMethod`), for every Banach space `F` and every `1 ≤ p < ∞`,
including `p = 1`.

On the intersection `W^{1,p}` of the couple, the interpolation inequality
`‖f‖_{s,p} ≤ c_{s,p} ‖f‖ₚ ^ (1 - s) ‖u‖_{W^{1,p}} ^ s` of the `K`-method turns this energy bound
into the fractional Gagliardo-type inequality

`[f]_{s,p} ≤ 2 (d μ(B(0, 1))) ^ (1 / p) c_{s,p} ‖f‖ₚ ^ (1 - s) ‖u‖_{W^{1,p}} ^ s`

for the field `f` of `u ∈ W^{1,p}(μ; F)`, and hence, for `0 < s < 1`, into the continuous
inclusion `W^{1,p}(μ; F) → W^{s,p}(μ; F)` (`TauCeti.FractionalSobolev.ofWeakDerivStep`).

## Main statements

* `TauCeti.slobodeckijEnergy_le_kMethodENorm_lpWeakDerivStep`: the energy bound above.
* `TauCeti.slobodeckijEnergy_lt_top_of_kMethodENorm_lt_top`: an `Lᵖ` class in the real
  interpolation space has finite energy.
* `TauCeti.FractionalSobolev.ofKMethod`: the continuous inclusion
  `(Lᵖ, W^{1,p})_{s,p} → W^{s,p}`, with the norm bound
  `TauCeti.FractionalSobolev.norm_ofKMethod_le`.
* `TauCeti.slobodeckijEnergy_topBaseL_rpow_one_div_le`: the Gagliardo-type inequality above.
* `TauCeti.FractionalSobolev.ofWeakDerivStep`: the continuous inclusion `W^{1,p} → W^{s,p}`,
  with the norm bound `TauCeti.FractionalSobolev.norm_ofWeakDerivStep_le`.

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
open scoped ENNReal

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

omit [BorelSpace E] [Fact (1 ≤ p)] in
/-- The constant `(d μ(B(0, 1))) ^ (1 / p)` of the energy bounds is finite. -/
private theorem finrank_mul_measure_ball_rpow_ne_top :
    (finrank ℝ E * μ (ball 0 1)) ^ (1 / p.toReal) ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne)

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

/-- **The fractional energy of a Sobolev function.** For an additive Haar measure on a space of
dimension `d` and `1 ≤ p < ∞`, the field `f` of `u ∈ W^{1,p}(μ; F)` satisfies the interpolation
inequality

`[f]_{s,p} ≤ 2 (d μ(B(0, 1))) ^ (1 / p) c_{s,p} ‖f‖ₚ ^ (1 - s) ‖u‖_{W^{1,p}} ^ s`,

where `c_{s,p}` is `TauCeti.CompatibleCouple.kMethodConst`. -/
theorem slobodeckijEnergy_topBaseL_rpow_one_div_le (hp : p ≠ ∞) (s : ℝ)
    (u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))) :
    slobodeckijEnergy μ s p (WeakDerivStep.topBaseL _ u) ^ (1 / p.toReal) ≤
      2 * (finrank ℝ E * μ (ball 0 1)) ^ (1 / p.toReal) * CompatibleCouple.kMethodConst s p *
        ENNReal.ofReal (‖WeakDerivStep.topBaseL _ u‖ ^ (1 - s) * ‖u‖ ^ s) := by
  rw [mul_assoc _ (CompatibleCouple.kMethodConst s p)]
  refine (slobodeckijEnergy_rpow_one_div_le_kMethodENorm_lpWeakDerivStep hp s _).trans ?_
  gcongr
  exact CompatibleCouple.kMethodENorm_fstToSum_le_rpow_mul_rpow
    (CompatibleCouple.fstToSum_topBaseL_lpWeakDerivStep u)

/-- For an additive Haar measure, `1 ≤ p < ∞` and `0 < s < 1`, the field of a function in
`W^{1,p}(μ; F)` has finite Gagliardo–Slobodeckij energy. -/
theorem slobodeckijEnergy_topBaseL_lt_top (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))) :
    slobodeckijEnergy μ s p (WeakDerivStep.topBaseL _ u) < ∞ :=
  slobodeckijEnergy_lt_top_of_kMethodENorm_lt_top hp <|
    (CompatibleCouple.kMethodENorm_fstToSum_le_rpow_mul_rpow
      (CompatibleCouple.fstToSum_topBaseL_lpWeakDerivStep u)).trans_lt <|
      ENNReal.mul_lt_top (CompatibleCouple.kMethodConst_lt_top hs p) ENNReal.ofReal_lt_top

namespace FractionalSobolev

open CompatibleCouple

private theorem norm_mk_topBaseL_le (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))) :
    ‖mk (𝕜 := ℝ) hp _ (slobodeckijEnergy_topBaseL_lt_top hp hs u)‖ ≤
      (1 + 2 * ((finrank ℝ E * μ (ball 0 1)) ^ (1 / p.toReal)).toReal *
        (kMethodConst s p).toReal) * ‖u‖ := by
  set f := WeakDerivStep.topBaseL _ u
  have hf : ‖f‖ ≤ ‖u‖ := (WeakDerivStep.norm_topBaseL _ u).trans_le (WeakDerivStep.norm_prev_le _ u)
  have hA := finrank_mul_measure_ball_rpow_ne_top (μ := μ) (p := p)
  have hfu : ‖f‖ ^ (1 - s) * ‖u‖ ^ s ≤ ‖u‖ := by
    calc ‖f‖ ^ (1 - s) * ‖u‖ ^ s ≤ ‖u‖ ^ (1 - s) * ‖u‖ ^ s := by
          gcongr
          linarith [hs.2]
      _ = ‖u‖ := by rw [← Real.rpow_add' (norm_nonneg u) (by simp), sub_add_cancel, Real.rpow_one]
  have hE : (slobodeckijEnergy μ s p f ^ (1 / p.toReal)).toReal ≤
      2 * ((finrank ℝ E * μ (ball 0 1)) ^ (1 / p.toReal)).toReal * (kMethodConst s p).toReal *
        ‖u‖ := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((slobodeckijEnergy_topBaseL_rpow_one_div_le hp s u).trans ?_)
    calc 2 * (finrank ℝ E * μ (ball 0 1)) ^ (1 / p.toReal) * kMethodConst s p *
          ENNReal.ofReal (‖f‖ ^ (1 - s) * ‖u‖ ^ s) ≤
          2 * (finrank ℝ E * μ (ball 0 1)) ^ (1 / p.toReal) * kMethodConst s p *
            ENNReal.ofReal ‖u‖ := by gcongr
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hA,
          ENNReal.ofReal_toReal (kMethodConst_lt_top hs p).ne]
  rw [norm_eq hp, toLp_mk, add_mul, one_mul]
  exact add_le_add hf hE

variable (F μ) in
/-- **`W^{1,p}` embeds in `W^{s,p}`.** For an additive Haar measure on a space of dimension `d`,
`1 ≤ p < ∞` and `0 < s < 1`, a function in `W^{1,p}(μ; F)` has finite Gagliardo–Slobodeckij
energy, and the inclusion is bounded:
`‖f‖ₚ + [f]_{s,p} ≤ (1 + 2 (d μ(B(0, 1))) ^ (1 / p) c_{s,p}) ‖u‖_{W^{1,p}}`
(`TauCeti.FractionalSobolev.norm_ofWeakDerivStep_le`), where `f` is the field of `u` and
`c_{s,p}` is `TauCeti.CompatibleCouple.kMethodConst`. -/
def ofWeakDerivStep (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))) →L[ℝ]
      FractionalSobolev ℝ F μ s p :=
  LinearMap.mkContinuous
    { toFun u := mk hp _ (slobodeckijEnergy_topBaseL_lt_top hp hs u)
      map_add' u v := ext <| by simp only [toLp_mk, map_add]
      map_smul' c u := ext <| by simp only [toLp_mk, map_smul, RingHom.id_apply] }
    _ (norm_mk_topBaseL_le hp hs)

/-- The `Lᵖ` class of the image of `u` under `TauCeti.FractionalSobolev.ofWeakDerivStep` is the
field of `u`. -/
-- Not `@[simp]`: `simp` rewrites the coercion of `⊤ : Opens E` inside the type of `u`
-- (`TopologicalSpace.Opens.coe_top`), so the left-hand side is not in simp normal form.
theorem toLp_ofWeakDerivStep (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))) :
    toLp ℝ F μ s p (ofWeakDerivStep F μ hp hs u) = WeakDerivStep.topBaseL _ u :=
  toLp_mk hp _ _

/-- The norm bound for the inclusion `W^{1,p} → W^{s,p}`. -/
theorem norm_ofWeakDerivStep_le (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))) :
    ‖ofWeakDerivStep F μ hp hs u‖ ≤
      (1 + 2 * ((finrank ℝ E * μ (ball 0 1)) ^ (1 / p.toReal)).toReal *
        (kMethodConst s p).toReal) * ‖u‖ :=
  norm_mk_topBaseL_le hp hs u

private theorem slobodeckijEnergy_sumSpaceEmbed_lt_top (hp : p ≠ ∞) {s : ℝ}
    (u : (lpWeakDerivStep F μ p).KMethodSpace s p) :
    slobodeckijEnergy μ s p ((lpWeakDerivStep F μ p).sumSpaceEmbed (KMethodSpace.toSumₗ u)) < ∞ :=
  slobodeckijEnergy_lt_top_of_kMethodENorm_lt_top hp <| by
    rw [fstToSum_sumSpaceEmbed_lpWeakDerivStep]
    exact mem_kMethod_iff.1 (KMethodSpace.toSumₗ_mem u)

private theorem norm_mk_sumSpaceEmbed_le (hp : p ≠ ∞) {s : ℝ}
    (u : (lpWeakDerivStep F μ p).KMethodSpace s p) :
    ‖mk (𝕜 := ℝ) hp _ (slobodeckijEnergy_sumSpaceEmbed_lt_top hp u)‖ ≤
      ((kMethodConst s p).toReal⁻¹ +
        2 * ((finrank ℝ E * μ (ball 0 1)) ^ (1 / p.toReal)).toReal) * ‖u‖ := by
  set f := (lpWeakDerivStep F μ p).sumSpaceEmbed (KMethodSpace.toSumₗ u)
  have hfu : (lpWeakDerivStep F μ p).fstToSum f = KMethodSpace.toSumₗ u :=
    fstToSum_sumSpaceEmbed_lpWeakDerivStep _
  have hA := finrank_mul_measure_ball_rpow_ne_top (μ := μ) (p := p)
  have hLp : ‖f‖ ≤ (kMethodConst s p).toReal⁻¹ * ‖u‖ := by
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
      ((kMethodConst s p).toReal⁻¹ +
        2 * ((finrank ℝ E * μ (ball 0 1)) ^ (1 / p.toReal)).toReal) * ‖u‖ :=
  norm_mk_sumSpaceEmbed_le hp u

end FractionalSobolev

end TauCeti
