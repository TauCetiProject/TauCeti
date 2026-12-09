/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Basic
public import TauCeti.Analysis.Sobolev.Fractional.Basic
public import TauCeti.Analysis.Sobolev.GraphStep.RealInterpolation
import TauCeti.Analysis.Sobolev.Fractional.Average
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# The real interpolation space of `(Lᵖ, W^{1,p})` is `W^{s,p}`

Let `μ` be an additive Haar measure on a real normed space `E` of finite dimension `d`, let `F` be a
real Banach space, `1 ≤ p < ∞` and `0 < s < 1`. This file identifies the real interpolation space
`(Lᵖ(μ; F), W^{1,p}(μ; F))_{s,p}` of the `K`-method
(`TauCeti.CompatibleCouple.lpWeakDerivStep`) with the fractional Sobolev space `W^{s,p}(μ; F)`,
with equivalent norms, including `p = 1`.

**The inclusion `(Lᵖ, W^{1,p})_{s,p} ⊆ W^{s,p}`.** The translation increments of `f ∈ Lᵖ` are
bounded by the `K`-functional, `‖f(· + h) - f‖ₚ ≤ 2 K(‖h‖, f)`. Integrating this bound against
`‖h‖ ^ -(d + s p)` in polar coordinates turns the Gagliardo–Slobodeckij energy into the `K`-method
norm for the measure `dt / t`:

`[f]_{s,p}ᵖ ≤ 2ᵖ d μ(B(0, 1)) ‖f‖_{s,p}ᵖ`,

where `‖f‖_{s,p} = ‖t ↦ t ^ (-s) K(t, f)‖_{Lᵖ(dt / t)}`
(`TauCeti.slobodeckijEnergy_le_kMethodENorm_lpWeakDerivStep`). Together with the bound of the `Lᵖ`
norm by the `K`-method norm, this gives the continuous inclusion
`TauCeti.FractionalSobolev.ofKMethod`, which needs no condition on `s`.

**The inclusion `W^{s,p} ⊆ (Lᵖ, W^{1,p})_{s,p}`.** Mollifying at scale `t` bounds the
`K`-functional by the average translation modulus,
`K(t, f) ≤ B (t ‖f‖ₚ + ⨍_{B(0, t)} ‖f(· + h) - f‖ₚ dh)`, and `K(t, f) ≤ ‖f‖ₚ` at every scale. So
`K(t, f)` is at most a multiple of `min(1, t) ‖f‖ₚ` plus a multiple of the average modulus. The
first term has `K`-method norm `c_{s,p} ‖f‖ₚ` for `0 < s < 1`, and the `Lᵖ(dt / t)` norm of
`t ^ (-s)` times the average modulus is bounded by the fractional seminorm `[f]_{s,p}`. Hence

`‖f‖_{s,p} ≤ A (‖f‖ₚ + [f]_{s,p})`

for a constant `A` (`TauCeti.exists_kMethodENorm_lpWeakDerivStep_le`), which gives the bounded
inverse `TauCeti.FractionalSobolev.toKMethod`.

On the intersection `W^{1,p}` of the couple, the interpolation inequality
`‖f‖_{s,p} ≤ c_{s,p} ‖f‖ₚ ^ (1 - s) ‖u‖_{W^{1,p}} ^ s` of the `K`-method turns the energy bound
above into the fractional Gagliardo-type inequality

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
* `TauCeti.exists_kMethodENorm_lpWeakDerivStep_le`: the `K`-method norm is bounded by the
  fractional Sobolev norm for `0 < s < 1`.
* `TauCeti.fstToSum_mem_kMethod_lpWeakDerivStep_iff`: an `Lᵖ` class lies in
  `(Lᵖ, W^{1,p})_{s,p}` exactly when its energy is finite.
* `TauCeti.FractionalSobolev.toKMethod`: the continuous inclusion
  `W^{s,p} → (Lᵖ, W^{1,p})_{s,p}`, inverse to `TauCeti.FractionalSobolev.ofKMethod`.
* `TauCeti.FractionalSobolev.kMethodEquiv`: the isomorphism of Banach spaces
  `(Lᵖ, W^{1,p})_{s,p} ≃ W^{s,p}`.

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

omit [CompleteSpace F] in
/-- The `Lᵖ(dt/t)` norm of `t ↦ t^(-s)` times the lower ball-average translation modulus is
bounded by a multiple of the fractional seminorm, in every dimension. -/
private theorem exists_eLpNorm_rpow_neg_mul_setLAverage_translateLp_sub_le (hp : p ≠ ∞) {s : ℝ}
    (hs : 0 < s) :
    ∃ D : ℝ≥0, ∀ f : Lp F p μ,
      eLpNorm (fun t : ℝ ↦ ‖t ^ (-s)‖ₑ *
          ⨍⁻ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ₑ ∂μ) p multHaar ≤
        D * slobodeckijEnergy μ s p f ^ (1 / p.toReal) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- in dimension zero every translation is trivial
    refine ⟨0, fun f ↦ le_of_eq ?_⟩
    simp only [Subsingleton.elim _ (0 : E), Measure.translateLp_zero, sub_self, eNorm_zero,
      laverage_zero, mul_zero, eLpNorm_fun_zero, ENNReal.coe_zero, zero_mul]
  · have hσ : 0 < (finrank ℝ E : ℝ) + s * p.toReal :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
        (mul_pos hs (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp))
    set D₀ := (ENNReal.ofReal ((finrank ℝ E : ℝ) + s * p.toReal)⁻¹ / μ (ball 0 1)) ^
      (1 / p.toReal)
    have hfin : D₀ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.div_ne_top ENNReal.ofReal_ne_top (measure_ball_pos μ 0 one_pos).ne')
    refine ⟨D₀.toNNReal, fun f ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hfin]
    exact eLpNorm_rpow_neg_mul_setLAverage_translateLp_sub_le hp hσ f

/-- The pointwise form of the bound `K(t, f) ≤ c min(1, t) ‖f‖ₚ + B ω(t)`, `c = max 1 B`, from
`K(t, f) ≤ ‖f‖ₚ` for `t ≥ 1` and the mollification bound `K(t, f) ≤ B (t ‖f‖ₚ + ω(t))` for
`t ≤ 1`, where `ω(t)` is the average translation modulus over `B(0, t)`. -/
private theorem enorm_rpow_neg_mul_kFunctional_lpWeakDerivStep_le {s t : ℝ} (ht : 0 < t)
    {B : ℝ≥0} {f : Lp F p μ}
    (hB : (CompatibleCouple.lpWeakDerivStep F μ p).kFunctional t
        ((CompatibleCouple.lpWeakDerivStep F μ p).fstToSum f) ≤
      B * (t * ‖f‖ + ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ)) :
    ‖t ^ (-s) * (CompatibleCouple.lpWeakDerivStep F μ p).kFunctional t
        ((CompatibleCouple.lpWeakDerivStep F μ p).fstToSum f)‖ₑ ≤
      ENNReal.ofReal (max 1 B) * ‖f‖ₑ * ‖t ^ (-s) * min 1 t‖ₑ +
        B * (‖t ^ (-s)‖ₑ * ⨍⁻ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ₑ ∂μ) := by
  set C := CompatibleCouple.lpWeakDerivStep F μ p
  set c : ℝ := max 1 B
  have hts : 0 ≤ t ^ (-s) := Real.rpow_nonneg ht.le _
  set Av := ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ
  have hAv : 0 ≤ Av := average_nonneg fun _ ↦ norm_nonneg _
  have hK : C.kFunctional t (C.fstToSum f) ≤ c * ‖f‖ * min 1 t + B * Av := by
    rcases le_total t 1 with h | h
    · calc C.kFunctional t (C.fstToSum f)
          ≤ B * (t * ‖f‖) + B * Av := hB.trans_eq (mul_add _ _ _)
        _ ≤ c * (t * ‖f‖) + B * Av := by
            gcongr
            exact le_max_right _ _
        _ = c * ‖f‖ * min 1 t + B * Av := by rw [min_eq_right h]; ring
    · calc C.kFunctional t (C.fstToSum f)
          ≤ 1 * ‖f‖ := (C.kFunctional_fstToSum_le ht.le f).trans_eq (one_mul _).symm
        _ ≤ c * ‖f‖ := by
            gcongr
            exact le_max_left _ _
        _ ≤ c * ‖f‖ * min 1 t + B * Av := by
            rw [min_eq_left h, mul_one]
            exact le_add_of_nonneg_right (mul_nonneg B.coe_nonneg hAv)
  have hreal : t ^ (-s) * C.kFunctional t (C.fstToSum f) ≤
      c * ‖f‖ * (t ^ (-s) * min 1 t) + B * (t ^ (-s) * Av) :=
    (mul_le_mul_of_nonneg_left hK hts).trans_eq (by ring)
  have hAvω : ENNReal.ofReal Av ≤ ⨍⁻ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ₑ ∂μ := by
    have h := enorm_setAverage_le_setLAverage μ (fun h ↦ ‖μ.translateLp p h f - f‖) (ball 0 t)
    simp only [eNorm_norm] at h
    rw [← Real.eNorm_of_nonneg hAv]
    exact h
  have hm : 0 ≤ t ^ (-s) * min 1 t := mul_nonneg hts (le_min zero_le_one ht.le)
  rw [Real.eNorm_of_nonneg hts, Real.eNorm_of_nonneg hm,
    Real.eNorm_of_nonneg (mul_nonneg hts (C.kFunctional_nonneg ht.le)), ← ofReal_norm f,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_coe_nnreal]
  calc ENNReal.ofReal (t ^ (-s) * C.kFunctional t (C.fstToSum f))
      ≤ ENNReal.ofReal (c * ‖f‖ * (t ^ (-s) * min 1 t)) +
          ENNReal.ofReal B * ENNReal.ofReal (t ^ (-s) * Av) := by
        rw [← ENNReal.ofReal_mul B.coe_nonneg, ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        exact ENNReal.ofReal_le_ofReal hreal
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul hts]
        gcongr

/-- **The `K`-method norm is bounded by the fractional Sobolev norm.** For an additive Haar measure,
`1 ≤ p < ∞` and `0 < s < 1` there is a constant `A` such that the `K`-method norm of every
`f ∈ Lᵖ(μ; F)` for the couple `(Lᵖ, W^{1,p})` satisfies `‖f‖_{s,p} ≤ A (‖f‖ₚ + [f]_{s,p})`. -/
theorem exists_kMethodENorm_lpWeakDerivStep_le (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    ∃ A : ℝ≥0, ∀ f : Lp F p μ,
      (CompatibleCouple.lpWeakDerivStep F μ p).kMethodENorm s p
          ((CompatibleCouple.lpWeakDerivStep F μ p).fstToSum f) ≤
        A * (‖f‖ₑ + slobodeckijEnergy μ s p f ^ (1 / p.toReal)) := by
  obtain ⟨B, hB⟩ := CompatibleCouple.exists_kFunctional_lpWeakDerivStep_le_setAverage
    (F := F) (μ := μ) hp
  obtain ⟨D, hD⟩ := exists_eLpNorm_rpow_neg_mul_setLAverage_translateLp_sub_le (F := F) (μ := μ)
    hp hs.1
  set k := CompatibleCouple.kMethodConst s p
  have hk : k ≠ ∞ := (CompatibleCouple.kMethodConst_lt_top hs p).ne
  refine ⟨max (ENNReal.ofReal (max 1 B) * k).toNNReal (B * D), fun f ↦ ?_⟩
  -- `K(t, f)` is dominated by `max 1 B` times `min(1, t) ‖f‖ₚ` plus `B` times the average
  -- translation modulus; the two terms have `K`-method norms `k ‖f‖ₚ` and at most `D [f]_{s,p}`
  set ω : ℝ → ℝ≥0∞ := fun t ↦ ⨍⁻ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ₑ ∂μ
  have hm : Measurable fun t : ℝ ↦ t ^ (-s) * min 1 t := by fun_prop
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  calc (CompatibleCouple.lpWeakDerivStep F μ p).kMethodENorm s p
        ((CompatibleCouple.lpWeakDerivStep F μ p).fstToSum f)
      ≤ eLpNorm ((fun t ↦ ENNReal.ofReal (max 1 B) * ‖f‖ₑ * ‖t ^ (-s) * min 1 t‖ₑ) +
          fun t ↦ (B : ℝ≥0∞) * (‖t ^ (-s)‖ₑ * ω t)) p multHaar := by
        rw [CompatibleCouple.kMethodENorm_def]
        refine eLpNorm_mono_eNorm_ae
          (CompatibleCouple.aestronglyMeasurable_rpow_neg_mul_kFunctional s _) ?_
        filter_upwards [ae_pos_multHaar] with t ht
        rw [eNorm_eq_self]
        exact enorm_rpow_neg_mul_kFunctional_lpWeakDerivStep_le ht (hB f ht)
    _ ≤ ENNReal.ofReal (max 1 B) * ‖f‖ₑ * k +
          B * (D * slobodeckijEnergy μ s p f ^ (1 / p.toReal)) := by
        refine (eLpNorm_add_le Fact.out).trans ?_
        rw [eLpNorm_const_mul_ennreal_of_pos hp0, eLpNorm_const_mul_ennreal_of_pos hp0,
          eLpNorm_eNorm _ hm.aestronglyMeasurable, ← CompatibleCouple.kMethodConst_def]
        gcongr
        exact hD f
    _ ≤ _ := by
        rw [mul_add, mul_right_comm, ← mul_assoc]
        gcongr
        · rw [← ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk)]
          exact ENNReal.coe_le_coe.2 (le_max_left _ _)
        · exact ENNReal.coe_le_coe.2 (le_max_right _ _)

/-- **The fractional Sobolev space is the real interpolation space of `(Lᵖ, W^{1,p})`**, as sets.
For an additive Haar measure, `1 ≤ p < ∞` and `0 < s < 1`, an `Lᵖ` class lies in
`(Lᵖ, W^{1,p})_{s,p}` exactly when its Gagliardo–Slobodeckij energy is finite. -/
theorem fstToSum_mem_kMethod_lpWeakDerivStep_iff (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1)
    {f : Lp F p μ} :
    (CompatibleCouple.lpWeakDerivStep F μ p).fstToSum f ∈
        (CompatibleCouple.lpWeakDerivStep F μ p).kMethod s p ↔
      slobodeckijEnergy μ s p f < ∞ := by
  refine ⟨fun h ↦ slobodeckijEnergy_lt_top_of_kMethodENorm_lt_top hp
    (CompatibleCouple.mem_kMethod_iff.1 h), fun h ↦ CompatibleCouple.mem_kMethod_iff.2 ?_⟩
  obtain ⟨A, hA⟩ := exists_kMethodENorm_lpWeakDerivStep_le (F := F) (μ := μ) hp hs
  have hP : 0 ≤ 1 / p.toReal := by positivity
  exact (hA f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.add_lt_top.2 ⟨eNorm_lt_top, ENNReal.rpow_lt_top_of_nonneg hP h.ne⟩))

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
  have hA : (finrank ℝ E * μ (ball 0 1)) ^ (1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne)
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
  have hA : (finrank ℝ E * μ (ball 0 1)) ^ (1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne)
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

private theorem fstToSum_toLp_mem_kMethod (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (u : FractionalSobolev ℝ F μ s p) :
    (lpWeakDerivStep F μ p).fstToSum (toLp ℝ F μ s p u) ∈ (lpWeakDerivStep F μ p).kMethod s p :=
  (fstToSum_mem_kMethod_lpWeakDerivStep_iff hp hs).2 ((mem_range_toLp_iff hp).1 ⟨u, rfl⟩)

private theorem exists_norm_mk_fstToSum_toLp_le (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    ∃ A : ℝ, ∀ u : FractionalSobolev ℝ F μ s p,
      ‖KMethodSpace.mk _ (fstToSum_toLp_mem_kMethod hp hs u)‖ ≤ A * ‖u‖ := by
  obtain ⟨A, hA⟩ := exists_kMethodENorm_lpWeakDerivStep_le (F := F) (μ := μ) hp hs
  refine ⟨A, fun u ↦ ?_⟩
  set f := toLp ℝ F μ s p u
  have hE : slobodeckijEnergy μ s p f ^ (1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ((mem_range_toLp_iff hp).1 ⟨u, rfl⟩).ne
  rw [KMethodSpace.norm_mk, norm_eq hp]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((hA f).trans_eq ?_)
  rw [ENNReal.ofReal_mul A.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_add (norm_nonneg _) ENNReal.toReal_nonneg, ofReal_norm, ENNReal.ofReal_toReal hE]

variable (F μ) in
/-- **`W^{s,p}` embeds in the real interpolation space of `(Lᵖ, W^{1,p})`.** For an additive Haar
measure, `1 ≤ p < ∞` and `0 < s < 1`, the `Lᵖ` class of an element of the fractional Sobolev space
lies in `(Lᵖ, W^{1,p})_{s,p}`, and this inclusion is bounded
(`TauCeti.exists_kMethodENorm_lpWeakDerivStep_le`). It is inverse to
`TauCeti.FractionalSobolev.ofKMethod`. -/
def toKMethod (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    FractionalSobolev ℝ F μ s p →L[ℝ] (lpWeakDerivStep F μ p).KMethodSpace s p :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := KMethodSpace.mk _ (fstToSum_toLp_mem_kMethod hp hs u)
      map_add' u v := KMethodSpace.ext <| by simp only [KMethodSpace.toSumₗ_mk, map_add]
      map_smul' c u := KMethodSpace.ext <| by
        simp only [KMethodSpace.toSumₗ_mk, map_smul, RingHom.id_apply] }
    (exists_norm_mk_fstToSum_toLp_le hp hs)

/-- The image of `u` under `TauCeti.FractionalSobolev.toKMethod` is its `Lᵖ` class, viewed in the
sum space of the couple `(Lᵖ, W^{1,p})`. It is not `@[simp]`: `simp` rewrites the coercion of
`⊤ : Opens E` inside the type of the left-hand side, so the simpNF linter rejects it. -/
theorem toSumₗ_toKMethod (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (u : FractionalSobolev ℝ F μ s p) :
    KMethodSpace.toSumₗ (toKMethod F μ hp hs u) =
      (lpWeakDerivStep F μ p).fstToSum (toLp ℝ F μ s p u) := by
  simp only [toKMethod, LinearMap.mkContinuousOfExistsBound_apply, LinearMap.coe_mk,
    AddHom.coe_mk, KMethodSpace.toSumₗ_mk]

/-- `TauCeti.FractionalSobolev.toKMethod` is a left inverse of
`TauCeti.FractionalSobolev.ofKMethod`. -/
@[simp]
theorem toKMethod_ofKMethod (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (u : (lpWeakDerivStep F μ p).KMethodSpace s p) :
    toKMethod F μ hp hs (ofKMethod F μ hp s u) = u :=
  KMethodSpace.ext <| by
    rw [toSumₗ_toKMethod, toLp_ofKMethod, fstToSum_sumSpaceEmbed_lpWeakDerivStep]

/-- `TauCeti.FractionalSobolev.toKMethod` is a right inverse of
`TauCeti.FractionalSobolev.ofKMethod`. -/
@[simp]
theorem ofKMethod_toKMethod (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (u : FractionalSobolev ℝ F μ s p) :
    ofKMethod F μ hp s (toKMethod F μ hp hs u) = u :=
  ext <| by
    rw [toLp_ofKMethod, toSumₗ_toKMethod, sumSpaceEmbed_fstToSum, lpWeakDerivStep_embed₀]

variable (F μ) in
/-- **The real interpolation space `(Lᵖ, W^{1,p})_{s,p}` is the fractional Sobolev space
`W^{s,p}`.** For an additive Haar measure on a finite-dimensional real normed space, a real Banach
space `F`, `1 ≤ p < ∞` and `0 < s < 1`, the identity of `Lᵖ(μ; F)` induces an isomorphism of
Banach spaces between the `K`-method space of the couple `(Lᵖ(μ; F), W^{1,p}(μ; F))` and
`W^{s,p}(μ; F)`, so the `K`-method norm is equivalent to `‖f‖ₚ + [f]_{s,p}`. This includes
`p = 1`. -/
def kMethodEquiv (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    (lpWeakDerivStep F μ p).KMethodSpace s p ≃L[ℝ] FractionalSobolev ℝ F μ s p :=
  .ofContinuousLinearMap (ofKMethod F μ hp s) (toKMethod F μ hp hs)
    (ContinuousLinearMap.ext (ofKMethod_toKMethod hp hs))
    (ContinuousLinearMap.ext (toKMethod_ofKMethod hp hs))

@[simp]
theorem coe_kMethodEquiv (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    ⇑(kMethodEquiv F μ hp hs) = ofKMethod F μ hp s :=
  (rfl)

@[simp]
theorem coe_kMethodEquiv_symm (hp : p ≠ ∞) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    ⇑(kMethodEquiv F μ hp hs).symm = toKMethod F μ hp hs :=
  (rfl)

end FractionalSobolev

end TauCeti
