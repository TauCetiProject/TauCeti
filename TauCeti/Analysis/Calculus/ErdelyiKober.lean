/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.WeylFractionalIntegral.ComplexOrder
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Erdélyi–Kober integrals

For complex `α`, `η` and `f : ℝ → E` with values in a complex normed space, the left and right
Erdélyi–Kober integrals are

* `I^α_η f(t) = 2 t^(-2α-2η) Γ(α)⁻¹ ∫_0^t (t² - r²)^(α-1) r^(2η+1) f(r) dr`,
* `K^α_η f(t) = 2 t^(2η) Γ(α)⁻¹ ∫_t^∞ (r² - t²)^(α-1) r^(-2α-2η+1) f(r) dr`,

and the quadratic Weyl integral is `I^α_{-,2} f(t) = 2 Γ(α)⁻¹ ∫_t^∞ (r² - t²)^(α-1) f(r) r dr`.
All powers are principal complex powers of positive reals. The operators are meant for
`Re α > 0` and `t > 0`; like every Bochner integral they are the junk value `0` where the
defining integral does not converge absolutely, and at `α = 0, -1, -2, …` the factor `Γ(α)⁻¹`
vanishes.

The substitution `u = r²` carries these operators to the Weyl integral `TauCeti.weylIntegral` of
`TauCeti/Analysis/Calculus/WeylFractionalIntegral/ComplexOrder.lean`: `I^α_{-,2}` is the Weyl
integral of `f ∘ √·` at `t²`, and `I^α_η f(t)` is `t^(-2α-2η)` times the Weyl integral at `-t²`
of the profile `y ↦ (-y)^η f(√(-y))` on `(-∞, 0)`, extended by `0`. The power pairs and the
composition law follow from the power pair and the semigroup law of the Weyl integral, the left
power pair through Euler's beta integral.

## Main definitions

* `TauCeti.erdelyiKoberIntegral α η f t`: the left Erdélyi–Kober integral `I^α_η f(t)`.
* `TauCeti.erdelyiKoberIntegralRight α η f t`: the right Erdélyi–Kober integral `K^α_η f(t)`.
* `TauCeti.weylIntegralSq α f t`: the quadratic Weyl integral `I^α_{-,2} f(t)`.

## Main results

* `TauCeti.weylIntegralSq_eq_weylIntegral_comp_sqrt`: for `t ≥ 0`,
  `I^α_{-,2} f(t) = I^α_- (f ∘ √·)(t²)`.
* `TauCeti.erdelyiKoberIntegral_eq_weylIntegral`: the Weyl form of `I^α_η f(t)` for `t ≥ 0`.
* `TauCeti.erdelyiKoberIntegral_cpow`: the power pair
  `I^α_η r^λ = Γ(η + λ/2 + 1) / Γ(η + λ/2 + 1 + α) t^λ` for `Re α > 0`, `Re (η + λ/2) > -1` and
  `t > 0`.
* `TauCeti.erdelyiKoberIntegralRight_eq_weylIntegralSq`:
  `K^α_η f(t) = t^(2η) I^α_{-,2} (r ↦ r^(-2α-2η) f(r))(t)`.
* `TauCeti.erdelyiKoberIntegralRight_cpow`: the power pair
  `K^α_η r^λ = Γ(η - λ/2) / Γ(α + η - λ/2) t^λ` for `Re α > 0`, `Re (η - λ/2) > 0` and `t > 0`.
* `TauCeti.erdelyiKoberIntegral_erdelyiKoberIntegral_of_integrableOn`: the composition law
  `I^β_{η+α} I^α_η f(t) = I^{α+β}_η f(t)` for `Re α, Re β > 0` when
  `r ↦ (t² - r²)^(Re α + Re β - 1) r^(2 Re η + 1) f(r)` is integrable on `(0, t)`.
* `TauCeti.erdelyiKoberIntegral_erdelyiKoberIntegral`: the composition law for `f` continuous on
  `(0, t]`.

## References

* B. Rubin, *Introduction to Radon Transforms: With Elements of Fractional Calculus and Harmonic
  Analysis*, 2nd ed., Cambridge University Press, 2027, §2.6, (2.6.1)–(2.6.2), p. 64, and
  (2.6.7)–(2.6.10), p. 65.
* S. B. Yakubovich and Yu. F. Luchko, *The Hypergeometric Approach to Integral Transforms and
  Convolutions*, Kluwer, 1994, §3.3, Example 3.1, (3.90)–(3.92), p. 55, and (3.98), p. 56.
* I. N. Sneddon, *The Use of Integral Transforms*, McGraw-Hill, 1972, Problem 5-6, p. 345.
* The definitions and the right quadratic substitution are adapted from B. Braams,
  [lean-SFIT](https://github.com/bjbraams/lean-SFIT),
  `SFIT/FractionalIntegral/Basic/ErdelyiKober.lean` and `SFIT/FractionalIntegral/ErdelyiKober.lean`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Complex

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The left **Erdélyi–Kober integral**
`I^α_η f(t) = 2 t^(-2α-2η) Γ(α)⁻¹ ∫_0^t (t² - r²)^(α-1) r^(2η+1) f(r) dr`, meant for `Re α > 0`
and `t > 0`. -/
def erdelyiKoberIntegral (α η : ℂ) (f : ℝ → E) (t : ℝ) : E :=
  (2 * (t : ℂ) ^ (-2 * α - 2 * η) / Gamma α) •
    ∫ r in Ioo 0 t, (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (2 * η + 1)) • f r

/-- The defining formula of `TauCeti.erdelyiKoberIntegral`. -/
theorem erdelyiKoberIntegral_def (α η : ℂ) (f : ℝ → E) (t : ℝ) :
    erdelyiKoberIntegral α η f t = (2 * (t : ℂ) ^ (-2 * α - 2 * η) / Gamma α) •
      ∫ r in Ioo 0 t, (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (2 * η + 1)) • f r :=
  (rfl)

/-- The right **Erdélyi–Kober integral**
`K^α_η f(t) = 2 t^(2η) Γ(α)⁻¹ ∫_t^∞ (r² - t²)^(α-1) r^(-2α-2η+1) f(r) dr`, meant for `Re α > 0`
and `t > 0`. -/
def erdelyiKoberIntegralRight (α η : ℂ) (f : ℝ → E) (t : ℝ) : E :=
  (2 * (t : ℂ) ^ (2 * η) / Gamma α) •
    ∫ r in Ioi t, (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (-2 * α - 2 * η + 1)) • f r

/-- The defining formula of `TauCeti.erdelyiKoberIntegralRight`. -/
theorem erdelyiKoberIntegralRight_def (α η : ℂ) (f : ℝ → E) (t : ℝ) :
    erdelyiKoberIntegralRight α η f t = (2 * (t : ℂ) ^ (2 * η) / Gamma α) •
      ∫ r in Ioi t, (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (-2 * α - 2 * η + 1)) • f r :=
  (rfl)

/-- The **quadratic Weyl integral** `I^α_{-,2} f(t) = 2 Γ(α)⁻¹ ∫_t^∞ (r² - t²)^(α-1) f(r) r dr`,
meant for `Re α > 0` and `t ≥ 0`. -/
def weylIntegralSq (α : ℂ) (f : ℝ → E) (t : ℝ) : E :=
  (2 / Gamma α) • ∫ r in Ioi t, (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • f r

/-- The defining formula of `TauCeti.weylIntegralSq`. -/
theorem weylIntegralSq_def (α : ℂ) (f : ℝ → E) (t : ℝ) :
    weylIntegralSq α f t =
      (2 / Gamma α) • ∫ r in Ioi t, (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • f r :=
  (rfl)

/-- For `u ≥ 0`, `(√u)^z = u^(z/2)` with principal powers. -/
private lemma ofReal_sqrt_cpow {u : ℝ} (hu : 0 ≤ u) (z : ℂ) :
    ((√u : ℝ) : ℂ) ^ z = (u : ℂ) ^ (z / 2) := by
  rw [Real.sqrt_eq_rpow, ← cpow_mul_ofReal_nonneg hu]
  congr 1
  push_cast
  ring

/-- For `t ≥ 0`, `(t²)^z = t^(2z)` with principal powers. -/
private lemma ofReal_sq_cpow {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    ((t ^ 2 : ℝ) : ℂ) ^ z = (t : ℂ) ^ (2 * z) := by
  rw [← Real.rpow_two, ← cpow_mul_ofReal_nonneg ht]
  push_cast
  ring_nf

/-- **Right quadratic substitution**: for `t ≥ 0`, `I^α_{-,2} f(t) = I^α_- (f ∘ √·)(t²)`. -/
theorem weylIntegralSq_eq_weylIntegral_comp_sqrt (α : ℂ) (f : ℝ → E) {t : ℝ} (ht : 0 ≤ t) :
    weylIntegralSq α f t = weylIntegral α (fun u ↦ f √u) (t ^ 2) := by
  have hmono : StrictMonoOn (fun r : ℝ ↦ r ^ 2) (Ici t) :=
    (pow_left_strictMonoOn₀ two_ne_zero).mono fun r hr ↦ ht.trans hr
  have himage : (fun r : ℝ ↦ r ^ 2) '' Ioi t = Ioi (t ^ 2) :=
    (continuous_pow 2).continuousOn.image_Ioi_of_strictMonoOn hmono
      (tendsto_pow_atTop two_ne_zero)
  rw [weylIntegralSq_def, weylIntegral_eq_integral_Ioi, ← himage,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun r _ ↦ (hasDerivAt_pow 2 r).hasDerivWithinAt)
      (hmono.injOn.mono Ioi_subset_Ici_self), div_eq_inv_mul, mul_smul, ← integral_smul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := ht.trans_lt hr
  rw [Nat.cast_ofNat, pow_one, abs_of_pos (by positivity), Real.sqrt_sq hr0.le,
    ← Complex.coe_smul, smul_smul, smul_smul, ofReal_mul, ofReal_ofNat]
  congr 1
  ring

/-- The map `r ↦ c - r²` is strictly decreasing on `[0, t]`. -/
private lemma strictAntiOn_sub_sq (c t : ℝ) : StrictAntiOn (fun r : ℝ ↦ c - r ^ 2) (Icc 0 t) :=
  fun _ ha _ _ hab ↦ sub_lt_sub_left (pow_lt_pow_left₀ hab ha.1 two_ne_zero) _

/-- The map `r ↦ c - r²` sends `(0, t)` onto `(c - t², c)` for `t ≥ 0`. -/
private lemma image_sub_sq_Ioo (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (fun r : ℝ ↦ c - r ^ 2) '' Ioo 0 t = Ioo (c - t ^ 2) c := by
  rw [(by fun_prop : Continuous fun r : ℝ ↦ c - r ^ 2).continuousOn.image_Ioo_of_strictAntiOn ht
    (strictAntiOn_sub_sq c t)]
  simp

/-- The Weyl integrand of a function supported on `(-∞, 0)`, at the point `-T`, lives on
`(0, T)`. -/
private lemma integral_Ioi_cpow_smul_indicator_Iio (α : ℂ) (g : ℝ → E) (T : ℝ) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (α - 1) • (Iio 0).indicator g (-T + s) =
      ∫ s in Ioo 0 T, (s : ℂ) ^ (α - 1) • g (-T + s) := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self]
  · refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [indicator_of_mem (mem_Iio.2 (by linarith [hs.2]))]
  · rintro s ⟨hs, hsT⟩
    have hs0 : -T + s ∉ Iio 0 := fun h ↦ hsT ⟨hs, by linarith [mem_Iio.1 h]⟩
    rw [indicator_of_notMem hs0, smul_zero]

/-- The **Weyl form** of the left Erdélyi–Kober integral: for `t ≥ 0`,
`I^α_η f(t) = t^(-2α-2η) I^α_- g(-t²)`, where `g(y) = (-y)^η f(√(-y))` for `y < 0` and
`g(y) = 0` for `y ≥ 0`. -/
theorem erdelyiKoberIntegral_eq_weylIntegral (α η : ℂ) (f : ℝ → E) {t : ℝ} (ht : 0 ≤ t) :
    erdelyiKoberIntegral α η f t = (t : ℂ) ^ (-2 * α - 2 * η) •
      weylIntegral α ((Iio 0).indicator fun y ↦ ((-y : ℝ) : ℂ) ^ η • f √(-y)) (-t ^ 2) := by
  have himage := image_sub_sq_Ioo (t ^ 2) ht
  rw [sub_self] at himage
  rw [erdelyiKoberIntegral_def, weylIntegral_def, integral_Ioi_cpow_smul_indicator_Iio, ← himage,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun r _ ↦ ((hasDerivAt_pow 2 r).const_sub _).hasDerivWithinAt)
      ((strictAntiOn_sub_sq _ t).injOn.mono Ioo_subset_Icc_self), smul_smul,
    show 2 * (t : ℂ) ^ (-2 * α - 2 * η) / Gamma α = (t : ℂ) ^ (-2 * α - 2 * η) * (Gamma α)⁻¹ * 2
      by ring, mul_smul, ← integral_smul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hy : -t ^ 2 + (t ^ 2 - r ^ 2) = -r ^ 2 := by ring
  rw [hy, neg_neg, Real.sqrt_sq hr.1.le, Nat.cast_ofNat, pow_one, abs_neg,
    abs_of_pos (by linarith [hr.1]),
    ← Complex.coe_smul, smul_smul, smul_smul, smul_smul, ← ofReal_mul_ofReal_sq_cpow hr.1 η,
    ofReal_mul, ofReal_ofNat]
  congr 1
  ring

/-- The **power pair** of the left Erdélyi–Kober integral: for `Re α > 0`, `Re (η + λ/2) > -1`
and `t > 0`, `I^α_η r^λ (t) = Γ(η + λ/2 + 1) / Γ(η + λ/2 + 1 + α) t^λ`. -/
theorem erdelyiKoberIntegral_cpow {α η lam : ℂ} (hα : 0 < α.re) (hηl : -1 < (η + lam / 2).re)
    {t : ℝ} (ht : 0 < t) :
    erdelyiKoberIntegral α η (fun r ↦ (r : ℂ) ^ lam) t =
      Gamma (η + lam / 2 + 1) / Gamma (η + lam / 2 + 1 + α) * (t : ℂ) ^ lam := by
  set γ := η + lam / 2 + 1 with hγ
  have hγre : 0 < γ.re := by
    rw [hγ, add_re, one_re]
    linarith
  have hT : 0 < t ^ 2 := pow_pos ht 2
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  -- the Weyl integral of the profile `(-y)^(γ - 1)` is a beta integral
  have hint : ∫ s in Ioo 0 (t ^ 2), (s : ℂ) ^ (α - 1) •
      (((-(-t ^ 2 + s) : ℝ) : ℂ) ^ η • ((√(-(-t ^ 2 + s)) : ℝ) : ℂ) ^ lam) =
        ((t ^ 2 : ℝ) : ℂ) ^ (α + γ - 1) * betaIntegral α γ := by
    rw [← betaIntegral_scaled α γ hT, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hy : -(-t ^ 2 + s) = t ^ 2 - s := by ring
    have hpos : 0 < t ^ 2 - s := sub_pos.2 hs.2
    rw [hy, ofReal_sqrt_cpow hpos.le, smul_eq_mul, smul_eq_mul,
      ← cpow_add _ _ (ofReal_ne_zero.2 hpos.ne'), ofReal_sub, hγ, add_sub_cancel_right]
  have hB : betaIntegral α γ = Gamma α * Gamma γ / Gamma (α + γ) := by
    rw [Gamma_mul_Gamma_eq_betaIntegral hα hγre, mul_div_cancel_left₀ _
      (Gamma_ne_zero_of_re_pos (by rw [add_re]; linarith))]
  have hpow : (t : ℂ) ^ lam = (t : ℂ) ^ (-2 * α - 2 * η) * (t : ℂ) ^ (2 * (α + γ - 1)) := by
    rw [← cpow_add _ _ ht0, hγ]
    congr 1
    ring
  rw [erdelyiKoberIntegral_eq_weylIntegral α η _ ht.le, weylIntegral_def,
    integral_Ioi_cpow_smul_indicator_Iio, hint, ofReal_sq_cpow ht.le, hB, hpow, add_comm γ α,
    smul_eq_mul, smul_eq_mul]
  field_simp [Gamma_ne_zero_of_re_pos hα]

/-- The right Erdélyi–Kober integral through the quadratic Weyl integral:
`K^α_η f(t) = t^(2η) I^α_{-,2} (r ↦ r^(-2α-2η) f(r))(t)`. -/
theorem erdelyiKoberIntegralRight_eq_weylIntegralSq (α η : ℂ) (f : ℝ → E) (t : ℝ) :
    erdelyiKoberIntegralRight α η f t =
      (t : ℂ) ^ (2 * η) • weylIntegralSq α (fun r ↦ (r : ℂ) ^ (-2 * α - 2 * η) • f r) t := by
  rw [erdelyiKoberIntegralRight_def, weylIntegralSq_def, smul_smul]
  congr 1
  · ring
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [Measure.ae_ne volume 0] with r hr _
  rw [smul_smul, cpow_add _ _ (ofReal_ne_zero.2 hr), cpow_one]
  congr 1
  ring

/-- The **power pair** of the right Erdélyi–Kober integral: for `Re α > 0`, `Re (η - λ/2) > 0`
and `t > 0`, `K^α_η r^λ (t) = Γ(η - λ/2) / Γ(α + η - λ/2) t^λ`. -/
theorem erdelyiKoberIntegralRight_cpow {α η lam : ℂ} (hα : 0 < α.re)
    (hηl : 0 < (η - lam / 2).re) {t : ℝ} (ht : 0 < t) :
    erdelyiKoberIntegralRight α η (fun r ↦ (r : ℂ) ^ lam) t =
      Gamma (η - lam / 2) / Gamma (α + η - lam / 2) * (t : ℂ) ^ lam := by
  have hT : 0 < t ^ 2 := pow_pos ht 2
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hαμ : α.re < (α + η - lam / 2).re := by
    rw [add_sub_assoc, add_re]
    linarith
  -- on `(t², ∞)` the substituted profile is the power `u^(-(α + η - λ/2))`
  have hprofile : EqOn (fun u ↦ (((√u : ℝ) : ℂ) ^ (-2 * α - 2 * η)) • ((√u : ℝ) : ℂ) ^ lam)
      (fun u : ℝ ↦ (u : ℂ) ^ (-(α + η - lam / 2))) (Ioi (t ^ 2)) := by
    intro u hu
    have hu0 : 0 < u := hT.trans hu
    dsimp only
    rw [smul_eq_mul, ← cpow_add _ _ (ofReal_ne_zero.2 (Real.sqrt_pos.2 hu0).ne'),
      ofReal_sqrt_cpow hu0.le]
    congr 1
    ring
  have hpow : (t : ℂ) ^ lam =
      (t : ℂ) ^ (2 * η) * (t : ℂ) ^ (2 * (α - (α + η - lam / 2))) := by
    rw [← cpow_add _ _ ht0]
    congr 1
    ring
  rw [erdelyiKoberIntegralRight_eq_weylIntegralSq,
    weylIntegralSq_eq_weylIntegral_comp_sqrt α _ ht.le, weylIntegral_congr hprofile,
    weylIntegral_cpow_neg hα hαμ hT.le, ofReal_sq_cpow ht.le, smul_eq_mul, hpow,
    show α + η - lam / 2 - α = η - lam / 2 by ring]
  ring

/-- The profile `y ↦ (-y)^η f(√(-y))` of the Weyl form satisfies the hypotheses of the semigroup
law of the Weyl integral at `-t²` with weight exponent `σ` when
`r ↦ (t² - r²)^σ r^(2 Re η + 1) f(r)` is integrable on `(0, t)`. -/
private lemma weylHypotheses_of_integrableOn {η : ℂ} {σ t : ℝ} (ht : 0 ≤ t) {f : ℝ → E}
    (hf : IntegrableOn (fun r ↦ ((t ^ 2 - r ^ 2) ^ σ * r ^ (2 * η.re + 1)) • f r) (Ioo 0 t)) :
    AEStronglyMeasurable ((Iio 0).indicator fun y ↦ ((-y : ℝ) : ℂ) ^ η • f √(-y))
        (volume.restrict (Ioi (-t ^ 2))) ∧
      IntegrableOn (fun s ↦ s ^ σ *
        ‖(Iio 0).indicator (fun y ↦ ((-y : ℝ) : ℂ) ^ η • f √(-y)) (-t ^ 2 + s)‖) (Ioi 0) := by
  -- the weighted profile `y ↦ (t² + y)^σ (-y)^(Re η) f(√(-y))` is integrable on `(-t², 0)`
  have hG : IntegrableOn (fun y ↦ ((t ^ 2 + y) ^ σ * (-y) ^ η.re) • f √(-y))
      (Ioo (-t ^ 2) 0) := by
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun r _ ↦ ((hasDerivAt_pow 2 r).const_sub (0 : ℝ)).hasDerivWithinAt)
      ((strictAntiOn_sub_sq 0 t).injOn.mono Ioo_subset_Icc_self)
      (fun y ↦ ((t ^ 2 + y) ^ σ * (-y) ^ η.re) • f √(-y))
    rw [image_sub_sq_Ioo 0 ht, zero_sub] at h
    refine h.2 (IntegrableOn.congr_fun (hf.smul (2 : ℝ)) (fun r hr ↦ ?_) measurableSet_Ioo)
    have hpow : r ^ (2 * η.re + 1) = r * (r ^ 2) ^ η.re := by
      rw [Real.rpow_add_one hr.1.ne', Real.rpow_mul hr.1.le, Real.rpow_two, mul_comm]
    rw [Pi.smul_apply, zero_sub, neg_neg, Real.sqrt_sq hr.1.le, Nat.cast_ofNat, pow_one, abs_neg,
      abs_of_pos (by linarith [hr.1]), smul_smul, smul_smul, hpow, ← sub_eq_add_neg]
    congr 1
    ring
  constructor
  · rw [aestronglyMeasurable_indicator_iff measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
    -- on `(-t², 0)` the profile is a measurable multiple of the weighted profile
    refine ((Measurable.aestronglyMeasurable (by fun_prop : Measurable fun y : ℝ ↦
      ((-y : ℝ) : ℂ) ^ η * (((t ^ 2 + y) ^ σ * (-y) ^ η.re)⁻¹ : ℝ))).smul
        hG.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hw : 0 < (t ^ 2 + y) ^ σ * (-y) ^ η.re :=
      mul_pos (Real.rpow_pos_of_pos (by linarith [hy.1]) _)
        (Real.rpow_pos_of_pos (by linarith [hy.2]) _)
    rw [Pi.smul_apply', ← Complex.coe_smul, smul_smul, mul_assoc, ← ofReal_mul,
      inv_mul_cancel₀ hw.ne', ofReal_one, mul_one]
  · -- translate the weighted profile from `(-t², 0)` to `(0, t²)`
    have h := ((measurePreserving_add_left volume (-t ^ 2)).integrableOn_comp_preimage
      (measurableEmbedding_addLeft _)).2 hG.norm
    rw [preimage_const_add_Ioo, sub_self, zero_sub, neg_neg] at h
    refine (h.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo).of_forall_sdiff_eq_zero
      measurableSet_Ioi fun s ⟨hs, hsT⟩ ↦ ?_
    · have hpos : 0 < t ^ 2 - s := sub_pos.2 hs.2
      rw [indicator_of_mem (by linarith [hs.2] : -t ^ 2 + s < 0), Function.comp_apply, norm_smul,
        norm_smul, show t ^ 2 + (-t ^ 2 + s) = s by ring, show -(-t ^ 2 + s) = t ^ 2 - s by ring,
        norm_cpow_eq_rpow_re_of_pos hpos, Real.norm_of_nonneg
          (mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg hpos.le _))]
      ring
    · have hs0 : -t ^ 2 + s ∉ Iio 0 := fun h ↦ hsT ⟨hs, by linarith [mem_Iio.1 h]⟩
      rw [indicator_of_notMem hs0, norm_zero, mul_zero]

/-- A function `g`, a.e. strongly measurable on `(x, ∞)`, with `s ↦ s^(Re c) ‖g(x + s)‖`
integrable on `(0, ∞)` makes the integrand `s ↦ s^c g(x + s)` of the Weyl integral integrable
on `(0, ∞)`. -/
private lemma integrableOn_cpow_smul_of_integrableOn_norm {c : ℂ} {x : ℝ} {g : ℝ → E}
    (hm : AEStronglyMeasurable g (volume.restrict (Ioi x)))
    (hw : IntegrableOn (fun s ↦ s ^ c.re * ‖g (x + s)‖) (Ioi 0)) :
    IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ c • g (x + s)) (Ioi 0) := by
  have h := (measurePreserving_add_left volume x).restrict_preimage (s := Ioi x) measurableSet_Ioi
  rw [preimage_const_add_Ioi, sub_self] at h
  refine Integrable.mono' hw ((Measurable.aestronglyMeasurable (by fun_prop)).smul
    (hm.comp_measurePreserving h)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hs]

/-- **The composition law** of the left Erdélyi–Kober integrals: for `Re α, Re β > 0`,
`I^β_{η+α} I^α_η f(t) = I^{α+β}_η f(t)` whenever
`r ↦ (t² - r²)^(Re α + Re β - 1) r^(2 Re η + 1) f(r)` is integrable on `(0, t)`. For `t ≤ 0` both
sides are `0`. -/
theorem erdelyiKoberIntegral_erdelyiKoberIntegral_of_integrableOn {α β η : ℂ} (hα : 0 < α.re)
    (hβ : 0 < β.re) {f : ℝ → E} {t : ℝ}
    (hf : IntegrableOn
      (fun r ↦ ((t ^ 2 - r ^ 2) ^ (α.re + β.re - 1) * r ^ (2 * η.re + 1)) • f r) (Ioo 0 t)) :
    erdelyiKoberIntegral β (η + α) (erdelyiKoberIntegral α η f) t =
      erdelyiKoberIntegral (α + β) η f t := by
  rcases le_or_gt t 0 with ht | ht
  · simp only [erdelyiKoberIntegral_def, Ioo_eq_empty (not_lt.2 ht), Measure.restrict_empty,
      integral_zero_measure, smul_zero]
  set g : ℝ → E := (Iio 0).indicator fun y ↦ ((-y : ℝ) : ℂ) ^ η • f √(-y) with hg
  rw [add_comm α.re] at hf
  obtain ⟨hm, hw⟩ := weylHypotheses_of_integrableOn ht.le hf
  -- the inner integral, read in the Weyl form, is the Weyl integral of `g`
  have hinner : EqOn ((Iio 0).indicator fun y ↦
      ((-y : ℝ) : ℂ) ^ (η + α) • erdelyiKoberIntegral α η f √(-y)) (weylIntegral α g)
        (Ioi (-t ^ 2)) := by
    intro y _
    by_cases hy : y < 0
    · have hy0 : 0 < -y := neg_pos.2 hy
      rw [indicator_of_mem hy, erdelyiKoberIntegral_eq_weylIntegral α η f (Real.sqrt_nonneg _),
        Real.sq_sqrt hy0.le, neg_neg, smul_smul, ofReal_sqrt_cpow hy0.le,
        ← cpow_add _ _ (ofReal_ne_zero.2 hy0.ne'), show η + α + (-2 * α - 2 * η) / 2 = 0 by ring,
        cpow_zero, one_smul]
    · rw [indicator_of_notMem hy, weylIntegral_def, setIntegral_eq_zero_of_forall_eq_zero,
        smul_zero]
      intro s hs
      have hys : y + s ∉ Iio 0 := fun h ↦ hy (by linarith [mem_Iio.1 h, mem_Ioi.1 hs])
      rw [hg, indicator_of_notMem hys, smul_zero]
  rw [erdelyiKoberIntegral_eq_weylIntegral β (η + α) _ ht.le, weylIntegral_congr hinner,
    weylIntegral_weylIntegral hβ hα (integrableOn_cpow_smul_of_integrableOn_norm hm
      (by simpa only [sub_re, add_re, one_re] using hw)),
    erdelyiKoberIntegral_eq_weylIntegral (α + β) η f ht.le,
    add_comm β α, show -2 * β - 2 * (η + α) = -2 * (α + β) - 2 * η by ring]

/-- The weight `(t² - ρ²)^(s - 1)` is integrable on `(0, t)` for `s > 0`. -/
private lemma integrableOn_sq_sub_sq_rpow {s : ℝ} (hs : 0 < s) (t : ℝ) :
    IntegrableOn (fun ρ : ℝ ↦ (t ^ 2 - ρ ^ 2) ^ (s - 1)) (Ioo 0 t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Ioo_eq_empty (not_lt.2 ht)]
    exact integrableOn_empty
  -- `(t² - ρ²)^(s - 1) = (ρ + t)^(s - 1) (t - ρ)^(s - 1)` is a beta kernel on `(-t, t)`
  refine ((integrableOn_Ioo_sub_rpow_mul_sub_rpow hs hs (-t) t).mono_set
    (Ioo_subset_Ioo_left (by linarith))).congr_fun (fun ρ hρ ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [← Real.mul_rpow (by linarith [hρ.1]) (by linarith [hρ.2])]
  congr 1
  ring

/-- Away from `0`, `ρ ↦ (t² - ρ²)^(s - 1) ρ^(2 Re η + 1) f(ρ)` is integrable on `[m, t)` for
`s > 0`, `m > 0` and `f` continuous on `(0, t]`. -/
private lemma integrableOn_Ico_weight {η : ℂ} {s m t : ℝ} (hs : 0 < s) (hm0 : 0 < m) {f : ℝ → E}
    (hfC : ContinuousOn f (Ioc 0 t)) :
    IntegrableOn (fun ρ ↦ ((t ^ 2 - ρ ^ 2) ^ (s - 1) * ρ ^ (2 * η.re + 1)) • f ρ) (Ico m t) := by
  -- a bounded continuous factor multiplies an integrable weight
  have hc : ContinuousOn (fun ρ : ℝ ↦ ρ ^ (2 * η.re + 1) • f ρ) (Icc m t) :=
    (continuousOn_id.rpow_const fun ρ (hρ : ρ ∈ Icc m t) ↦
      Or.inl (hm0.trans_le hρ.1).ne').smul
      (hfC.mono fun ρ (hρ : ρ ∈ Icc m t) ↦ ⟨hm0.trans_le hρ.1, hρ.2⟩)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine IntegrableOn.congr_fun (Integrable.smul_bdd
    ((integrableOn_sq_sub_sq_rpow hs t).mono_set
      fun ρ (hρ : ρ ∈ Ico m t) ↦ ⟨hm0.trans_le hρ.1, hρ.2⟩) C
    ((hc.mono Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico) ?_)
    (fun ρ _ ↦ by rw [Pi.smul_apply', mul_smul]) measurableSet_Ico
  filter_upwards [ae_restrict_mem measurableSet_Ico] with ρ hρ
  exact hC ρ (Ico_subset_Icc_self hρ)

/-- If the integrand of `I^a_η f(r)` is integrable on `(0, r)` for some `r > 0` and `f` is
continuous on `(0, t]`, then `ρ ↦ (t² - ρ²)^(s - 1) ρ^(2 Re η + 1) f(ρ)` is integrable on
`(0, t)` for every `s > 0`. -/
private lemma integrableOn_weight_of_integrableOn {a η : ℂ} {s r t : ℝ} (hs : 0 < s)
    (hr : 0 < r) {f : ℝ → E} (hfC : ContinuousOn f (Ioc 0 t))
    (h : IntegrableOn
      (fun ρ ↦ (((r ^ 2 - ρ ^ 2 : ℝ) : ℂ) ^ (a - 1) * (ρ : ℂ) ^ (2 * η + 1)) • f ρ) (Ioo 0 r)) :
    IntegrableOn (fun ρ ↦ ((t ^ 2 - ρ ^ 2) ^ (s - 1) * ρ ^ (2 * η.re + 1)) • f ρ) (Ioo 0 t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Ioo_eq_empty (not_lt.2 ht)]
    exact integrableOn_empty
  -- split `(0, t)` at a point `m` below both `r` and `t`
  set m := min r t / 2 with hm
  have hm0 : 0 < m := half_pos (lt_min hr ht)
  have hmr : m < r := by linarith [min_le_left r t]
  have hmt : m < t := by linarith [min_le_right r t]
  have hsub : Ioo 0 t ⊆ Ioo 0 m ∪ Ico m t := fun ρ hρ ↦
    (lt_or_ge ρ m).imp (fun h' ↦ ⟨hρ.1, h'⟩) fun h' ↦ ⟨h', hρ.2⟩
  have hpos : ∀ ρ ∈ Icc 0 m, 0 < r ^ 2 - ρ ^ 2 ∧ 0 < t ^ 2 - ρ ^ 2 := fun ρ hρ ↦
    ⟨sub_pos.2 (pow_lt_pow_left₀ (hρ.2.trans_lt hmr) hρ.1 two_ne_zero),
      sub_pos.2 (pow_lt_pow_left₀ (hρ.2.trans_lt hmt) hρ.1 two_ne_zero)⟩
  refine IntegrableOn.mono_set (IntegrableOn.union ?_ ?_) hsub
  · -- near `0` the weight is at most a constant times the weight of `I^a_η`
    have hq : ContinuousOn (fun ρ : ℝ ↦ (t ^ 2 - ρ ^ 2) ^ (s - 1) / (r ^ 2 - ρ ^ 2) ^ (a.re - 1))
        (Icc 0 m) :=
      ((by fun_prop : Continuous fun ρ : ℝ ↦ t ^ 2 - ρ ^ 2).continuousOn.rpow_const fun ρ hρ ↦
        Or.inl (hpos ρ hρ).2.ne').div
      ((by fun_prop : Continuous fun ρ : ℝ ↦ r ^ 2 - ρ ^ 2).continuousOn.rpow_const fun ρ hρ ↦
        Or.inl (hpos ρ hρ).1.ne') fun ρ hρ ↦ (Real.rpow_pos_of_pos (hpos ρ hρ).1 _).ne'
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
    refine Integrable.mono' ((h.mono_set (Ioo_subset_Ioo_right hmr.le)).norm.const_mul C)
      ((Measurable.aestronglyMeasurable (by fun_prop : Measurable fun ρ : ℝ ↦
        (t ^ 2 - ρ ^ 2) ^ (s - 1) * ρ ^ (2 * η.re + 1))).smul
        (ContinuousOn.aestronglyMeasurable (hfC.mono (Ioo_subset_Ioc_self.trans
          (Ioc_subset_Ioc_right hmt.le))) measurableSet_Ioo)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    obtain ⟨h1, h2⟩ := hpos ρ (Ioo_subset_Icc_self hρ)
    have hq' := hC ρ (Ioo_subset_Icc_self hρ)
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg h2.le _) (Real.rpow_nonneg h1.le _)),
      div_le_iff₀ (Real.rpow_pos_of_pos h1 _)] at hq'
    have hre : (2 * η + 1).re = 2 * η.re + 1 := by simp
    rw [norm_smul, norm_smul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos h1,
      norm_cpow_eq_rpow_re_of_pos hρ.1, sub_re, one_re, hre,
      Real.norm_of_nonneg (Real.rpow_nonneg h2.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hρ.1.le _)]
    calc (t ^ 2 - ρ ^ 2) ^ (s - 1) * ρ ^ (2 * η.re + 1) * ‖f ρ‖
        ≤ C * (r ^ 2 - ρ ^ 2) ^ (a.re - 1) * ρ ^ (2 * η.re + 1) * ‖f ρ‖ := by
          have := Real.rpow_nonneg hρ.1.le (2 * η.re + 1)
          gcongr
      _ = _ := by ring
  · exact integrableOn_Ico_weight hs hm0 hfC

/-- **The composition law** of the left Erdélyi–Kober integrals,
`I^β_{η+α} I^α_η f(t) = I^{α+β}_η f(t)`, for `Re α, Re β > 0` and `f` continuous on `(0, t]`.
When `r ↦ r^(2 Re η + 1) ‖f(r)‖` is not integrable near `0`, both sides are the junk value `0`. -/
theorem erdelyiKoberIntegral_erdelyiKoberIntegral {α β η : ℂ} (hα : 0 < α.re)
    (hβ : 0 < β.re) {f : ℝ → E} {t : ℝ} (hfC : ContinuousOn f (Ioc 0 t)) :
    erdelyiKoberIntegral β (η + α) (erdelyiKoberIntegral α η f) t =
      erdelyiKoberIntegral (α + β) η f t := by
  by_cases hf : IntegrableOn
      (fun r ↦ ((t ^ 2 - r ^ 2) ^ (α.re + β.re - 1) * r ^ (2 * η.re + 1)) • f r) (Ioo 0 t)
  · exact erdelyiKoberIntegral_erdelyiKoberIntegral_of_integrableOn hα hβ hf
  -- otherwise the integrands of `I^α_η f(r)` for `0 < r < t` and of `I^{α+β}_η f(t)` are not
  -- integrable, and both sides are `0`
  have hab : 0 < α.re + β.re := by linarith
  rcases le_or_gt t 0 with ht | ht
  · exact absurd (by rw [Ioo_eq_empty (not_lt.2 ht)]; exact integrableOn_empty) hf
  rw [erdelyiKoberIntegral_def β, setIntegral_eq_zero_of_forall_eq_zero, smul_zero,
    erdelyiKoberIntegral_def, integral_undef, smul_zero]
  · exact fun h ↦ hf (integrableOn_weight_of_integrableOn hab ht hfC h)
  · intro r hr
    rw [erdelyiKoberIntegral_def α η f r, integral_undef
      (fun h ↦ hf (integrableOn_weight_of_integrableOn hab hr.1 hfC h)), smul_zero,
      smul_zero]

end TauCeti
