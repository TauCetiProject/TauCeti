/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.WeylFractionalIntegral.Quadratic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Beta.OneSubSq
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Erdélyi–Kober integrals

For complex `α`, `η` and `f : ℝ → E` with values in a complex normed space, the left and right
Erdélyi–Kober integrals are

* `I^α_η f(t) = 2 t^(-2α-2η) Γ(α)⁻¹ ∫_0^t (t² - r²)^(α-1) r^(2η+1) f(r) dr`,
* `K^α_η f(t) = 2 t^(2η) Γ(α)⁻¹ ∫_t^∞ (r² - t²)^(α-1) r^(-2α-2η+1) f(r) dr`.

All powers are principal complex powers of positive reals. The operators are meant for
`Re α > 0` and `t > 0`; like every Bochner integral they are the junk value `0` where the
defining integral does not converge absolutely, and at `α = 0, -1, -2, …` the factor `Γ(α)⁻¹`
vanishes.

Both reduce to the Weyl integral `I^α_-` (`TauCeti.weylIntegral`). The right operator is
`t^(2η) I^α_{-,2} (r ↦ r^(-2α-2η) f(r))(t)` with the quadratic Weyl integral `I^α_{-,2}`
(`TauCeti.weylIntegralSq`), and `I^α_η f(t)` is `t^(-2α-2η)` times the Weyl integral at `-t²` of
the profile `y ↦ (-y)^η f(√(-y))` on `(-∞, 0)`, extended by `0`. The power pairs and the
composition law follow from the power pair and the semigroup law of the Weyl integral, the left
power pair through Euler's beta integral.

## Main definitions

* `TauCeti.erdelyiKoberIntegral α η f t`: the left Erdélyi–Kober integral `I^α_η f(t)`.
* `TauCeti.erdelyiKoberIntegralRight α η f t`: the right Erdélyi–Kober integral `K^α_η f(t)`.

## Main results

* `TauCeti.erdelyiKoberIntegral_eq_weylIntegral` and
  `TauCeti.integrableOn_erdelyiKoberIntegrand_iff`: the Weyl form of `I^α_η f(t)` for `t ≥ 0`, and
  the equivalence of absolute convergence of the two integrals.
* `TauCeti.erdelyiKoberIntegral_cpow`: the power pair
  `I^α_η r^λ = Γ(η + λ/2 + 1) / Γ(η + λ/2 + 1 + α) t^λ` for `Re α > 0`, `Re (η + λ/2) > -1` and
  `t > 0`.
* `TauCeti.erdelyiKoberIntegralRight_eq_weylIntegralSq`:
  `K^α_η f(t) = t^(2η) I^α_{-,2} (r ↦ r^(-2α-2η) f(r))(t)`.
* `TauCeti.erdelyiKoberIntegralRight_cpow`: the power pair
  `K^α_η r^λ = Γ(η - λ/2) / Γ(α + η - λ/2) t^λ` for `Re α > 0`, `Re (η - λ/2) > 0` and `t > 0`.
* `TauCeti.erdelyiKoberIntegral_erdelyiKoberIntegral_of_integrableOn`: the composition law
  `I^β_{η+α} I^α_η f(t) = I^{α+β}_η f(t)` for `Re α, Re β > 0` when the integral
  defining `I^{α+β}_η f(t)` converges absolutely.
* `TauCeti.erdelyiKoberIntegral_erdelyiKoberIntegral`: the composition law for `f` continuous on
  `(0, t]`.

## References

* B. Rubin, *Introduction to Radon Transforms: With Elements of Fractional Calculus and Harmonic
  Analysis*, 2nd ed., Cambridge University Press, 2027, §2.6, (2.6.1)–(2.6.2), p. 64, and
  (2.6.7)–(2.6.10), p. 65.
* S. B. Yakubovich and Yu. F. Luchko, *The Hypergeometric Approach to Integral Transforms and
  Convolutions*, Kluwer, 1994, §3.3, Example 3.1, (3.90)–(3.92), p. 55, and (3.98), p. 56.
* I. N. Sneddon, *The Use of Integral Transforms*, McGraw-Hill, 1972, Problem 5-6, p. 345.
* The definitions are adapted from B. Braams,
  [lean-SFIT](https://github.com/bjbraams/lean-SFIT),
  `SFIT/FractionalIntegral/Basic/ErdelyiKober.lean`.
-/

public section

noncomputable section

open MeasureTheory Set Complex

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

/-- Almost everywhere agreement on the integration interval suffices for equality. -/
theorem erdelyiKoberIntegral_congr_ae {f g : ℝ → E} {t : ℝ}
    (h : f =ᵐ[volume.restrict (Ioo 0 t)] g) (α η : ℂ) :
    erdelyiKoberIntegral α η f t = erdelyiKoberIntegral α η g t := by
  rw [erdelyiKoberIntegral_def, erdelyiKoberIntegral_def]
  congr 1
  exact integral_congr_ae (h.mono fun _ he ↦ by simp only [he])

/-- The integral depends only on the profile on its integration interval. -/
theorem erdelyiKoberIntegral_congr {f g : ℝ → E} {t : ℝ} (h : EqOn f g (Ioo 0 t)) (α η : ℂ) :
    erdelyiKoberIntegral α η f t = erdelyiKoberIntegral α η g t :=
  erdelyiKoberIntegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo h) α η

/-- At order zero the Gamma denominator vanishes. -/
@[simp]
theorem erdelyiKoberIntegral_zero_left (η : ℂ) (f : ℝ → E) (t : ℝ) :
    erdelyiKoberIntegral 0 η f t = 0 := by
  simp [erdelyiKoberIntegral_def]

/-- At order one the left Erdélyi–Kober integral reduces to a weighted integral. -/
theorem erdelyiKoberIntegral_one (η : ℂ) (f : ℝ → E) (t : ℝ) :
    erdelyiKoberIntegral 1 η f t =
      (2 * (t : ℂ) ^ (-2 - 2 * η)) • ∫ r in Ioo 0 t, (r : ℂ) ^ (2 * η + 1) • f r := by
  simp [erdelyiKoberIntegral_def]

@[simp]
theorem erdelyiKoberIntegral_zero (α η : ℂ) (t : ℝ) :
    erdelyiKoberIntegral α η (0 : ℝ → E) t = 0 := by
  simp [erdelyiKoberIntegral_def]

@[simp]
theorem erdelyiKoberIntegral_const_smul (α η c : ℂ) (f : ℝ → E) (t : ℝ) :
    erdelyiKoberIntegral α η (c • f) t = c • erdelyiKoberIntegral α η f t := by
  simp only [erdelyiKoberIntegral_def, Pi.smul_apply, smul_comm _ c, integral_smul]

@[simp]
theorem erdelyiKoberIntegral_neg (α η : ℂ) (f : ℝ → E) (t : ℝ) :
    erdelyiKoberIntegral α η (-f) t = -erdelyiKoberIntegral α η f t := by
  simp [erdelyiKoberIntegral_def, integral_neg]

theorem erdelyiKoberIntegral_add {f g : ℝ → E} {α η : ℂ} {t : ℝ}
    (hf : IntegrableOn
      (fun r ↦ (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (2 * η + 1)) • f r) (Ioo 0 t))
    (hg : IntegrableOn
      (fun r ↦ (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (2 * η + 1)) • g r) (Ioo 0 t)) :
    erdelyiKoberIntegral α η (f + g) t =
      erdelyiKoberIntegral α η f t + erdelyiKoberIntegral α η g t := by
  simp only [erdelyiKoberIntegral_def, Pi.add_apply, smul_add, integral_add hf hg]

theorem erdelyiKoberIntegral_sub {f g : ℝ → E} {α η : ℂ} {t : ℝ}
    (hf : IntegrableOn
      (fun r ↦ (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (2 * η + 1)) • f r) (Ioo 0 t))
    (hg : IntegrableOn
      (fun r ↦ (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (2 * η + 1)) • g r) (Ioo 0 t)) :
    erdelyiKoberIntegral α η (f - g) t =
      erdelyiKoberIntegral α η f t - erdelyiKoberIntegral α η g t := by
  simp only [erdelyiKoberIntegral_def, Pi.sub_apply, smul_sub, integral_sub hf hg]

/-- Almost everywhere agreement on the integration interval suffices for equality. -/
theorem erdelyiKoberIntegralRight_congr_ae {f g : ℝ → E} {t : ℝ}
    (h : f =ᵐ[volume.restrict (Ioi t)] g) (α η : ℂ) :
    erdelyiKoberIntegralRight α η f t = erdelyiKoberIntegralRight α η g t := by
  rw [erdelyiKoberIntegralRight_def, erdelyiKoberIntegralRight_def]
  congr 1
  exact integral_congr_ae (h.mono fun _ he ↦ by simp only [he])

/-- The integral depends only on the profile on its integration interval. -/
theorem erdelyiKoberIntegralRight_congr {f g : ℝ → E} {t : ℝ} (h : EqOn f g (Ioi t)) (α η : ℂ) :
    erdelyiKoberIntegralRight α η f t = erdelyiKoberIntegralRight α η g t :=
  erdelyiKoberIntegralRight_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi h) α η

/-- At order zero the Gamma denominator vanishes. -/
@[simp]
theorem erdelyiKoberIntegralRight_zero_left (η : ℂ) (f : ℝ → E) (t : ℝ) :
    erdelyiKoberIntegralRight 0 η f t = 0 := by
  simp [erdelyiKoberIntegralRight_def]

/-- At order one the right Erdélyi–Kober integral reduces to a weighted integral. -/
theorem erdelyiKoberIntegralRight_one (η : ℂ) (f : ℝ → E) (t : ℝ) :
    erdelyiKoberIntegralRight 1 η f t =
      (2 * (t : ℂ) ^ (2 * η)) • ∫ r in Ioi t, (r : ℂ) ^ (-2 * η - 1) • f r := by
  simp [erdelyiKoberIntegralRight_def, show -2 - 2 * η + 1 = -2 * η - 1 by ring]

@[simp]
theorem erdelyiKoberIntegralRight_zero (α η : ℂ) (t : ℝ) :
    erdelyiKoberIntegralRight α η (0 : ℝ → E) t = 0 := by
  simp [erdelyiKoberIntegralRight_def]

@[simp]
theorem erdelyiKoberIntegralRight_const_smul (α η c : ℂ) (f : ℝ → E) (t : ℝ) :
    erdelyiKoberIntegralRight α η (c • f) t = c • erdelyiKoberIntegralRight α η f t := by
  simp only [erdelyiKoberIntegralRight_def, Pi.smul_apply, smul_comm _ c, integral_smul]

@[simp]
theorem erdelyiKoberIntegralRight_neg (α η : ℂ) (f : ℝ → E) (t : ℝ) :
    erdelyiKoberIntegralRight α η (-f) t = -erdelyiKoberIntegralRight α η f t := by
  simp [erdelyiKoberIntegralRight_def, integral_neg]

theorem erdelyiKoberIntegralRight_add {f g : ℝ → E} {α η : ℂ} {t : ℝ}
    (hf : IntegrableOn
      (fun r ↦ (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (-2 * α - 2 * η + 1)) • f r)
      (Ioi t))
    (hg : IntegrableOn
      (fun r ↦ (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (-2 * α - 2 * η + 1)) • g r)
      (Ioi t)) :
    erdelyiKoberIntegralRight α η (f + g) t =
      erdelyiKoberIntegralRight α η f t + erdelyiKoberIntegralRight α η g t := by
  simp only [erdelyiKoberIntegralRight_def, Pi.add_apply, smul_add, integral_add hf hg]

theorem erdelyiKoberIntegralRight_sub {f g : ℝ → E} {α η : ℂ} {t : ℝ}
    (hf : IntegrableOn
      (fun r ↦ (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (-2 * α - 2 * η + 1)) • f r)
      (Ioi t))
    (hg : IntegrableOn
      (fun r ↦ (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (-2 * α - 2 * η + 1)) • g r)
      (Ioi t)) :
    erdelyiKoberIntegralRight α η (f - g) t =
      erdelyiKoberIntegralRight α η f t - erdelyiKoberIntegralRight α η g t := by
  simp only [erdelyiKoberIntegralRight_def, Pi.sub_apply, smul_sub, integral_sub hf hg]

/-- The Weyl integrand of a function supported on `(-∞, 0)`, at the point `-T`, is supported on
`(-∞, T)`. -/
private lemma cpow_smul_indicator_Iio (α : ℂ) (g : ℝ → E) (T : ℝ) :
    (fun s : ℝ ↦ (s : ℂ) ^ (α - 1) • (Iio 0).indicator g (-T + s)) =
      (Iio T).indicator fun s : ℝ ↦ (s : ℂ) ^ (α - 1) • g (-T + s) := by
  have h : (fun s : ℝ ↦ -T + s) ⁻¹' Iio 0 = Iio T := by
    ext s
    simp
  rw [indicator_smul]
  funext s
  rw [← indicator_comp_right (fun s : ℝ ↦ -T + s), h]
  rfl

private lemma weylIntegral_indicator_Iio_neg (α : ℂ) (g : ℝ → E) (T : ℝ) :
    weylIntegral α ((Iio 0).indicator g) (-T) =
      (Gamma α)⁻¹ • ∫ s in Ioo 0 T, (s : ℂ) ^ (α - 1) • g (-T + s) := by
  rw [weylIntegral_def, cpow_smul_indicator_Iio, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio]

private lemma sub_sq_substitution {t : ℝ} (ht : 0 ≤ t) :
    (fun r : ℝ ↦ t ^ 2 - r ^ 2) '' Ioo 0 t = Ioo 0 (t ^ 2) ∧
    (∀ r ∈ Ioo 0 t, HasDerivWithinAt (fun x ↦ t ^ 2 - x ^ 2) (-(2 * r)) (Ioo 0 t) r) ∧
    InjOn (fun r ↦ t ^ 2 - r ^ 2) (Ioo 0 t) := by
  refine ⟨by rw [Real.image_sub_sq_Ioo ht, sub_self], fun r _ ↦ ?_,
    (Real.strictAntiOn_sub_sq (t ^ 2)).injOn.mono fun _ hr ↦ hr.1.le⟩
  simpa using ((hasDerivAt_pow 2 r).const_sub (t ^ 2)).hasDerivWithinAt (s := Ioo 0 t)

private lemma integral_sub_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} (ht : 0 ≤ t) (g : ℝ → F) :
    ∫ s in Ioo 0 (t ^ 2), g s = ∫ r in Ioo 0 t, |-(2 * r)| • g (t ^ 2 - r ^ 2) := by
  obtain ⟨him, hd, hinj⟩ := sub_sq_substitution ht
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]

private lemma integrableOn_sub_sq_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} (ht : 0 ≤ t) (g : ℝ → F) :
    IntegrableOn g (Ioo 0 (t ^ 2)) ↔
      IntegrableOn (fun r ↦ |-(2 * r)| • g (t ^ 2 - r ^ 2)) (Ioo 0 t) := by
  obtain ⟨him, hd, hinj⟩ := sub_sq_substitution ht
  rw [← him, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj]

/-- The substitution `s = t² - r²` turns the integrand of the Weyl form into twice the integrand
of the left Erdélyi–Kober integral. -/
private lemma abs_deriv_smul_weylIntegrand (α η : ℂ) (f : ℝ → E) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    |-(2 * r)| • (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) •
      ((-(-t ^ 2 + (t ^ 2 - r ^ 2)) : ℝ) : ℂ) ^ η • f √(-(-t ^ 2 + (t ^ 2 - r ^ 2)))) =
        (2 : ℂ) • (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (2 * η + 1)) • f r := by
  have hy : -(-t ^ 2 + (t ^ 2 - r ^ 2)) = r ^ 2 := by ring
  rw [hy, Real.sqrt_sq hr.le, abs_neg, abs_of_pos (by positivity)]
  rw [← Complex.coe_smul, ← ofReal_mul_ofReal_sq_cpow hr η]
  simp only [smul_smul, ofReal_mul, ofReal_ofNat]
  congr 1
  ring

/-- The **Weyl form** of the left Erdélyi–Kober integral: for `t ≥ 0`,
`I^α_η f(t) = t^(-2α-2η) I^α_- g(-t²)`, where `g(y) = (-y)^η f(√(-y))` for `y < 0` and
`g(y) = 0` for `y ≥ 0`. -/
theorem erdelyiKoberIntegral_eq_weylIntegral (α η : ℂ) (f : ℝ → E) {t : ℝ} (ht : 0 ≤ t) :
    erdelyiKoberIntegral α η f t = (t : ℂ) ^ (-2 * α - 2 * η) •
      weylIntegral α ((Iio 0).indicator fun y ↦ ((-y : ℝ) : ℂ) ^ η • f √(-y)) (-t ^ 2) := by
  rw [erdelyiKoberIntegral_def, weylIntegral_indicator_Iio_neg]
  rw [integral_sub_sq ht]
  rw [setIntegral_congr_fun measurableSet_Ioo
      fun r hr ↦ abs_deriv_smul_weylIntegrand α η f t hr.1]
  rw [integral_smul]
  simp only [smul_smul]
  congr 1
  ring

/-- The integral defining `I^α_η f(t)`, `t ≥ 0`, converges absolutely if and only if the Weyl
integral of `TauCeti.erdelyiKoberIntegral_eq_weylIntegral` does. -/
theorem integrableOn_erdelyiKoberIntegrand_iff {α η : ℂ} {f : ℝ → E} {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn
        (fun r ↦ (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (2 * η + 1)) • f r) (Ioo 0 t) ↔
      IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ (α - 1) •
        (Iio 0).indicator (fun y ↦ ((-y : ℝ) : ℂ) ^ η • f √(-y)) (-t ^ 2 + s)) (Ioi 0) := by
  rw [cpow_smul_indicator_Iio, integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet,
    Iio_inter_Ioi]
  rw [integrableOn_sub_sq_iff ht]
  rw [integrableOn_congr_fun (g := fun r ↦ (2 : ℂ) • _)
      (fun r (hr : r ∈ Ioo 0 t) ↦ abs_deriv_smul_weylIntegrand α η f t hr.1) measurableSet_Ioo]
  exact (integrable_fun_smul_iff two_ne_zero _).symm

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
    rw [hy, ← sqrt_ofReal_of_nonneg hpos.le, sqrt_cpow]
    simp only [smul_eq_mul, hγ, add_sub_cancel_right]
    rw [← cpow_add _ _ (ofReal_ne_zero.2 hpos.ne'), ofReal_sub]
  have hpow : (t : ℂ) ^ lam = (t : ℂ) ^ (-2 * α - 2 * η) * (t : ℂ) ^ (2 * (α + γ - 1)) := by
    rw [← cpow_add _ _ ht0, hγ]
    congr 1
    ring
  rw [erdelyiKoberIntegral_eq_weylIntegral α η _ ht.le, weylIntegral_indicator_Iio_neg, hint]
  rw [ofReal_pow, ofReal_pow_cpow ht.le 2, betaIntegral_eq_Gamma_mul_div α γ hα hγre]
  rw [hpow, add_comm γ α]
  simp only [Nat.cast_ofNat, smul_eq_mul]
  field_simp [Gamma_ne_zero_of_re_pos hα]

/-- Away from zero the extra factor of `r` can be absorbed into the complex power. -/
private lemma erdelyiKoberIntegrandRight_ae_eq (α η : ℂ) (f : ℝ → E) (t : ℝ) :
    (fun r ↦ (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (-2 * α - 2 * η + 1)) • f r)
      =ᵐ[volume.restrict (Ioi t)] fun r ↦
        (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • (r : ℂ) ^ (-2 * α - 2 * η) • f r := by
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume 0)] with r hr
  rw [smul_smul, cpow_add _ _ (ofReal_ne_zero.2 hr), cpow_one]
  congr 1
  ring

/-- Absolute convergence of the right integral is equivalent to that of its quadratic Weyl form. -/
theorem integrableOn_erdelyiKoberIntegrandRight_iff {α η : ℂ} {f : ℝ → E} {t : ℝ} :
    IntegrableOn
      (fun r ↦ (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (-2 * α - 2 * η + 1)) • f r)
      (Ioi t) ↔
    IntegrableOn (fun r ↦ (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) •
      (r : ℂ) ^ (-2 * α - 2 * η) • f r) (Ioi t) :=
  integrable_congr (erdelyiKoberIntegrandRight_ae_eq α η f t)

/-- The right Erdélyi–Kober integral through the quadratic Weyl integral:
`K^α_η f(t) = t^(2η) I^α_{-,2} (r ↦ r^(-2α-2η) f(r))(t)`. -/
theorem erdelyiKoberIntegralRight_eq_weylIntegralSq (α η : ℂ) (f : ℝ → E) (t : ℝ) :
    erdelyiKoberIntegralRight α η f t =
      (t : ℂ) ^ (2 * η) • weylIntegralSq α (fun r ↦ (r : ℂ) ^ (-2 * α - 2 * η) • f r) t := by
  rw [erdelyiKoberIntegralRight_def, weylIntegralSq_def, smul_smul]
  congr 1
  · ring
  exact integral_congr_ae (erdelyiKoberIntegrandRight_ae_eq α η f t)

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
      ← sqrt_ofReal_of_nonneg hu0.le, sqrt_cpow]
    congr 1
    ring
  have hpow : (t : ℂ) ^ lam =
      (t : ℂ) ^ (2 * η) * (t : ℂ) ^ (2 * (α - (α + η - lam / 2))) := by
    rw [← cpow_add _ _ ht0]
    congr 1
    ring
  rw [erdelyiKoberIntegralRight_eq_weylIntegralSq,
    weylIntegralSq_eq_weylIntegral_comp_sqrt α _ ht.le]
  rw [weylIntegral_congr hprofile, weylIntegral_cpow_neg hα hαμ hT.le]
  rw [ofReal_pow, ofReal_pow_cpow ht.le 2, hpow]
  simp only [Nat.cast_ofNat, smul_eq_mul, show α + η - lam / 2 - α = η - lam / 2 by ring]
  ring

/-- **The composition law** of the left Erdélyi–Kober integrals: for `Re α, Re β > 0`,
`I^β_{η+α} I^α_η f(t) = I^{α+β}_η f(t)` whenever the integral defining the right side converges
absolutely. For `t ≤ 0` both sides are `0`. -/
theorem erdelyiKoberIntegral_erdelyiKoberIntegral_of_integrableOn {α β η : ℂ} (hα : 0 < α.re)
    (hβ : 0 < β.re) {f : ℝ → E} {t : ℝ}
    (hf : IntegrableOn
      (fun r ↦ (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α + β - 1) * (r : ℂ) ^ (2 * η + 1)) • f r) (Ioo 0 t)) :
    erdelyiKoberIntegral β (η + α) (erdelyiKoberIntegral α η f) t =
      erdelyiKoberIntegral (α + β) η f t := by
  rcases le_or_gt t 0 with ht | ht
  · simp only [erdelyiKoberIntegral_def, Ioo_eq_empty (not_lt.2 ht), Measure.restrict_empty,
      integral_zero_measure, smul_zero]
  set g : ℝ → E := (Iio 0).indicator fun y ↦ ((-y : ℝ) : ℂ) ^ η • f √(-y) with hg
  rw [add_comm α] at hf
  -- the inner integral, read in the Weyl form, is the Weyl integral of `g`
  have hinner : EqOn ((Iio 0).indicator fun y ↦
      ((-y : ℝ) : ℂ) ^ (η + α) • erdelyiKoberIntegral α η f √(-y)) (weylIntegral α g)
        (Ioi (-t ^ 2)) := by
    intro y _
    by_cases hy : y < 0
    · have hy0 : 0 < -y := neg_pos.2 hy
      rw [indicator_of_mem hy, erdelyiKoberIntegral_eq_weylIntegral α η f (Real.sqrt_nonneg _)]
      simp only [Real.sq_sqrt hy0.le, neg_neg, smul_smul]
      rw [← sqrt_ofReal_of_nonneg hy0.le, sqrt_cpow, ← cpow_add _ _ (ofReal_ne_zero.2 hy0.ne')]
      simp only [show η + α + (-2 * α - 2 * η) / 2 = 0 by ring, cpow_zero, one_smul, hg]
    · rw [indicator_of_notMem hy, weylIntegral_def, setIntegral_eq_zero_of_forall_eq_zero,
        smul_zero]
      intro s hs
      have hys : y + s ∉ Iio 0 := fun h ↦ hy (by linarith [mem_Iio.1 h, mem_Ioi.1 hs])
      rw [hg, indicator_of_notMem hys, smul_zero]
  rw [erdelyiKoberIntegral_eq_weylIntegral β (η + α) _ ht.le, weylIntegral_congr hinner,
    weylIntegral_weylIntegral hβ hα ((integrableOn_erdelyiKoberIntegrand_iff ht.le).1 hf),
    erdelyiKoberIntegral_eq_weylIntegral (α + β) η f ht.le,
    add_comm β α, show -2 * β - 2 * (η + α) = -2 * (α + β) - 2 * η by ring]

/-- If the integral defining `I^a_η f(r)` converges absolutely for some `r > 0` and `f` is
continuous on `(0, t]`, then so does the integral defining `I^c_η f(t)` for every `c` with
`Re c > 0`. -/
private lemma integrableOn_erdelyiKoberIntegrand_of_integrableOn {a c η : ℂ} {r t : ℝ}
    (hc : 0 < c.re) (hr : 0 < r) {f : ℝ → E} (hfC : ContinuousOn f (Ioc 0 t))
    (h : IntegrableOn
      (fun ρ ↦ (((r ^ 2 - ρ ^ 2 : ℝ) : ℂ) ^ (a - 1) * (ρ : ℂ) ^ (2 * η + 1)) • f ρ) (Ioo 0 r)) :
    IntegrableOn
      (fun ρ ↦ (((t ^ 2 - ρ ^ 2 : ℝ) : ℂ) ^ (c - 1) * (ρ : ℂ) ^ (2 * η + 1)) • f ρ) (Ioo 0 t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Ioo_eq_empty (not_lt.2 ht)]
    exact integrableOn_empty
  -- split `(0, t)` at a point `m` below both `r` and `t`
  obtain ⟨m, hm0, hm⟩ := exists_between (lt_min hr ht)
  obtain ⟨hmr, hmt⟩ := lt_min_iff.1 hm
  have hslit : ∀ T, m < T → ∀ ρ ∈ Icc 0 m, ((T ^ 2 - ρ ^ 2 : ℝ) : ℂ) ∈ slitPlane :=
    fun T hT ρ hρ ↦ ofReal_mem_slitPlane.2
      (sub_pos.2 (pow_lt_pow_left₀ (hρ.2.trans_lt hT) hρ.1 two_ne_zero))
  refine IntegrableOn.mono_set (IntegrableOn.union ?_ ?_) (Ioo_subset_Ioo_union_Ico (b := m))
  · -- near `0` the ratio of the two kernels is continuous
    have hq : ContinuousOn (fun ρ : ℝ ↦
        ((t ^ 2 - ρ ^ 2 : ℝ) : ℂ) ^ (c - 1) / ((r ^ 2 - ρ ^ 2 : ℝ) : ℂ) ^ (a - 1)) (Icc 0 m) :=
      (ContinuousOn.cpow_const (by fun_prop) (hslit t hmt)).div
        (ContinuousOn.cpow_const (by fun_prop) (hslit r hmr)) fun ρ hρ ↦
          cpow_ne_zero_iff.2 (.inl (slitPlane_ne_zero (hslit r hmr ρ hρ)))
    refine ((h.mono_set (Ioo_subset_Ioo_right hmr.le)).continuousOn_smul_of_subset hq
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self).congr_fun (fun ρ hρ ↦ ?_)
      measurableSet_Ioo
    dsimp only
    rw [smul_smul, ← mul_assoc, div_mul_cancel₀ _ (cpow_ne_zero_iff.2
      (.inl (slitPlane_ne_zero (hslit r hmr ρ (Ioo_subset_Icc_self hρ)))))]
  · -- away from `0` the remaining factor is continuous
    have hg : ContinuousOn (fun ρ : ℝ ↦ (ρ : ℂ) ^ (2 * η + 1) • f ρ) (Icc m t) :=
      (ContinuousOn.cpow_const (by fun_prop) fun ρ (hρ : ρ ∈ Icc m t) ↦
        ofReal_mem_slitPlane.2 (hm0.trans_le hρ.1)).smul
        (hfC.mono fun ρ (hρ : ρ ∈ Icc m t) ↦ ⟨hm0.trans_le hρ.1, hρ.2⟩)
    simpa only [mul_smul] using ((integrableOn_sq_sub_sq_cpow hc t).mono_set
      fun ρ (hρ : ρ ∈ Ico m t) ↦ ⟨hm0.trans_le hρ.1, hρ.2⟩).smul_continuousOn_of_subset hg
        measurableSet_Ico isCompact_Icc Ico_subset_Icc_self

/-- **The composition law** of the left Erdélyi–Kober integrals,
`I^β_{η+α} I^α_η f(t) = I^{α+β}_η f(t)`, for `Re α, Re β > 0` and `f` continuous on `(0, t]`.
When `r ↦ r^(2 Re η + 1) ‖f(r)‖` is not integrable near `0`, both sides are the junk value `0`. -/
theorem erdelyiKoberIntegral_erdelyiKoberIntegral {α β η : ℂ} (hα : 0 < α.re)
    (hβ : 0 < β.re) {f : ℝ → E} {t : ℝ} (hfC : ContinuousOn f (Ioc 0 t)) :
    erdelyiKoberIntegral β (η + α) (erdelyiKoberIntegral α η f) t =
      erdelyiKoberIntegral (α + β) η f t := by
  by_cases hf : IntegrableOn
      (fun r ↦ (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α + β - 1) * (r : ℂ) ^ (2 * η + 1)) • f r) (Ioo 0 t)
  · exact erdelyiKoberIntegral_erdelyiKoberIntegral_of_integrableOn hα hβ hf
  -- otherwise the integrals defining `I^{α+β}_η f(t)` and `I^α_η f(r)` for `0 < r < t` diverge,
  -- and both sides are `0`
  have hab : 0 < (α + β).re := add_pos hα hβ
  rw [erdelyiKoberIntegral_def β, setIntegral_eq_zero_of_forall_eq_zero, smul_zero,
    erdelyiKoberIntegral_def, integral_undef hf, smul_zero]
  intro r hr
  rw [erdelyiKoberIntegral_def α η f r, integral_undef (fun h ↦
    hf (integrableOn_erdelyiKoberIntegrand_of_integrableOn hab hr.1 hfC h)), smul_zero, smul_zero]

end TauCeti
