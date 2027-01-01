/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Complex.PoleSeries
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.Series
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# Generalized sine and cosine integrals

The generalized sine and cosine integrals of complex order `a` (DLMF §8.21). The functions
`Si(a, z)` and `Ci(a, z)` are defined by their power series (DLMF 8.21.14–8.21.15),
`Si(a, z) = z^a ∑ₖ (−1)ᵏ z^{2k+1} / ((2k + a + 1) (2k + 1)!)` and
`Ci(a, z) = z^a ∑ₖ (−1)ᵏ z^{2k} / ((2k + a) (2k)!)`, with the principal power `z^a`; the tails
`si(a, z)` and `ci(a, z)` are defined by DLMF 8.21.1,
`ci(a, z) ± i si(a, z) = e^{±πia/2} Γ(a, z e^{∓πi/2})`, through the upper incomplete Gamma
function `Complex.upperIncompleteGammaLog` on the logarithmic plane, at `w = log z ∓ πi/2`.

## Main definitions

* `generalizedSinIntegral`, `generalizedCosIntegral`: `Si(a, z)` and `Ci(a, z)`.
* `generalizedSinIntegralTail`, `generalizedCosIntegralTail`: `si(a, z)` and `ci(a, z)`.

## Main results

* `generalizedCosIntegralTail_add_I_mul_generalizedSinIntegralTail`,
  `generalizedCosIntegralTail_sub_I_mul_generalizedSinIntegralTail`: DLMF 8.21.1;
  `generalizedCosIntegralTail_add_I_mul_generalizedSinIntegralTail_of_neg_pi_div_two_lt_arg`,
  `generalizedCosIntegralTail_sub_I_mul_generalizedSinIntegralTail_of_arg_lt_pi_div_two`:
  its form with the principal `Γ(a, ∓iz)`, for `z ≠ 0` with `−π/2 < arg z`, resp. `arg z < π/2`
  (in particular on the positive axis).
* `generalizedCosIntegral_add_I_mul_generalizedSinIntegral`,
  `generalizedCosIntegral_sub_I_mul_generalizedSinIntegral`: DLMF 8.21.2 in Tricomi's
  form `Ci(a, z) ± i Si(a, z) = Γ(a) z^a γ*(a, ∓iz)`, for `a ∉ −ℕ` and every `z`;
  `generalizedCosIntegral_add_I_mul_generalizedSinIntegral_of_neg_pi_div_two_lt_arg`,
  `generalizedCosIntegral_sub_I_mul_generalizedSinIntegral_of_arg_le_pi_div_two`:
  DLMF 8.21.2 with the principal `γ(a, ∓iz)`, for `a ∉ −ℕ` and `−π/2 < arg z`, resp.
  `arg z ≤ π/2`.
* `differentiable_generalizedSinIntegralTail_left`,
  `differentiable_generalizedCosIntegralTail_left`: `si(·, z)` and `ci(·, z)` are entire.
* `analyticAt_generalizedSinIntegral_left`,
  `analyticAt_generalizedCosIntegral_left`: `Si(·, z)` is analytic off
  `{−1, −3, −5, …}` and `Ci(·, z)` off `{0, −2, −4, …}`;
  `tendsto_mul_generalizedSinIntegral_left`,
  `tendsto_mul_generalizedCosIntegral_left`: for `z ≠ 0` these points are simple poles,
  with residues `(−1)ⁿ / (2n + 1)!` at `a = −(2n + 1)` and `(−1)ⁿ / (2n)!` at `a = −2n`.
* `generalizedSinIntegral_zero_left`, `generalizedSinIntegral_one_left`,
  `generalizedCosIntegral_one_left`: `Si(0, z) = Si(z)`, `Si(1, z) = 1 − cos z` and
  `Ci(1, z) = sin z`;
  `generalizedSinIntegralTail_one_left`, `generalizedCosIntegralTail_one_left`,
  `generalizedSinIntegralTail_zero_left`, `generalizedCosIntegralTail_zero_left`: for `z ≠ 0`,
  `si(1, z) = cos z`, `ci(1, z) = −sin z`, `si(0, z) = −si(z)` and `ci(0, z) = −Ci(z)`.
* `neg_cosIntegral_sub_mul_sinIntegralTail`: DLMF 8.21.1 at order `0`, for both signs `s = ±1`:
  `−Ci(z) − s i si(z) = Γ(0, z e^{−sπi/2})` for `z ≠ 0`.

At a pole of `Si(·, z)` or `Ci(·, z)` the term of the series with the vanishing denominator takes
the junk value `0`. At `z = 0` the tails take junk values: there `log z` is Mathlib's `log 0 = 0`.

## References

* *NIST Digital Library of Mathematical Functions*, §8.21, <https://dlmf.nist.gov/8.21>.

The definitions and the statements follow B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/IncompleteGamma/SineCosine/GeneralizedIntegrals.lean` (`genUpperTrig_gamma`,
`genSinInt_parameter_analytic`, `genSinInt_parameter_residue` and their cosine analogues), where
the lower functions are defined on the logarithmic plane; the proofs here are written for the
power series and Tau Ceti's incomplete Gamma API.
-/

public section

noncomputable section

open Complex Filter
open scoped Real Topology Nat

namespace TauCeti

/-! ### Definitions -/

/-- The generalized sine integral `Si(a, z) = z^a ∑ₖ (−1)ᵏ z^{2k+1} / ((2k + a + 1) (2k + 1)!)`
(DLMF 8.21.14), with the principal power `z^a`. It is analytic in `a` off `{−1, −3, −5, …}`
(`TauCeti.analyticAt_generalizedSinIntegral_left`); at those points the term with the vanishing
denominator is `0`. -/
def generalizedSinIntegral (a z : ℂ) : ℂ :=
  z ^ a * ∑' k : ℕ, (-1 : ℂ) ^ k * z ^ (2 * k + 1) / ((2 * k + a + 1) * ((2 * k + 1)! : ℂ))

/-- The defining power series DLMF 8.21.14. -/
theorem generalizedSinIntegral_def (a z : ℂ) :
    generalizedSinIntegral a z =
      z ^ a * ∑' k : ℕ, (-1 : ℂ) ^ k * z ^ (2 * k + 1) / ((2 * k + a + 1) * ((2 * k + 1)! : ℂ)) :=
  (rfl)

/-- The generalized cosine integral `Ci(a, z) = z^a ∑ₖ (−1)ᵏ z^{2k} / ((2k + a) (2k)!)`
(DLMF 8.21.15), with the principal power `z^a`. It is analytic in `a` off `{0, −2, −4, …}`
(`TauCeti.analyticAt_generalizedCosIntegral_left`); at those points the term with the vanishing
denominator is `0`. -/
def generalizedCosIntegral (a z : ℂ) : ℂ :=
  z ^ a * ∑' k : ℕ, (-1 : ℂ) ^ k * z ^ (2 * k) / ((2 * k + a) * ((2 * k)! : ℂ))

/-- The defining power series DLMF 8.21.15. -/
theorem generalizedCosIntegral_def (a z : ℂ) :
    generalizedCosIntegral a z =
      z ^ a * ∑' k : ℕ, (-1 : ℂ) ^ k * z ^ (2 * k) / ((2 * k + a) * ((2 * k)! : ℂ)) :=
  (rfl)

/-- The generalized tail sine integral `si(a, z)`, defined by DLMF 8.21.1 as
`(e^{πia/2} Γ(a, z e^{−πi/2}) − e^{−πia/2} Γ(a, z e^{πi/2})) / (2i)` with
`Γ(a, z e^{∓πi/2}) = upperIncompleteGammaLog a (log z ∓ πi/2)`. It is entire in `a`
(`TauCeti.differentiable_generalizedSinIntegralTail_left`). At `z = 0` its value is junk. -/
def generalizedSinIntegralTail (a z : ℂ) : ℂ :=
  (cexp (π * I * a / 2) * upperIncompleteGammaLog a (Complex.log z - π * I / 2) -
    cexp (-(π * I * a / 2)) * upperIncompleteGammaLog a (Complex.log z + π * I / 2)) / (2 * I)

/-- The defining formula DLMF 8.21.1 of `si(a, z)`. -/
theorem generalizedSinIntegralTail_def (a z : ℂ) :
    generalizedSinIntegralTail a z =
      (cexp (π * I * a / 2) * upperIncompleteGammaLog a (Complex.log z - π * I / 2) -
        cexp (-(π * I * a / 2)) * upperIncompleteGammaLog a (Complex.log z + π * I / 2)) /
          (2 * I) :=
  (rfl)

/-- The generalized tail cosine integral `ci(a, z)`, defined by DLMF 8.21.1 as
`(e^{πia/2} Γ(a, z e^{−πi/2}) + e^{−πia/2} Γ(a, z e^{πi/2})) / 2` with
`Γ(a, z e^{∓πi/2}) = upperIncompleteGammaLog a (log z ∓ πi/2)`. It is entire in `a`
(`TauCeti.differentiable_generalizedCosIntegralTail_left`). At `z = 0` its value is junk. -/
def generalizedCosIntegralTail (a z : ℂ) : ℂ :=
  (cexp (π * I * a / 2) * upperIncompleteGammaLog a (Complex.log z - π * I / 2) +
    cexp (-(π * I * a / 2)) * upperIncompleteGammaLog a (Complex.log z + π * I / 2)) / 2

/-- The defining formula DLMF 8.21.1 of `ci(a, z)`. -/
theorem generalizedCosIntegralTail_def (a z : ℂ) :
    generalizedCosIntegralTail a z =
      (cexp (π * I * a / 2) * upperIncompleteGammaLog a (Complex.log z - π * I / 2) +
        cexp (-(π * I * a / 2)) * upperIncompleteGammaLog a (Complex.log z + π * I / 2)) / 2 :=
  (rfl)

/-! ### DLMF 8.21.1 -/

/-- **DLMF 8.21.1**, upper sign: `ci(a, z) + i si(a, z) = e^{πia/2} Γ(a, z e^{−πi/2})`. -/
theorem generalizedCosIntegralTail_add_I_mul_generalizedSinIntegralTail (a z : ℂ) :
    generalizedCosIntegralTail a z + I * generalizedSinIntegralTail a z =
      cexp (π * I * a / 2) * upperIncompleteGammaLog a (Complex.log z - π * I / 2) := by
  rw [generalizedCosIntegralTail_def, generalizedSinIntegralTail_def, mul_div_assoc',
    mul_comm (2 : ℂ) I, mul_div_mul_left _ _ I_ne_zero]
  ring

/-- **DLMF 8.21.1**, lower sign: `ci(a, z) − i si(a, z) = e^{−πia/2} Γ(a, z e^{πi/2})`. -/
theorem generalizedCosIntegralTail_sub_I_mul_generalizedSinIntegralTail (a z : ℂ) :
    generalizedCosIntegralTail a z - I * generalizedSinIntegralTail a z =
      cexp (-(π * I * a / 2)) * upperIncompleteGammaLog a (Complex.log z + π * I / 2) := by
  rw [generalizedCosIntegralTail_def, generalizedSinIntegralTail_def, mul_div_assoc',
    mul_comm (2 : ℂ) I, mul_div_mul_left _ _ I_ne_zero]
  ring

/-- **DLMF 8.21.1** with the principal `Γ(a, −iz)`, upper sign:
`ci(a, z) + i si(a, z) = e^{πia/2} Γ(a, −iz)` for `z ≠ 0` with `−π/2 < arg z`. -/
theorem generalizedCosIntegralTail_add_I_mul_generalizedSinIntegralTail_of_neg_pi_div_two_lt_arg
    (a : ℂ) {z : ℂ} (hz : z ≠ 0) (harg : -(π / 2) < arg z) :
    generalizedCosIntegralTail a z + I * generalizedSinIntegralTail a z =
      cexp (π * I * a / 2) * upperIncompleteGamma a (-I * z) := by
  have hlog := log_neg_I_mul hz harg
  have hw : -I * z ∈ slitPlane := by
    refine mem_slitPlane_iff_arg.mpr ⟨?_, mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz⟩
    rw [arg_neg_I_mul hz harg]
    linarith [arg_le_pi z, Real.pi_pos]
  rw [generalizedCosIntegralTail_add_I_mul_generalizedSinIntegralTail,
    mul_div_right_comm (π : ℂ) I 2, ← hlog, upperIncompleteGammaLog_log hw]

/-- **DLMF 8.21.1** with the principal `Γ(a, iz)`, lower sign:
`ci(a, z) − i si(a, z) = e^{−πia/2} Γ(a, iz)` for `z ≠ 0` with `arg z < π/2`. -/
theorem generalizedCosIntegralTail_sub_I_mul_generalizedSinIntegralTail_of_arg_lt_pi_div_two
    (a : ℂ) {z : ℂ} (hz : z ≠ 0) (harg : arg z < π / 2) :
    generalizedCosIntegralTail a z - I * generalizedSinIntegralTail a z =
      cexp (-(π * I * a / 2)) * upperIncompleteGamma a (I * z) := by
  have hlog := log_I_mul hz harg.le
  have hw : I * z ∈ slitPlane := by
    refine mem_slitPlane_iff_arg.mpr ⟨?_, mul_ne_zero I_ne_zero hz⟩
    rw [arg_I_mul hz harg.le]
    linarith [neg_pi_lt_arg z, Real.pi_pos]
  rw [generalizedCosIntegralTail_sub_I_mul_generalizedSinIntegralTail,
    mul_div_right_comm (π : ℂ) I 2, ← hlog, upperIncompleteGammaLog_log hw]

/-! ### The power series as series of simple poles in the order -/

/-- Along an injective `f`, the series `∑ₖ (−1)ᵏ z^{f k} / ((f k)! f k)` converges and the poles
`−f k` tend to infinity. -/
private theorem summable_coeff_and_tendsto {f : ℕ → ℕ} (hf : Function.Injective f) (z : ℂ) :
    (Summable fun k ↦ (-1 : ℂ) ^ k * z ^ f k / ((f k)! : ℂ) / (f k : ℂ)) ∧
      Tendsto (fun k ↦ ‖((f k : ℕ) : ℂ)‖) cofinite atTop := by
  refine ⟨((Real.summable_pow_div_factorial ‖z‖).comp_injective hf).of_norm_bounded
    fun k ↦ ?_, ?_⟩
  · rw [norm_div, Complex.norm_natCast]
    refine (div_nat_le_self_of_nonneg (norm_nonneg _) (f k)).trans_eq ?_
    simp [norm_pow]
  · simp only [Complex.norm_natCast, Nat.cofinite_eq_atTop]
    exact tendsto_natCast_atTop_atTop.comp hf.nat_tendsto_atTop

/-- The terms of the sine series as simple poles in `a`. -/
private theorem sin_term_eq (a z : ℂ) (k : ℕ) :
    (-1 : ℂ) ^ k * z ^ (2 * k + 1) / ((2 * k + a + 1) * ((2 * k + 1)! : ℂ)) =
      (-1) ^ k * z ^ (2 * k + 1) / ((2 * k + 1)! : ℂ) / (a + ((2 * k + 1 : ℕ) : ℂ)) := by
  rw [div_div]
  congr 1
  push_cast
  ring

/-- The terms of the cosine series as simple poles in `a`. -/
private theorem cos_term_eq (a z : ℂ) (k : ℕ) :
    (-1 : ℂ) ^ k * z ^ (2 * k) / ((2 * k + a) * ((2 * k)! : ℂ)) =
      (-1) ^ k * z ^ (2 * k) / ((2 * k)! : ℂ) / (a + ((2 * k : ℕ) : ℂ)) := by
  rw [div_div]
  congr 1
  push_cast
  ring

/-- The series defining the generalized sine integral (DLMF 8.21.14) converges. -/
theorem summable_generalizedSinIntegral_series (a z : ℂ) :
    Summable fun k : ℕ ↦
      (-1 : ℂ) ^ k * z ^ (2 * k + 1) / ((2 * k + a + 1) * ((2 * k + 1)! : ℂ)) := by
  obtain ⟨hc, hp⟩ := summable_coeff_and_tendsto (f := fun k ↦ 2 * k + 1)
    ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero)) z
  simpa only [sin_term_eq] using (summable_div_add_iff hp a).2 hc

/-- The series defining the generalized cosine integral (DLMF 8.21.15) converges. -/
theorem summable_generalizedCosIntegral_series (a z : ℂ) :
    Summable fun k : ℕ ↦ (-1 : ℂ) ^ k * z ^ (2 * k) / ((2 * k + a) * ((2 * k)! : ℂ)) := by
  obtain ⟨hc, hp⟩ := summable_coeff_and_tendsto (mul_right_injective₀ two_ne_zero) z
  simpa only [cos_term_eq] using (summable_div_add_iff hp a).2 hc

/-- For `z ≠ 0` the series `z^a ∑ₖ (−1)ᵏ z^{f k} / ((f k)! (a + f k))`, along an injective `f`,
has a simple pole at `a = −f n` with residue `(−1)ⁿ / (f n)!`. -/
private theorem tendsto_mul_cpow_mul_tsum {f : ℕ → ℕ} (hf : Function.Injective f) (n : ℕ) {z : ℂ}
    (hz : z ≠ 0) :
    Tendsto (fun a ↦ (a + f n) * (z ^ a * ∑' k, (-1 : ℂ) ^ k * z ^ f k / ((f k)! : ℂ) / (a + f k)))
      (𝓝[≠] (-(f n : ℂ))) (𝓝 ((-1) ^ n / (f n)!)) := by
  obtain ⟨hc, hp⟩ := summable_coeff_and_tendsto hf z
  have hres := tendsto_mul_tsum_div_add hc hp (k₀ := n) fun _ hk hne ↦
    absurd (hf (Nat.cast_injective hk)) hne
  have hpow := ((differentiable_fun_id.const_cpow (.inl hz)).continuous.tendsto
    (-(f n : ℂ))).mono_left (nhdsWithin_le_nhds (s := {-(f n : ℂ)}ᶜ))
  have hval : ((-1) ^ n / (f n)! : ℂ) = z ^ (-(f n : ℂ)) * ((-1) ^ n * z ^ f n / (f n)!) := by
    rw [cpow_neg, cpow_natCast]
    field_simp
  rw [hval]
  exact (hpow.mul hres).congr fun a ↦ by ring

/-! ### DLMF 8.21.2 -/

/-- `Ci(a, z) + s Si(a, z) = Γ(a) z^a γ*(a, −sz)` for `s² = −1` and `a ∉ −ℕ`: the series 8.7.1
of `γ*` split into its even and odd terms. -/
private theorem generalizedCosIntegral_add_mul_generalizedSinIntegral {s : ℂ} (hs : s ^ 2 = -1)
    {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (z : ℂ) :
    generalizedCosIntegral a z + s * generalizedSinIntegral a z =
      Gamma a * z ^ a * tricomiIncompleteGamma a (-(s * z)) := by
  let f : ℕ → ℂ := fun k ↦ (s * z) ^ k / ((k ! : ℂ) * (a + k))
  have h := (hasSum_tricomiIncompleteGamma_of_ne_neg_natCast ha (-(s * z))).mul_left (Gamma a)
  simp only [← mul_assoc, mul_inv_cancel₀ (Gamma_ne_zero ha), one_mul, neg_neg] at h
  have he : HasSum (fun k ↦ f (2 * k)) _ :=
    (summable_generalizedCosIntegral_series a z).hasSum.congr_fun fun k ↦ by
      simp only [f, mul_pow, pow_mul, hs]
      push_cast
      ring
  have ho : HasSum (fun k ↦ f (2 * k + 1)) _ :=
    ((summable_generalizedSinIntegral_series a z).hasSum.mul_left s).congr_fun fun k ↦ by
      simp only [f, mul_pow, pow_succ, pow_mul, hs]
      push_cast
      ring
  rw [generalizedCosIntegral_def, generalizedSinIntegral_def, mul_left_comm, ← mul_add,
    (he.even_add_odd ho).unique h]
  ring

/-- **DLMF 8.21.2**, upper sign, in Tricomi's form: `Ci(a, z) + i Si(a, z) = Γ(a) z^a γ*(a, −iz)`
for `a ∉ −ℕ` and every `z`. -/
theorem generalizedCosIntegral_add_I_mul_generalizedSinIntegral {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n)
    (z : ℂ) :
    generalizedCosIntegral a z + I * generalizedSinIntegral a z =
      Gamma a * z ^ a * tricomiIncompleteGamma a (-I * z) := by
  rw [generalizedCosIntegral_add_mul_generalizedSinIntegral I_sq ha, neg_mul]

/-- **DLMF 8.21.2**, lower sign, in Tricomi's form: `Ci(a, z) − i Si(a, z) = Γ(a) z^a γ*(a, iz)`
for `a ∉ −ℕ` and every `z`. -/
theorem generalizedCosIntegral_sub_I_mul_generalizedSinIntegral {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n)
    (z : ℂ) :
    generalizedCosIntegral a z - I * generalizedSinIntegral a z =
      Gamma a * z ^ a * tricomiIncompleteGamma a (I * z) := by
  rw [sub_eq_add_neg, ← neg_mul, generalizedCosIntegral_add_mul_generalizedSinIntegral
    (by rw [neg_sq, I_sq]) ha, neg_mul, neg_neg]

/-- The generalized sine integral vanishes at zero for every order. -/
@[simp]
theorem generalizedSinIntegral_zero_right (a : ℂ) : generalizedSinIntegral a 0 = 0 := by
  simp [generalizedSinIntegral_def]

/-- The generalized cosine integral vanishes at zero, including at order zero. -/
@[simp]
theorem generalizedCosIntegral_zero_right (a : ℂ) : generalizedCosIntegral a 0 = 0 := by
  rw [generalizedCosIntegral_def, tsum_eq_single 0 fun k hk ↦ by simp [hk]]
  rcases eq_or_ne a 0 with rfl | ha <;> simp [*]

/-- **DLMF 8.21.2** with the principal `γ(a, −iz)`, upper sign:
`Ci(a, z) + i Si(a, z) = e^{πia/2} γ(a, −iz)` for `a ∉ −ℕ` and `−π/2 < arg z`. -/
theorem generalizedCosIntegral_add_I_mul_generalizedSinIntegral_of_neg_pi_div_two_lt_arg {a : ℂ}
    (ha : ∀ n : ℕ, a ≠ -n) {z : ℂ} (harg : -(π / 2) < arg z) :
    generalizedCosIntegral a z + I * generalizedSinIntegral a z =
      cexp (π * I * a / 2) * lowerIncompleteGamma a (-I * z) := by
  rw [generalizedCosIntegral_add_I_mul_generalizedSinIntegral ha,
    lowerIncompleteGamma_def, regularizedGamma_def, neg_I_mul_cpow harg,
    show a * π * I = π * I * a by ring, Complex.exp_neg]
  field_simp

/-- **DLMF 8.21.2** with the principal `γ(a, iz)`, lower sign:
`Ci(a, z) − i Si(a, z) = e^{−πia/2} γ(a, iz)` for `a ∉ −ℕ` and `arg z ≤ π/2`. -/
theorem generalizedCosIntegral_sub_I_mul_generalizedSinIntegral_of_arg_le_pi_div_two {a : ℂ}
    (ha : ∀ n : ℕ, a ≠ -n) {z : ℂ} (harg : arg z ≤ π / 2) :
    generalizedCosIntegral a z - I * generalizedSinIntegral a z =
      cexp (-(π * I * a / 2)) * lowerIncompleteGamma a (I * z) := by
  rw [generalizedCosIntegral_sub_I_mul_generalizedSinIntegral ha,
    lowerIncompleteGamma_def, regularizedGamma_def, I_mul_cpow harg,
    show a * π * I = π * I * a by ring, Complex.exp_neg]
  field_simp

/-! ### Analyticity in the order -/

/-- `si(·, z)` is entire. -/
theorem differentiable_generalizedSinIntegralTail_left (z : ℂ) :
    Differentiable ℂ fun a ↦ generalizedSinIntegralTail a z := by
  have h₁ := differentiable_upperIncompleteGammaLog_left (Complex.log z - π * I / 2)
  have h₂ := differentiable_upperIncompleteGammaLog_left (Complex.log z + π * I / 2)
  simp only [generalizedSinIntegralTail_def]
  fun_prop

/-- `ci(·, z)` is entire. -/
theorem differentiable_generalizedCosIntegralTail_left (z : ℂ) :
    Differentiable ℂ fun a ↦ generalizedCosIntegralTail a z := by
  have h₁ := differentiable_upperIncompleteGammaLog_left (Complex.log z - π * I / 2)
  have h₂ := differentiable_upperIncompleteGammaLog_left (Complex.log z + π * I / 2)
  simp only [generalizedCosIntegralTail_def]
  fun_prop

/-- `Si(·, z)` is analytic off `{−1, −3, −5, …}`. -/
theorem analyticAt_generalizedSinIntegral_left (z : ℂ) {a : ℂ}
    (ha : ∀ n : ℕ, a ≠ -(2 * n + 1)) :
    AnalyticAt ℂ (fun b ↦ generalizedSinIntegral b z) a := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [generalizedSinIntegral_zero_right]
    exact analyticAt_const
  simp only [generalizedSinIntegral_def, sin_term_eq]
  exact ((differentiable_fun_id.const_cpow (.inl hz)).analyticAt a).mul
    (analyticAt_tsum_div_add (summable_coeff_and_tendsto (f := fun k ↦ 2 * k + 1)
      ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero)) z).2
      fun k hk ↦ absurd (by push_cast at hk; linear_combination hk) (ha k))

/-- `Ci(·, z)` is analytic off `{0, −2, −4, …}`. -/
theorem analyticAt_generalizedCosIntegral_left (z : ℂ) {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(2 * n)) :
    AnalyticAt ℂ (fun b ↦ generalizedCosIntegral b z) a := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [generalizedCosIntegral_zero_right]
    exact analyticAt_const
  simp only [generalizedCosIntegral_def, cos_term_eq]
  exact ((differentiable_fun_id.const_cpow (.inl hz)).analyticAt a).mul
    (analyticAt_tsum_div_add (summable_coeff_and_tendsto (mul_right_injective₀ two_ne_zero) z).2
      fun k hk ↦ absurd (by push_cast at hk; linear_combination hk) (ha k))

/-- `Si(·, z)` has a simple pole at `a = −(2n + 1)` with residue `(−1)ⁿ / (2n + 1)!`, for
`z ≠ 0`. -/
theorem tendsto_mul_generalizedSinIntegral_left (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun a ↦ (a + (2 * n + 1)) * generalizedSinIntegral a z) (𝓝[≠] (-(2 * n + 1)))
      (𝓝 ((-1) ^ n / (2 * n + 1)!)) := by
  have e : ((2 * n + 1 : ℕ) : ℂ) = 2 * n + 1 := by push_cast; rfl
  simp only [generalizedSinIntegral_def, sin_term_eq, ← e]
  exact tendsto_mul_cpow_mul_tsum
    ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero)) n hz

/-- `Ci(·, z)` has a simple pole at `a = −2n` with residue `(−1)ⁿ / (2n)!`, for `z ≠ 0`. -/
theorem tendsto_mul_generalizedCosIntegral_left (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun a ↦ (a + 2 * n) * generalizedCosIntegral a z) (𝓝[≠] (-(2 * n)))
      (𝓝 ((-1) ^ n / (2 * n)!)) := by
  have e : ((2 * n : ℕ) : ℂ) = 2 * n := by push_cast; rfl
  simp only [generalizedCosIntegral_def, cos_term_eq, ← e]
  exact tendsto_mul_cpow_mul_tsum (mul_right_injective₀ two_ne_zero) n hz

/-! ### Special values -/

/-- `Si(0, z) = Si(z)`. -/
@[simp]
theorem generalizedSinIntegral_zero_left (z : ℂ) : generalizedSinIntegral 0 z = sinIntegral z := by
  simpa only [generalizedSinIntegral_def, cpow_zero, one_mul, add_zero] using
    (hasSum_sinIntegral z).tsum_eq

/-- `Si(1, z) = 1 − cos z`. -/
@[simp]
theorem generalizedSinIntegral_one_left (z : ℂ) :
    generalizedSinIntegral 1 z = 1 - Complex.cos z := by
  have h := ((hasSum_nat_add_iff' 1).2 (Complex.hasSum_cos z)).neg
  rw [generalizedSinIntegral_def, cpow_one, ← tsum_mul_left]
  refine (h.congr_fun fun k ↦ ?_).tsum_eq.trans (by simp)
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ (2 * k + 1)]
  push_cast
  field_simp
  ring

/-- `Ci(1, z) = sin z`. -/
@[simp]
theorem generalizedCosIntegral_one_left (z : ℂ) : generalizedCosIntegral 1 z = Complex.sin z := by
  rw [generalizedCosIntegral_def, cpow_one, ← tsum_mul_left]
  refine ((Complex.hasSum_sin z).congr_fun fun k ↦ ?_).tsum_eq
  rw [Nat.factorial_succ (2 * k)]
  push_cast
  field_simp
  ring

private theorem rotatedGamma_one {z : ℂ} (hz : z ≠ 0) :
    upperIncompleteGammaLog 1 (Complex.log z - π / 2 * I) = cexp (I * z) ∧
    upperIncompleteGammaLog 1 (Complex.log z + π / 2 * I) = cexp (-(I * z)) := by
  simp only [upperIncompleteGammaLog_one_left, exp_log_sub_pi_div_two_mul_I hz,
    exp_log_add_pi_div_two_mul_I hz, neg_mul, neg_neg, and_self]

/-- `si(1, z) = cos z` for `z ≠ 0`. -/
@[simp]
theorem generalizedSinIntegralTail_one_left {z : ℂ} (hz : z ≠ 0) :
    generalizedSinIntegralTail 1 z = Complex.cos z := by
  obtain ⟨hm, hp⟩ := rotatedGamma_one hz
  simp only [generalizedSinIntegralTail_def, mul_one, mul_div_right_comm (π : ℂ) I 2, hm, hp,
    Complex.exp_neg (π / 2 * I), exp_pi_div_two_mul_I, inv_I, Complex.cos]
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero I_ne_zero) two_ne_zero]
  ring_nf

/-- `ci(1, z) = −sin z` for `z ≠ 0`. -/
@[simp]
theorem generalizedCosIntegralTail_one_left {z : ℂ} (hz : z ≠ 0) :
    generalizedCosIntegralTail 1 z = -Complex.sin z := by
  obtain ⟨hm, hp⟩ := rotatedGamma_one hz
  simp only [generalizedCosIntegralTail_def, mul_one, mul_div_right_comm (π : ℂ) I 2, hm, hp,
    Complex.exp_neg (π / 2 * I), exp_pi_div_two_mul_I, inv_I, Complex.sin]
  ring_nf

private theorem rotatedGamma_zero {z : ℂ} (hz : z ≠ 0) :
    upperIncompleteGammaLog 0 (Complex.log z - π / 2 * I) =
      expIntegralEin (-I * z) - (Complex.log z - π / 2 * I) - Real.eulerMascheroniConstant ∧
    upperIncompleteGammaLog 0 (Complex.log z + π / 2 * I) =
      expIntegralEin (I * z) - (Complex.log z + π / 2 * I) - Real.eulerMascheroniConstant := by
  simp only [← expIntegralELog_one_left, expIntegralELog_one, exp_log_sub_pi_div_two_mul_I hz,
    exp_log_add_pi_div_two_mul_I hz, and_self]

/-- `si(0, z) = −si(z)` for `z ≠ 0`, where `si(z) = Si(z) − π/2` is `TauCeti.sinIntegralTail`. -/
@[simp]
theorem generalizedSinIntegralTail_zero_left {z : ℂ} (hz : z ≠ 0) :
    generalizedSinIntegralTail 0 z = -sinIntegralTail z := by
  obtain ⟨hm, hp⟩ := rotatedGamma_zero hz
  simp only [generalizedSinIntegralTail_def, sinIntegralTail_def, sinIntegral_eq_expIntegralEin,
    mul_div_right_comm (π : ℂ) I 2, hm, hp, mul_zero, zero_div, neg_zero, Complex.exp_zero, one_mul]
  field_simp
  ring

/-- `ci(0, z) = −Ci(z)` for `z ≠ 0`. -/
@[simp]
theorem generalizedCosIntegralTail_zero_left {z : ℂ} (hz : z ≠ 0) :
    generalizedCosIntegralTail 0 z = -cosIntegral z := by
  obtain ⟨hm, hp⟩ := rotatedGamma_zero hz
  simp only [generalizedCosIntegralTail_def, cosIntegral_def, cosIntegralCin_eq_expIntegralEin,
    mul_div_right_comm (π : ℂ) I 2, hm, hp, mul_zero, zero_div, neg_zero, Complex.exp_zero, one_mul]
  ring

/-- For `s = ±1`, `−Ci(z) − s i si(z) = Γ(0, z e^{−sπi/2})` on the logarithmic plane (DLMF 8.21.1
at order `0`). -/
theorem neg_cosIntegral_sub_mul_sinIntegralTail {s : ℝ} (hs : s = 1 ∨ s = -1) {z : ℂ}
    (hz : z ≠ 0) :
    -cosIntegral z - s * I * sinIntegralTail z =
      upperIncompleteGammaLog 0 (log z - (s * π / 2 : ℝ) * I) := by
  rcases hs with rfl | rfl
  · have h := generalizedCosIntegralTail_add_I_mul_generalizedSinIntegralTail 0 z
    simp only [generalizedCosIntegralTail_zero_left hz, generalizedSinIntegralTail_zero_left hz,
      mul_zero, zero_div, Complex.exp_zero, one_mul] at h
    rw [show log z - ((1 * π / 2 : ℝ) : ℂ) * I = log z - π * I / 2 by push_cast; ring, ← h]
    push_cast
    ring
  · have h := generalizedCosIntegralTail_sub_I_mul_generalizedSinIntegralTail 0 z
    simp only [generalizedCosIntegralTail_zero_left hz, generalizedSinIntegralTail_zero_left hz,
      mul_zero, zero_div, neg_zero, Complex.exp_zero, one_mul] at h
    rw [show log z - ((-1 * π / 2 : ℝ) : ℂ) * I = log z + π * I / 2 by push_cast; ring, ← h]
    push_cast
    ring

end TauCeti
