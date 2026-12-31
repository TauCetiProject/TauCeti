/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint

/-!
# The off-diagonal Marcinkiewicz theorem with weak-type constants

Let `P` be a class of functions that contains the truncations `v 1_S` of a given `v ∈ Lᵖ(μ)`, and
let `T` be a subadditive operator on `P`, of **weak types** `(p₀, q₀)` on `P ∩ L^{p₀}` and
`(p₁, q₁)` on `P ∩ L^{p₁}`:

`‖T g‖_{q₀, ∞} ≤ M₀ ‖g‖_{p₀}` and `‖T g‖_{q₁, ∞} ≤ M₁ ‖g‖_{p₁}`,

where `0 < pᵢ ≤ qᵢ ≤ ∞`, `p₀ ≠ p₁` and `q₀ ≠ q₁`. For `0 < θ < 1` let
`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`. Then, if `T v` is almost
everywhere strongly measurable,

`‖T v‖_q ≤ K M₀ ^ (1 - θ) M₁ ^ θ ‖v‖_p`

with a constant `K` that depends only on `q₀`, `q₁` and `q`
(`TauCeti.eLpNorm_le_marcinkiewiczConst_mul_of_forall_indicator`). At an infinite target
exponent the weak norm `‖·‖_{∞, ∞}` is the `L^∞` norm, so one statement covers finite and infinite
endpoints. The constant `TauCeti.marcinkiewiczConst` blows up as `q` approaches a finite endpoint
`qᵢ`: an operator of weak type `(pᵢ, qᵢ)` need not be of strong type `(pᵢ, qᵢ)`.

The two main cases are operators on `L^{p₀} ∩ L^{p₁}`, in
`TauCeti.MeasureTheory.Integral.Marcinkiewicz.Intersection`, and operators on `L^{p₀} + L^{p₁}`, in
`TauCeti.MeasureTheory.Integral.Marcinkiewicz.Sum`.

## The argument

For `M₀ = M₁ = 1` the bound is one of the three off-diagonal theorems of
`TauCeti.MeasureTheory.Integral.Marcinkiewicz.OffDiagonal` and
`TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint`, which apply to an operator on such
a class `P`; for positive `Mᵢ` the weak-type bounds hold trivially on the part of `P` outside
`L^{pᵢ}`. For general positive `M₀` and `M₁`, replace `T` by `λ T` and `μ` by `κ μ`. This multiplies
`Mᵢ` by `λ κ ^ (-1 / pᵢ)`, and since `p₀ ≠ p₁` both products are `1` for a suitable choice of `κ`
and `λ`. As `1 / p` is the interpolated exponent, undoing the scaling produces the geometric mean
`M₀ ^ (1 - θ) M₁ ^ θ`. Vanishing `Mᵢ` are limits of positive ones.

## Main declarations

* `TauCeti.marcinkiewiczConst`: the constant `K`.
* `TauCeti.eLpNorm_le_marcinkiewiczConst_mul_of_forall_indicator`: the interpolation theorem for
  subadditive operators on a class of functions containing the truncations of the given one.
* `AddMonoidHom.eLpNorm_le_marcinkiewiczConst_mul_of_forall_indicator`: the bound for an additive
  operator on any group of almost everywhere classes that contains the truncations of the given one.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Theorem 1.4.19.
* E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter V, §2.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- The constant of the off-diagonal Marcinkiewicz theorem between the target exponents `q₀` and
`q₁`, at the intermediate exponent `q`:

`K = 2 (q / |q - q₀| · 2 ^ |q - q₀| + q / |q - q₁| · 2 ^ |q - q₁|) ^ (1 / q)`,

where an infinite endpoint exponent is read as `0`. It is not optimal; it blows up as `q` tends to
a finite endpoint. -/
noncomputable def marcinkiewiczConst (q₀ q₁ q : ℝ≥0∞) : ℝ≥0 :=
  2 * (q.toReal / |q.toReal - q₀.toReal| * 2 ^ |q.toReal - q₀.toReal| +
    q.toReal / |q.toReal - q₁.toReal| * 2 ^ |q.toReal - q₁.toReal|).toNNReal ^ (1 / q.toReal)

/-- The defining formula of the Marcinkiewicz constant. -/
theorem marcinkiewiczConst_def (q₀ q₁ q : ℝ≥0∞) :
    marcinkiewiczConst q₀ q₁ q =
      2 * (q.toReal / |q.toReal - q₀.toReal| * 2 ^ |q.toReal - q₀.toReal| +
        q.toReal / |q.toReal - q₁.toReal| * 2 ^ |q.toReal - q₁.toReal|).toNNReal ^
          (1 / q.toReal) :=
  (rfl)

/-- The Marcinkiewicz constant is symmetric in the two endpoints. -/
theorem marcinkiewiczConst_comm (q₀ q₁ q : ℝ≥0∞) :
    marcinkiewiczConst q₀ q₁ q = marcinkiewiczConst q₁ q₀ q := by
  rw [marcinkiewiczConst_def, marcinkiewiczConst_def, add_comm]

variable {α β E : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β}

section Sublinear

variable [TopologicalSpace E] [ESeminormedAddMonoid E] {T : (α → E) → β → ℝ≥0∞} {g v : α → E}
  {P : (α → E) → Prop} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} {θ : ℝ}

/-- One term of the constant with the splitting parameters `1 / 2` is at most the corresponding
term of `2 ^ q` times the `q`-th power of half the Marcinkiewicz constant. -/
private theorem div_mul_two_rpow_le {Q a : ℝ} (hQ : 0 < Q) :
    Q / |Q - a| * 2 ^ a ≤ 2 ^ Q * (Q / |Q - a| * 2 ^ |Q - a|) := by
  rw [mul_left_comm, ← Real.rpow_add two_pos]
  gcongr
  · exact one_le_two
  · linarith [neg_abs_le (Q - a)]

/-- An integral bound with a constant at most `2 ^ q` times the bracket in the Marcinkiewicz
constant is the corresponding norm bound. -/
private theorem eLpNorm_le_marcinkiewiczConst_mul {u : β → ℝ≥0∞} (hu : AEStronglyMeasurable u ν)
    (hv : AEStronglyMeasurable v μ) (hp0 : p ≠ 0) (hp : p ≠ ∞) (hq0 : q ≠ 0) (hq : q ≠ ∞) {C : ℝ}
    (hC : C ≤ 2 ^ q.toReal *
      (q.toReal / |q.toReal - q₀.toReal| * 2 ^ |q.toReal - q₀.toReal| +
        q.toReal / |q.toReal - q₁.toReal| * 2 ^ |q.toReal - q₁.toReal|))
    (h : ∫⁻ y, u y ^ q.toReal ∂ν ≤
      ENNReal.ofReal C * (∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ) ^ (q.toReal / p.toReal)) :
    eLpNorm u q ν ≤ marcinkiewiczConst q₀ q₁ q * eLpNorm v p μ := by
  have hQ : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  set S := q.toReal / |q.toReal - q₀.toReal| * 2 ^ |q.toReal - q₀.toReal| +
    q.toReal / |q.toReal - q₁.toReal| * 2 ^ |q.toReal - q₁.toReal| with hS
  have hK : ENNReal.ofReal C ^ (1 / q.toReal) ≤ marcinkiewiczConst q₀ q₁ q := by
    rw [marcinkiewiczConst_def, ← hS]
    calc ENNReal.ofReal C ^ (1 / q.toReal)
        ≤ (ENNReal.ofReal (2 ^ q.toReal) * ENNReal.ofReal S) ^ (1 / q.toReal) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          gcongr
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.ofReal_rpow_of_pos two_pos, ← ENNReal.rpow_mul,
            mul_one_div_cancel hQ.ne', ENNReal.rpow_one, ENNReal.ofReal_ofNat, ENNReal.coe_mul,
            ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.ofNNReal_toNNReal,
            ENNReal.coe_ofNat]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hu,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hv]
  simp only [eNorm_eq_self]
  calc (∫⁻ y, u y ^ q.toReal ∂ν) ^ (1 / q.toReal)
      ≤ (ENNReal.ofReal C * (∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ) ^ (q.toReal / p.toReal)) ^
          (1 / q.toReal) := by gcongr
    _ = ENNReal.ofReal C ^ (1 / q.toReal) * (∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
        congr 2
        field_simp
    _ ≤ _ := by gcongr

/-- A weak-type bound with constant `1`, in terms of the distribution function. -/
private theorem rpow_mul_meas_lt_le {u : β → ℝ≥0∞} (hg : AEStronglyMeasurable g μ) (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (hq0 : q ≠ 0) (hq : q ≠ ∞) (h : eLorentzNorm u q ∞ ν ≤ eLpNorm g p μ)
    (r : ℝ≥0∞) :
    r ^ q.toReal * ν {y | r < u y} ≤
      1 * (∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ) ^ (q.toReal / p.toReal) := by
  have hQ : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  rcases eq_or_ne r ∞ with rfl | hr
  · simp
  have h₁ := rpow_mul_measure_le_eLorentzNorm_top_rpow (f := u) (μ := ν) hQ r.toReal
  simp only [ENNReal.ofReal_toReal hr, ENNReal.ofReal_toReal hq, eNorm_eq_self] at h₁
  refine h₁.trans ((ENNReal.rpow_le_rpow h hQ.le).trans_eq ?_)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hg, ← ENNReal.rpow_mul, one_mul,
    one_div_mul_eq_div]

/-- `(1 / 2) ^ (-a) = 2 ^ a`, the constants of the splitting parameters `1 / 2`. -/
private theorem one_half_rpow_neg (a : ℝ) : (1 / 2 : ℝ) ^ (-a) = 2 ^ a := by
  rw [one_div, Real.rpow_neg_eq_inv_rpow, inv_inv]

/-- Interpolation on a class `P` with weak-type constants `1` and splitting parameters `1 / 2`,
when `q₀` is finite and `q₁ = ∞`, so that the second bound is an `L^∞` bound. -/
private theorem lintegral_rpow_le_of_eLorentzNorm_top_top_le (hp₀ : p₀ ≠ 0) (hp₀t : p₀ ≠ ∞)
    (hp₁ : p₁ ≠ 0) (hpp : p₀ ≠ p₁) (hPQ₀ : p₀.toReal ≤ q₀.toReal) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p.toReal⁻¹ = (1 - θ) / p₀.toReal + θ / p₁.toReal)
    (hq : q.toReal⁻¹ = (1 - θ) / q₀.toReal)
    (hadd : ∀ g h : α → E, P g → P h → T (g + h) ≤ᵐ[ν] T g + T h)
    (hw₀ : ∀ g : α → E, P g → ∀ r : ℝ≥0∞,
      r ^ q₀.toReal * ν {y | r < T g y} ≤
        1 * (∫⁻ x, ‖g x‖ₑ ^ p₀.toReal ∂μ) ^ (q₀.toReal / p₀.toReal))
    (h₁ : ∀ g : α → E, P g → eLorentzNorm (T g) ∞ ∞ ν ≤ eLpNorm g p₁ μ)
    (hm : ∀ g, P g → AEStronglyMeasurable g μ)
    (hP : ∀ S : Set α, NullMeasurableSet S μ → P (S.indicator v)) (hTv : AEMeasurable (T v) ν) :
    ∫⁻ y, T v y ^ q.toReal ∂ν ≤
      ENNReal.ofReal (2 ^ q.toReal * (q.toReal / |q.toReal - q₀.toReal|)) *
        (∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ) ^ (q.toReal / p.toReal) := by
  have hP₀ := ENNReal.toReal_pos hp₀ hp₀t
  have hvm := (hm v (by simpa only [indicator_univ] using hP univ .univ)).eNorm
  have hle (g : α → E) (hg : P g) : T g ≤ᵐ[ν] fun _ => ENNReal.ofReal 1 * eLpNorm g p₁ μ := by
    have h := h₁ g hg
    rcases eq_or_ne (eLpNorm g p₁ μ) ∞ with hgt | hgt
    · exact ae_of_all _ fun y => by simp [hgt]
    have hTg : AEStronglyMeasurable (T g) ν :=
      aestronglyMeasurable_of_eLorentzNorm_ne_top (ne_top_of_le_ne_top hgt h)
    rw [eLorentzNorm_self, eLpNorm_exponent_top hTg] at h
    rw [ENNReal.ofReal_one, one_mul]
    filter_upwards [ae_le_eLpNormEssSup (f := T g) (μ := ν)] with y hy using hy.trans h
  have hQ₀ : 0 < q₀.toReal := hP₀.trans_le hPQ₀
  have hQ : q₀.toReal < q.toReal := by
    have hQ' : q.toReal = q₀.toReal / (1 - θ) := by rw [← inv_inv q.toReal, hq, inv_div]
    rw [hQ', lt_div_iff₀ (sub_pos.2 hθ.2)]
    nlinarith [hθ.1]
  have hconst : ENNReal.ofReal (q.toReal / (q.toReal - q₀.toReal)) *
      (1 * ENNReal.ofReal ((1 / 2) ^ (-q₀.toReal))) *
        ENNReal.ofReal ((1 / (1 / 2)) ^ (q.toReal - q₀.toReal)) =
      ENNReal.ofReal (2 ^ q.toReal * (q.toReal / |q.toReal - q₀.toReal|)) := by
    have hd : 0 < q.toReal - q₀.toReal := sub_pos.2 hQ
    have hQ0 : 0 < q.toReal := hQ₀.trans hQ
    rw [one_half_rpow_neg, one_mul, one_div_one_div, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add two_pos,
      add_sub_cancel, abs_of_pos hd, mul_comm]
  rw [← hconst]
  by_cases hp₁t : p₁ = ∞
  · subst hp₁t
    simp only [ENNReal.toReal_top, div_zero, add_zero] at hp
    refine lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_eLpNormEssSup hvm hTv hP₀ hPQ₀
      hθ.1 hθ.2 hp hq (by norm_num) (by norm_num) (by norm_num) hP hadd hw₀ fun g hg => ?_
    simpa only [eLpNorm_exponent_top (hm g hg)] using hle g hg
  · refine lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_lintegral_rpow hvm hTv
      (fun h => hpp ((ENNReal.toReal_eq_toReal_iff' hp₀t hp₁t).1 h)) hP₀
      (ENNReal.toReal_pos hp₁ hp₁t) hPQ₀ hθ.1 hθ.2 hp hq (by norm_num) (by norm_num)
      (by norm_num) hP hadd hw₀ fun g hg => ?_
    simpa only [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₁ hp₁t (hm g hg)] using hle g hg

/-- Interpolation on a class `P` with weak-type constants `1` and splitting parameters `1 / 2`,
when `q₀` is finite: the three off-diagonal theorems, in one statement. -/
private theorem lintegral_rpow_le_of_eLorentzNorm_top_le (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁) (hqq : q₀ ≠ q₁) (hq₀ : q₀ ≠ ∞)
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p.toReal⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹)
    (hq : q.toReal⁻¹ = (1 - θ) * q₀.toReal⁻¹ + θ * q₁.toReal⁻¹)
    (hadd : ∀ g h : α → E, P g → P h → T (g + h) ≤ᵐ[ν] T g + T h)
    (h₀ : ∀ g : α → E, P g → eLorentzNorm (T g) q₀ ∞ ν ≤ eLpNorm g p₀ μ)
    (h₁ : ∀ g : α → E, P g → eLorentzNorm (T g) q₁ ∞ ν ≤ eLpNorm g p₁ μ)
    (hm : ∀ g, P g → AEStronglyMeasurable g μ)
    (hP : ∀ S : Set α, NullMeasurableSet S μ → P (S.indicator v)) (hTv : AEMeasurable (T v) ν) :
    ∫⁻ y, T v y ^ q.toReal ∂ν ≤
      ENNReal.ofReal (if q₁ = ∞ then 2 ^ q.toReal * (q.toReal / |q.toReal - q₀.toReal|) else
        q.toReal / |q.toReal - q₀.toReal| * 2 ^ q₀.toReal +
          q.toReal / |q.toReal - q₁.toReal| * 2 ^ q₁.toReal) *
        (∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ) ^ (q.toReal / p.toReal) := by
  have hq₀0 : q₀ ≠ 0 := (hp₀.bot_lt.trans_le hpq₀).ne'
  have hp₀t : p₀ ≠ ∞ := ne_top_of_le_ne_top hq₀ hpq₀
  have hP₀ := ENNReal.toReal_pos hp₀ hp₀t
  have hPQ₀ := ENNReal.toReal_mono hq₀ hpq₀
  have hvm := (hm v (by simpa only [indicator_univ] using hP univ .univ)).eNorm
  have hw₀ (g : α → E) (hg : P g) := rpow_mul_meas_lt_le (hm g hg) hp₀ hp₀t hq₀0 hq₀ (h₀ g hg)
  rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hp hq
  split_ifs with hq₁
  · -- The second target exponent is infinite, and the second weak-type bound is an `L^∞` bound.
    subst hq₁
    exact lintegral_rpow_le_of_eLorentzNorm_top_top_le hp₀ hp₀t hp₁ hpp hPQ₀ hθ hp
      (by simpa using hq) hadd hw₀ h₁ hm hP hTv
  · -- Both target exponents are finite.
    have hp₁t : p₁ ≠ ∞ := ne_top_of_le_ne_top hq₁ hpq₁
    have hw₁ (g : α → E) (hg : P g) := rpow_mul_meas_lt_le (hm g hg) hp₁ hp₁t
      (hp₁.bot_lt.trans_le hpq₁).ne' hq₁ (h₁ g hg)
    refine (lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow (d := 1 / 2) (e := 1 / 2) hvm hTv
      (fun h => hpp ((ENNReal.toReal_eq_toReal_iff' hp₀t hp₁t).1 h)) hP₀
      (ENNReal.toReal_pos hp₁ hp₁t) hPQ₀ (ENNReal.toReal_mono hq₁ hpq₁)
      (fun h => hqq ((ENNReal.toReal_eq_toReal_iff' hq₀ hq₁).1 h)) hθ.1 hθ.2 hp hq (by norm_num)
      (by norm_num) (by norm_num) hP hadd hw₀ hw₁).trans_eq ?_
    rw [one_half_rpow_neg, one_half_rpow_neg, one_mul, one_mul,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Interpolation on a class `P` with weak-type constants `1`, when `q₀` is finite. -/
private theorem eLpNorm_le_of_eLorentzNorm_top_le_of_ne_top (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁) (hqq : q₀ ≠ q₁) (hq₀ : q₀ ≠ ∞)
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hadd : ∀ g h : α → E, P g → P h → T (g + h) ≤ᵐ[ν] T g + T h)
    (h₀ : ∀ g : α → E, P g → eLorentzNorm (T g) q₀ ∞ ν ≤ eLpNorm g p₀ μ)
    (h₁ : ∀ g : α → E, P g → eLorentzNorm (T g) q₁ ∞ ν ≤ eLpNorm g p₁ μ)
    (hm : ∀ g, P g → AEStronglyMeasurable g μ)
    (hP : ∀ S : Set α, NullMeasurableSet S μ → P (S.indicator v))
    (hTv : AEStronglyMeasurable (T v) ν) :
    eLpNorm (T v) q ν ≤ marcinkiewiczConst q₀ q₁ q * eLpNorm v p μ := by
  have hq₀0 : q₀ ≠ 0 := (hp₀.bot_lt.trans_le hpq₀).ne'
  have hq₁0 : q₁ ≠ 0 := (hp₁.bot_lt.trans_le hpq₁).ne'
  have hθ' := Ioo_subset_Icc_self hθ
  have hQ := toReal_pos_of_inv_eq hq₀0 hq₁0 hq₀ hθ hq
  obtain ⟨hp0, hpt⟩ := ENNReal.toReal_pos_iff.1
    (toReal_pos_of_inv_eq hp₀ hp₁ (ne_top_of_le_ne_top hq₀ hpq₀) hθ hp)
  obtain ⟨hq0, hqt⟩ := ENNReal.toReal_pos_iff.1 hQ
  have hvm := hm v (by simpa only [indicator_univ] using hP univ .univ)
  refine eLpNorm_le_marcinkiewiczConst_mul hTv hvm hp0.ne' hpt.ne hq0.ne' hqt.ne ?_
    (lintegral_rpow_le_of_eLorentzNorm_top_le hp₀ hp₁ hpq₀ hpq₁ hpp hqq hq₀ hθ
      (inv_toReal_eq_of_inv_eq hp₀ hp₁ hθ' hp) (inv_toReal_eq_of_inv_eq hq₀0 hq₁0 hθ' hq) hadd h₀
      h₁ hm hP hTv.aemeasurable)
  split_ifs
  · gcongr
    refine le_add_of_le_of_nonneg (le_mul_of_one_le_right (by positivity) ?_) (by positivity)
    exact Real.one_le_rpow one_le_two (abs_nonneg _)
  · rw [mul_add]
    exact add_le_add (div_mul_two_rpow_le hQ) (div_mul_two_rpow_le hQ)

/-- Interpolation on a class `P` with weak-type constants `1`. -/
private theorem eLpNorm_le_of_eLorentzNorm_top_le (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁) (hqq : q₀ ≠ q₁) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hadd : ∀ g h : α → E, P g → P h → T (g + h) ≤ᵐ[ν] T g + T h)
    (h₀ : ∀ g : α → E, P g → eLorentzNorm (T g) q₀ ∞ ν ≤ eLpNorm g p₀ μ)
    (h₁ : ∀ g : α → E, P g → eLorentzNorm (T g) q₁ ∞ ν ≤ eLpNorm g p₁ μ)
    (hm : ∀ g, P g → AEStronglyMeasurable g μ)
    (hP : ∀ S : Set α, NullMeasurableSet S μ → P (S.indicator v))
    (hTv : AEStronglyMeasurable (T v) ν) :
    eLpNorm (T v) q ν ≤ marcinkiewiczConst q₀ q₁ q * eLpNorm v p μ := by
  by_cases hq₀ : q₀ = ∞
  · -- Exchange the endpoints.
    rw [marcinkiewiczConst_comm]
    exact eLpNorm_le_of_eLorentzNorm_top_le_of_ne_top hp₁ hp₀ hpq₁ hpq₀ hpp.symm hqq.symm
      (fun h => hqq (hq₀.trans h.symm)) (θ := 1 - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      (by rw [hp, sub_sub_cancel, add_comm]) (by rw [hq, sub_sub_cancel, add_comm])
      hadd h₁ h₀ hm hP hTv
  · exact eLpNorm_le_of_eLorentzNorm_top_le_of_ne_top hp₀ hp₁ hpq₀ hpq₁ hpp hqq hq₀ hθ hp hq hadd
      h₀ h₁ hm hP hTv

/-- The off-diagonal Marcinkiewicz theorem on a class `P` for positive weak-type constants,
by scaling the operator and the source measure. -/
private theorem eLpNorm_le_marcinkiewiczConst_mul_of_ne_zero (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁) (hqq : q₀ ≠ q₁) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (hM₀ : M₀ ≠ 0) (hM₁ : M₁ ≠ 0)
    (hadd : ∀ g h : α → E, P g → P h → T (g + h) ≤ᵐ[ν] T g + T h)
    (h₀ : ∀ g : α → E, P g → eLorentzNorm (T g) q₀ ∞ ν ≤ M₀ * eLpNorm g p₀ μ)
    (h₁ : ∀ g : α → E, P g → eLorentzNorm (T g) q₁ ∞ ν ≤ M₁ * eLpNorm g p₁ μ)
    (hm : ∀ g, P g → AEStronglyMeasurable g μ)
    (hP : ∀ S : Set α, NullMeasurableSet S μ → P (S.indicator v))
    (hTv : AEStronglyMeasurable (T v) ν) :
    eLpNorm (T v) q ν ≤
      ↑(marcinkiewiczConst q₀ q₁ q * M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm v p μ := by
  obtain ⟨κ, K, hκ, hK₀, hK₁⟩ := NNReal.exists_mul_rpow_eq (x₀ := p₀.toReal⁻¹)
    (x₁ := p₁.toReal⁻¹) (fun h => hpp (inv_injective ((ENNReal.toReal_eq_toReal_iff'
      (ENNReal.inv_ne_top.2 hp₀) (ENNReal.inv_ne_top.2 hp₁)).1
        (by simpa only [ENNReal.toReal_inv] using h)))) hM₀ hM₁
  replace hκ : κ ≠ 0 := hκ.ne'
  have hK : K ≠ 0 := left_ne_zero_of_mul (hK₀.trans_ne hM₀)
  -- Scale `T` by `l = K⁻¹`, so that `κ ^ (1 / pᵢ) = l Mᵢ`.
  set l : ℝ≥0 := K⁻¹
  have hl : l ≠ 0 := inv_ne_zero hK
  have hκ₀ : κ ^ p₀.toReal⁻¹ = l * M₀ := by rw [← hK₀, inv_mul_cancel_left₀ hK]
  have hκ₁ : κ ^ p₁.toReal⁻¹ = l * M₁ := by rw [← hK₁, inv_mul_cancel_left₀ hK]
  -- The scaled weak-type bounds have constant `1`.
  have hbound {r s : ℝ≥0∞} {M : ℝ≥0} (hκr : κ ^ r.toReal⁻¹ = l * M) {g : α → E}
      (h : eLorentzNorm (T g) s ∞ ν ≤ M * eLpNorm g r μ) :
      eLorentzNorm (fun y => (l : ℝ≥0∞) * T g y) s ∞ ν ≤ eLpNorm g r (κ • μ) := by
    rcases eq_or_ne (eLpNorm g r μ) ∞ with hgt | hgt
    · rw [eLpNorm_smul_measure_of_ne_zero' hκ, hgt, ENNReal.smul_def, smul_eq_mul,
        ENNReal.mul_top (by simp [hκ])]
      exact le_top
    have hTg : AEStronglyMeasurable (T g) ν := aestronglyMeasurable_of_eLorentzNorm_ne_top
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hgt) h)
    rw [eLorentzNorm_const_mul_ennreal _ hTg, eLpNorm_smul_measure_of_ne_zero' hκ, hκr,
      ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
    gcongr
  have key := eLpNorm_le_of_eLorentzNorm_top_le (μ := κ • μ) (ν := ν)
    (T := fun g y => (l : ℝ≥0∞) * T g y) hp₀ hp₁ hpq₀ hpq₁ hpp hqq hθ hp hq
    (fun g h hg hh => (hadd g h hg hh).mono fun y hy => by
      simpa only [Pi.add_apply, mul_add] using mul_le_mul_right hy (l : ℝ≥0∞))
    (fun g hg => hbound hκ₀ (h₀ g hg)) (fun g hg => hbound hκ₁ (h₁ g hg))
    (fun g hg => (hm g hg).mono_ac (Measure.smul_absolutelyContinuous))
    (fun S hS => hP S (hS.mono_ac (Measure.absolutelyContinuous_smul (by simpa using hκ))))
    (hTv.aemeasurable.const_mul _).aestronglyMeasurable
  -- Undo the scaling: `κ ^ (1 / p) = l M₀ ^ (1 - θ) M₁ ^ θ`.
  have hκp : κ ^ p.toReal⁻¹ = l * (M₀ ^ (1 - θ) * M₁ ^ θ) := by
    have hl1 : l ^ (1 - θ) * l ^ θ = l := by
      rw [← NNReal.rpow_add hl, sub_add_cancel, NNReal.rpow_one]
    rw [inv_toReal_eq_of_inv_eq hp₀ hp₁ (Ioo_subset_Icc_self hθ) hp, NNReal.rpow_add hκ,
      mul_comm (1 - θ), mul_comm θ, NNReal.rpow_mul, NNReal.rpow_mul, hκ₀, hκ₁, NNReal.mul_rpow,
      NNReal.mul_rpow, mul_mul_mul_comm, hl1]
  rw [eLpNorm_const_mul_ennreal hTv, eLpNorm_smul_measure_of_ne_zero' hκ, hκp,
    ENNReal.smul_def, smul_eq_mul] at key
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.2 hl) ENNReal.coe_ne_top).1
    (key.trans_eq ?_)
  push_cast
  ring

/-- **The off-diagonal Marcinkiewicz interpolation theorem on a class of functions.** Let `P` be a
class of functions containing the truncations `v 1_S` of a given `v ∈ Lᵖ`, for example
`L^{p₀} ∩ L^{p₁}` or `L^{p₀} + L^{p₁}`. Let `T` be an operator, with values in `[0, ∞]`-valued
functions, that is subadditive on `P` and of weak types `(p₀, q₀)` on `P ∩ L^{p₀}` and `(p₁, q₁)`
on `P ∩ L^{p₁}`:

`‖T g‖_{q₀, ∞} ≤ M₀ ‖g‖_{p₀}` and `‖T g‖_{q₁, ∞} ≤ M₁ ‖g‖_{p₁}`,

where `0 < pᵢ ≤ qᵢ ≤ ∞`, `p₀ ≠ p₁` and `q₀ ≠ q₁`. If `0 < θ < 1`,
`1 / p = (1 - θ) / p₀ + θ / p₁`, `1 / q = (1 - θ) / q₀ + θ / q₁`, and `T v` is almost everywhere
strongly measurable, then

`‖T v‖_q ≤ K M₀ ^ (1 - θ) M₁ ^ θ ‖v‖_p`, `K = TauCeti.marcinkiewiczConst q₀ q₁ q`. -/
theorem eLpNorm_le_marcinkiewiczConst_mul_of_forall_indicator (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁) (hqq : q₀ ≠ q₁) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (hP : ∀ S : Set α, NullMeasurableSet S μ → P (S.indicator v))
    (hadd : ∀ g h : α → E, P g → P h → T (g + h) ≤ᵐ[ν] T g + T h)
    (h₀ : ∀ g : α → E, P g → MemLp g p₀ μ → eLorentzNorm (T g) q₀ ∞ ν ≤ M₀ * eLpNorm g p₀ μ)
    (h₁ : ∀ g : α → E, P g → MemLp g p₁ μ → eLorentzNorm (T g) q₁ ∞ ν ≤ M₁ * eLpNorm g p₁ μ)
    (hv : MemLp v p μ) (hTv : AEStronglyMeasurable (T v) ν) :
    eLpNorm (T v) q ν ≤
      ↑(marcinkiewiczConst q₀ q₁ q * M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm v p μ := by
  -- Replace `Mᵢ` by `Mᵢ + ε` and let `ε → 0`.
  have hlim : Tendsto (fun ε : ℝ≥0 =>
      ↑(marcinkiewiczConst q₀ q₁ q * (M₀ + ε) ^ (1 - θ) * (M₁ + ε) ^ θ) * eLpNorm v p μ) (𝓝[>] 0)
      (𝓝 (↑(marcinkiewiczConst q₀ q₁ q * M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm v p μ)) := by
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.2 ?_) (Or.inr hv.eLpNorm_ne_top)
    have hM (M : ℝ≥0) {t : ℝ} (ht : 0 < t) :
        Tendsto (fun ε : ℝ≥0 => (M + ε) ^ t) (𝓝[>] 0) (𝓝 (M ^ t)) := by
      have h : Tendsto (fun ε : ℝ≥0 => M + ε) (𝓝[>] 0) (𝓝 (M + 0)) :=
        tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
      rw [add_zero] at h
      exact h.nnrpow tendsto_const_nhds (Or.inr ht)
    exact (tendsto_const_nhds.mul (hM M₀ (sub_pos.2 hθ.2))).mul (hM M₁ hθ.1)
  refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  have hε : ε ≠ 0 := (mem_Ioi.1 hε).ne'
  -- With a positive constant, a weak-type bound also holds outside `L^{pᵢ}`, trivially.
  have hbound {r s : ℝ≥0∞} (hr : r ≠ 0) {M : ℝ≥0} {g : α → E}
      (h : MemLp g r μ → eLorentzNorm (T g) s ∞ ν ≤ M * eLpNorm g r μ) :
      eLorentzNorm (T g) s ∞ ν ≤ ↑(M + ε) * eLpNorm g r μ := by
    by_cases hg : MemLp g r μ
    · exact (h hg).trans (by gcongr; exact le_self_add)
    · rw [memLp_iff_eLpNorm_of_ne_zero hr, not_lt_top_iff] at hg
      rw [hg, ENNReal.mul_top (by simp [hε])]
      exact le_top
  exact eLpNorm_le_marcinkiewiczConst_mul_of_ne_zero
    (P := fun g => P g ∧ AEStronglyMeasurable g μ) hp₀ hp₁ hpq₀ hpq₁ hpp hqq hθ hp hq
    (by simp [hε]) (by simp [hε]) (fun g h hg hh => hadd g h hg.1 hh.1)
    (fun g hg => hbound hp₀ (h₀ g hg.1)) (fun g hg => hbound hp₁ (h₁ g hg.1)) (fun g hg => hg.2)
    (fun S hS => ⟨hP S hS, hv.aestronglyMeasurable.indicator₀ hS⟩) hTv

end Sublinear

end TauCeti

namespace AddMonoidHom

open TauCeti

variable {α β E F : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [NormedAddCommGroup E] [NormedAddCommGroup F] {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} {θ : ℝ}

/-- **The off-diagonal Marcinkiewicz bound for an additive operator on a group of classes.** Let
`ι : D → L⁰(μ; E)` be an additive map, for example the inclusion of a submodule, and let
`T : D → L⁰(ν; F)` be additive. Suppose that `T` is of weak type `(p₀, q₀)` on the `f` with
`ι f ∈ L^{p₀}` and of weak type `(p₁, q₁)` on the `f` with `ι f ∈ L^{p₁}`, with constants `M₀` and
`M₁`. If `ι f ∈ Lᵖ` and every truncation `(ι f) 1_S` is the image under `ι` of some element of `D`,
then `‖T f‖_q ≤ K M₀ ^ (1 - θ) M₁ ^ θ ‖ι f‖_p` at the interpolated exponents, with
`K = TauCeti.marcinkiewiczConst q₀ q₁ q`. This is
`TauCeti.eLpNorm_le_marcinkiewiczConst_mul_of_forall_indicator` for the subadditive operator
`f ↦ ‖T f‖` on the class of functions whose almost everywhere class lies in the image of `ι`; the
weak-type bound at `p₀` makes `T` vanish on the kernel of `ι`, so `ι` need not be injective. -/
theorem eLpNorm_le_marcinkiewiczConst_mul_of_forall_indicator {D : Type*} [AddCommGroup D]
    (T : D →+ (β →ₘ[ν] F)) (ι : D →+ (α →ₘ[μ] E)) (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hpq₀ : p₀ ≤ q₀)
    (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁) (hqq : q₀ ≠ q₁) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, MemLp (ι f) p₀ μ → eLorentzNorm (T f) q₀ ∞ ν ≤ M₀ * eLpNorm (ι f) p₀ μ)
    (h₁ : ∀ f, MemLp (ι f) p₁ μ → eLorentzNorm (T f) q₁ ∞ ν ≤ M₁ * eLpNorm (ι f) p₁ μ)
    (f : D) (hf : MemLp (ι f) p μ)
    (hP : ∀ S : Set α, NullMeasurableSet S μ → ∃ g, (ι g : α → E) =ᵐ[μ] S.indicator (ι f)) :
    eLpNorm (T f) q ν ≤
      ↑(marcinkiewiczConst q₀ q₁ q * M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm (ι f) p μ := by
  classical
  -- `P g` says that the class of `g` lies in the image of `ι`, and `S g = ‖T d‖` for its preimage.
  let P (g : α → E) : Prop := ∃ d, (ι d : α → E) =ᵐ[μ] g
  let S (g : α → E) (y : β) : ℝ≥0∞ := if hg : P g then ‖T hg.choose y‖ₑ else 0
  have hS (g : α → E) (hg : P g) : S g = fun y => ‖T hg.choose y‖ₑ :=
    funext fun y => dite_eq_left hg
  -- `T` vanishes on the kernel of `ι`, by the weak-type bound at `p₀`.
  have hker {d d' : D} (h : ι d = ι d') : T d = T d' := by
    have h0 : (ι (d - d') : α → E) =ᵐ[μ] 0 := by
      rw [map_sub, h, sub_self]
      exact AEEqFun.coeFn_zero
    have hT := h₀ (d - d') (MemLp.zero.ae_eq h0.symm)
    rw [eLpNorm_congr_ae h0, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero,
      eLorentzNorm_eq_zero_iff (T _).aestronglyMeasurable (hp₀.bot_lt.trans_le hpq₀).ne'
        ENNReal.top_ne_zero] at hT
    rw [← sub_eq_zero, ← map_sub]
    exact AEEqFun.ext (hT.trans AEEqFun.coeFn_zero.symm)
  have hweak {r s : ℝ≥0∞} {M : ℝ≥0}
      (h : ∀ f, MemLp (ι f) r μ → eLorentzNorm (T f) s ∞ ν ≤ M * eLpNorm (ι f) r μ) (g : α → E)
      (hg : P g) (hgr : MemLp g r μ) : eLorentzNorm (S g) s ∞ ν ≤ M * eLpNorm g r μ := by
    rw [hS g hg, eLorentzNorm_eNorm (T _).aestronglyMeasurable, ← eLpNorm_congr_ae hg.choose_spec]
    exact h _ (hgr.ae_eq hg.choose_spec.symm)
  have hPf : P (ι f) := ⟨f, .rfl⟩
  have hSf : S (ι f) = fun y => ‖T f y‖ₑ := by
    rw [hS _ hPf, hker (AEEqFun.ext hPf.choose_spec)]
  have key := TauCeti.eLpNorm_le_marcinkiewiczConst_mul_of_forall_indicator (P := P) (T := S)
    (ν := ν) hp₀ hp₁ hpq₀ hpq₁ hpp hqq hθ hp hq hP (fun g h hg hh => ?_) (hweak h₀) (hweak h₁) hf
    (hSf ▸ (T f).aestronglyMeasurable.eNorm.aestronglyMeasurable)
  · rwa [hSf, eLpNorm_eNorm _ (T f).aestronglyMeasurable] at key
  · have hgh' : (ι (hg.choose + hh.choose) : α → E) =ᵐ[μ] g + h := by
      rw [map_add]
      exact (AEEqFun.coeFn_add _ _).trans (hg.choose_spec.add hh.choose_spec)
    have hgh : P (g + h) := ⟨_, hgh'⟩
    have hadd : T hgh.choose = T (hg.choose + hh.choose) :=
      hker (AEEqFun.ext (hgh.choose_spec.trans hgh'.symm))
    rw [hS _ hgh, hS _ hg, hS _ hh, hadd, map_add]
    filter_upwards [AEEqFun.coeFn_add (T hg.choose) (T hh.choose)] with y hy
    rw [hy]
    exact eNorm_add_le _ _

end AddMonoidHom
