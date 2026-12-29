/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.OffDiagonal
import TauCeti.MeasureTheory.Integral.Lebesgue.Indicator

/-!
# Off-diagonal Marcinkiewicz interpolation with an infinite target exponent

Let `T` be a subadditive operator of **weak type `(p₀, q₀)`**,

`r ^ q₀ * ν {T g > r} ≤ A₀ * (∫⁻ ‖g‖ ^ p₀ ∂μ) ^ (q₀ / p₀)`,

with finite exponents `0 < p₀ ≤ q₀`, and suppose that at the second endpoint the target exponent is
`q₁ = ∞`. A weak-type bound into `L^∞` is a strong one, so the second hypothesis is a bound
`‖T g‖_∞ ≤ b ‖g‖_{p₁}` for some `0 < p₁ ≤ ∞`, `p₁ ≠ p₀`. For `0 < θ < 1` define `p` and `q` by
`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀`. Then `T` is of **strong type
`(p, q)`**, with the explicit bound

`∫⁻ (T v) ^ q ∂ν ≤ q / (q - q₀) · A₀ d ^ (-q₀) · (b / e) ^ (q - q₀) · (∫⁻ ‖v‖ ^ p ∂μ) ^ (q / p)`

for any splitting parameters `d, e > 0` with `d + e ≤ 1`:

* for `p₁ = ∞`, an `L^∞` bound `T g ≤ b ‖g‖_∞`, this is
  `TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_eLpNormEssSup`. In the diagonal case
  `p₀ = q₀` it gives strong type `(p, p)` for every `p₀ < p < ∞`; the case `p₀ = 1` is
  `TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup`, derived from it here;
* for finite `p₁`, a bound `T g ≤ b (∫⁻ ‖g‖ ^ p₁ ∂μ) ^ (1 / p₁)`, this is
  `TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_lintegral_rpow`. Here `p₁` may lie
  on either side of `p₀`.

As in the case of finite exponents, `T` need only be subadditive and satisfy the two endpoint
bounds on a class `P` of functions that contains the truncations `v 1_S` of the given `v`.

Together with the theorem for finite exponents,
`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow`, these are the cases of the off-diagonal
Marcinkiewicz theorem of Grafakos (Theorem 1.4.19) in which the two target exponents differ: if
both were infinite they would agree, and if one of them is infinite it may be called `q₁`.

## The argument

Split `v` at a height `a`: the part where `‖v‖` is on the side of `a` that `L^{p₀}` controls goes
to the weak-type endpoint, the rest to the `L^∞` endpoint. The height is chosen so that the `L^∞`
bound puts the image of the second part below `e t`; then `T v > t` forces the image of the first
part above `d t`, and the weak-type bound applies to it alone
(`TauCeti.meas_ofReal_lt_le_setLIntegral_rpow_of_ae_le`).

* For `p₁ = ∞` the part of `v` below the height `a = (e / b) t` has `L^∞` norm at most `a`, so its
  image is at most `b a = e t`.
* For finite `p₁ > p`, the part below the height `a` has `∫⁻ ‖v‖ ^ p₁ ≤ a ^ (p₁ - p) ∫⁻ ‖v‖ ^ p`,
  and for `p₁ < p` the same holds for the part above the height. With `N = ∫⁻ ‖v‖ ^ p` the height
  `a = (e / b) ^ γ N ^ ((1 - γ) / p) t ^ γ`, `γ = p₁ / (p₁ - p)`, puts the image below `e t`.

Each case is the distributional estimate of `TauCeti.lintegral_rpow_le_of_meas_ofReal_lt_le_rpow`
at the height `c t ^ γ`, with only one endpoint term: the other one carries the constant `0`, and
its exponents `(2 γ p / (2 γ - 1), 2 q)` serve only to satisfy the relations of that estimate.
The relation `(q - q₀) / γ = q₀ (p - p₀) / p₀` between the height exponent and the interpolation
exponents is exactly what makes the powers of `N` and of `b / e` in the result combine to
`(b / e) ^ (q - q₀) N ^ (q / p)`.

## Main declarations

* `TauCeti.meas_ofReal_lt_le_setLIntegral_rpow_of_ae_le`: the truncation argument with one
  weak-type endpoint.
* `TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_eLpNormEssSup`: weak type
  `(p₀, q₀)` and an `L^∞` bound give strong type `(p, q)`.
* `TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_lintegral_rpow`: weak type
  `(p₀, q₀)` and strong type `(p₁, ∞)` give strong type `(p, q)`.
* `TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup`: the diagonal case, weak type
  `(1, 1)` and an `L^∞` bound give strong type `(p, p)` for every `1 < p < ∞`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Theorem 1.4.19.
* E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter V, §2.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G] {T : (α → G) → β → ℝ≥0∞}
  {P : (α → G) → Prop} {v : α → G}
  {p p₀ p₁ q q₀ b c d e t γ : ℝ} {A₀ : ℝ≥0∞}

/-- If an `L^∞`-type bound with constant `b ≤ 0` holds for `u`, then `u` vanishes almost
everywhere, so every positive power of it has integral `0`. -/
private theorem lintegral_rpow_eq_zero_of_ae_le_ofReal_mul_of_nonpos {u : β → ℝ≥0∞} {X : ℝ≥0∞}
    (hq : 0 < q) (hb : b ≤ 0) (h : u ≤ᵐ[ν] fun _ => ENNReal.ofReal b * X) :
    ∫⁻ y, u y ^ q ∂ν = 0 := by
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [h] with y hy
  rw [ENNReal.ofReal_of_nonpos hb, zero_mul, nonpos_iff_eq_zero] at hy
  rw [hy, ENNReal.zero_rpow_of_pos hq]

/-- **The truncation argument with one weak-type endpoint.** Split `v` along a null-measurable set
`S`, and suppose that `T` maps the part of `v` off `S` below the height `e t`. If, on a class `P` of
functions containing the truncations of `v`, the operator `T` is subadditive and of weak type
`(p₀, q₀)` with constant `A₀`, and `d + e ≤ 1`, then `T v > t` forces the image of the part of `v`
on `S` above `d t`, so

`ν {T v > t} ≤ A₀ d ^ (-q₀) t ^ (-q₀) (∫⁻ x in S, ‖v x‖ₑ ^ p₀ ∂μ) ^ (q₀ / p₀)`.

This is the form of `TauCeti.meas_ofReal_lt_le_add_setLIntegral_rpow` when the second endpoint is
an `L^∞` bound, which leaves no second term. -/
theorem meas_ofReal_lt_le_setLIntegral_rpow_of_ae_le (ht : 0 < t) (hp₀ : 0 < p₀)
    (hd : 0 < d) (he : 0 ≤ e) (hde : d + e ≤ 1) {S : Set α}
    (hS : NullMeasurableSet S μ)
    (hP : ∀ S : Set α, NullMeasurableSet S μ → P (S.indicator v))
    (hadd : ∀ g h : α → G, P g → P h → T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak₀ : ∀ g : α → G, P g → ∀ r : ℝ≥0∞,
      r ^ q₀ * ν {y | r < T g y} ≤ A₀ * (∫⁻ x, ‖g x‖ₑ ^ p₀ ∂μ) ^ (q₀ / p₀))
    (hsmall : T (Sᶜ.indicator v) ≤ᵐ[ν] fun _ => ENNReal.ofReal (e * t)) :
    ν {y | ENNReal.ofReal t < T v y} ≤
      A₀ * ENNReal.ofReal (d ^ (-q₀)) * ENNReal.ofReal (t ^ (-q₀)) *
        (∫⁻ x in S, ‖v x‖ₑ ^ p₀ ∂μ) ^ (q₀ / p₀) := by
  have hTv : T v ≤ᵐ[ν] T (S.indicator v) + T (Sᶜ.indicator v) := by
    simpa only [indicator_self_add_compl] using
      hadd _ _ (hP S hS) (hP _ hS.compl)
  have hnull : ν {y | ENNReal.ofReal (e * t) < T (Sᶜ.indicator v) y} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hsmall] with y hy using not_lt.2 hy
  have hS₀ : ∫⁻ x, ‖S.indicator v x‖ₑ ^ p₀ ∂μ = ∫⁻ x in S, ‖v x‖ₑ ^ p₀ ∂μ := by
    simp_rw [eNorm_indicator_rpow S v hp₀]
    exact lintegral_indicator₀ hS _
  calc ν {y | ENNReal.ofReal t < T v y}
      ≤ ν ({y | ENNReal.ofReal (d * t) < T (S.indicator v) y} ∪
          {y | ENNReal.ofReal (e * t) < T (Sᶜ.indicator v) y}) :=
        measure_mono_ae (setOf_ofReal_lt_ae_le_union ht.le hd.le he hde hTv)
    _ ≤ ν {y | ENNReal.ofReal (d * t) < T (S.indicator v) y} + 0 :=
        (measure_union_le _ _).trans_eq (by rw [hnull])
    _ ≤ ENNReal.ofReal ((d * t) ^ (-q₀)) *
          (A₀ * (∫⁻ x, ‖S.indicator v x‖ₑ ^ p₀ ∂μ) ^ (q₀ / p₀)) := by
        rw [add_zero]
        exact meas_ofReal_lt_le_of_weak (mul_pos hd ht) (hweak₀ _ (hP S hS) _)
    _ = _ := by
        rw [hS₀, Real.mul_rpow hd.le ht.le, ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
        ring

/-- The auxiliary exponents `(2 γ p / (2 γ - 1), 2 q)` satisfy the relation of a second endpoint
in the distributional estimate `TauCeti.lintegral_rpow_le_of_meas_ofReal_lt_le_rpow` at the height
exponent `γ`. For `γ ≥ 1` the first one exceeds `p`, and for `γ < 0` it lies in `(0, p)`. -/
private theorem auxiliary_exponents (hp : 0 < p) (hpq : p ≤ q) (hγ : 1 ≤ γ ∨ γ < 0) :
    (q - 2 * q) / γ = 2 * q * (p - 2 * γ * p / (2 * γ - 1)) / (2 * γ * p / (2 * γ - 1)) ∧
      2 * γ * p / (2 * γ - 1) ≤ 2 * q ∧
      (1 ≤ γ → p < 2 * γ * p / (2 * γ - 1)) ∧
      (γ < 0 → 0 < 2 * γ * p / (2 * γ - 1) ∧ 2 * γ * p / (2 * γ - 1) < p) := by
  have hγ0 : γ ≠ 0 := by rcases hγ with h | h <;> [linarith; exact h.ne]
  have hγ1 : 2 * γ - 1 ≠ 0 := by rcases hγ with h | h <;> linarith
  refine ⟨by field_simp; ring, ?_, fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  · rcases hγ with h | h
    · rw [div_le_iff₀ (by linarith)]; nlinarith
    · rw [div_le_iff_of_neg (by linarith)]; nlinarith
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · exact div_pos_of_neg_of_neg (by nlinarith) (by linarith)
  · rw [div_lt_iff_of_neg (by linarith)]; nlinarith

/-- Interpolation from a weak-type bound on the part of `v` above the height `c t ^ γ` alone, when
`T` maps the part below it under `e t`; this needs `p₀ < p` and `1 ≤ γ`. -/
private theorem lintegral_rpow_le_of_ae_le_lower (hv : AEMeasurable (‖v ·‖ₑ) μ)
    (hTv : AEMeasurable (T v) ν) (hp₀ : 0 < p₀) (hlt₀ : p₀ < p) (hpq₀ : p₀ ≤ q₀) (hpq : p ≤ q)
    (hγ : 1 ≤ γ) (hγ₀ : (q - q₀) / γ = q₀ * (p - p₀) / p₀) (hc : 0 < c) (hd : 0 < d)
    (he : 0 ≤ e) (hde : d + e ≤ 1)
    (hP : ∀ S : Set α, NullMeasurableSet S μ → P (S.indicator v))
    (hadd : ∀ g h : α → G, P g → P h → T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak₀ : ∀ g : α → G, P g → ∀ r : ℝ≥0∞,
      r ^ q₀ * ν {y | r < T g y} ≤ A₀ * (∫⁻ x, ‖g x‖ₑ ^ p₀ ∂μ) ^ (q₀ / p₀))
    (hsmall : ∀ t : ℝ, 0 < t →
      T ({x | ‖v x‖ₑ ≤ ENNReal.ofReal (c * t ^ γ)}.indicator v) ≤ᵐ[ν]
        fun _ => ENNReal.ofReal (e * t)) :
    ∫⁻ y, T v y ^ q ∂ν ≤
      ENNReal.ofReal (q * c ^ (q₀ * (p₀ - p) / p₀) / |q - q₀|) *
        (A₀ * ENNReal.ofReal (d ^ (-q₀))) * (∫⁻ x, ‖v x‖ₑ ^ p ∂μ) ^ (q₀ / p₀) := by
  have hp : 0 < p := hp₀.trans hlt₀
  obtain ⟨hγ₁, hpq₁, hlt₁, -⟩ := auxiliary_exponents hp hpq (Or.inl hγ)
  have h := lintegral_rpow_le_of_meas_ofReal_lt_le_rpow
    (A₀ := A₀ * ENNReal.ofReal (d ^ (-q₀))) (A₁ := 0) hv hTv hp₀ hlt₀
    (hlt₁ hγ) hpq₀ hpq₁ hγ₀ hγ₁ hc fun t ht => by
      have hS : NullMeasurableSet {x | ENNReal.ofReal (c * t ^ γ) < ‖v x‖ₑ} μ :=
        nullMeasurableSet_lt aemeasurable_const hv
      have hSc : {x | ENNReal.ofReal (c * t ^ γ) < ‖v x‖ₑ}ᶜ =
          {x | ‖v x‖ₑ ≤ ENNReal.ofReal (c * t ^ γ)} := by
        ext x
        simp
      rw [zero_mul, zero_mul, add_zero]
      exact meas_ofReal_lt_le_setLIntegral_rpow_of_ae_le ht hp₀ hd he hde hS hP hadd hweak₀
        (hSc ▸ hsmall t ht)
  simpa only [mul_zero, zero_mul, add_zero] using h

/-- Interpolation from a weak-type bound on the part of `v` up to the height `c t ^ γ` alone, when
`T` maps the part above it under `e t`; this needs `p < p₀` and `γ < 0`. -/
private theorem lintegral_rpow_le_of_ae_le_upper (hv : AEMeasurable (‖v ·‖ₑ) μ)
    (hTv : AEMeasurable (T v) ν) (hp : 0 < p) (hlt₀ : p < p₀) (hpq₀ : p₀ ≤ q₀) (hpq : p ≤ q)
    (hγ : γ < 0) (hγ₀ : (q - q₀) / γ = q₀ * (p - p₀) / p₀) (hc : 0 < c) (hd : 0 < d)
    (he : 0 ≤ e) (hde : d + e ≤ 1)
    (hP : ∀ S : Set α, NullMeasurableSet S μ → P (S.indicator v))
    (hadd : ∀ g h : α → G, P g → P h → T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak₀ : ∀ g : α → G, P g → ∀ r : ℝ≥0∞,
      r ^ q₀ * ν {y | r < T g y} ≤ A₀ * (∫⁻ x, ‖g x‖ₑ ^ p₀ ∂μ) ^ (q₀ / p₀))
    (hsmall : ∀ t : ℝ, 0 < t →
      T ({x | ENNReal.ofReal (c * t ^ γ) < ‖v x‖ₑ}.indicator v) ≤ᵐ[ν]
        fun _ => ENNReal.ofReal (e * t)) :
    ∫⁻ y, T v y ^ q ∂ν ≤
      ENNReal.ofReal (q * c ^ (q₀ * (p₀ - p) / p₀) / |q - q₀|) *
        (A₀ * ENNReal.ofReal (d ^ (-q₀))) * (∫⁻ x, ‖v x‖ₑ ^ p ∂μ) ^ (q₀ / p₀) := by
  have hp₀ : 0 < p₀ := hp.trans hlt₀
  obtain ⟨hγ₁, hpq₁, -, hlt₁⟩ := auxiliary_exponents hp hpq (Or.inr hγ)
  obtain ⟨hp₁, hlt₁⟩ := hlt₁ hγ
  have h := lintegral_rpow_le_of_meas_ofReal_lt_le_rpow (A₀ := 0)
    (A₁ := A₀ * ENNReal.ofReal (d ^ (-q₀))) hv hTv hp₁ hlt₁
    hlt₀ hpq₁ hpq₀ hγ₁ hγ₀ hc fun t ht => by
      have hS : NullMeasurableSet {x | ‖v x‖ₑ ≤ ENNReal.ofReal (c * t ^ γ)} μ :=
        nullMeasurableSet_le hv aemeasurable_const
      have hSc : {x | ‖v x‖ₑ ≤ ENNReal.ofReal (c * t ^ γ)}ᶜ =
          {x | ENNReal.ofReal (c * t ^ γ) < ‖v x‖ₑ} := by
        ext x
        simp
      rw [zero_mul, zero_mul, zero_add]
      exact meas_ofReal_lt_le_setLIntegral_rpow_of_ae_le ht hp₀ hd he hde hS hP hadd hweak₀
        (hSc ▸ hsmall t ht)
  simpa only [mul_zero, zero_mul, zero_add] using h

/-- If the weak-type bound of `T` at `v` vanishes, then `T v` vanishes almost everywhere, so every
power of it has integral `0`. -/
private theorem lintegral_rpow_eq_zero_of_mul_eq_zero (hv : P v)
    (hTv : AEMeasurable (T v) ν) (hq : 0 < q)
    (hweak₀ : ∀ g : α → G, P g → ∀ r : ℝ≥0∞,
      r ^ q₀ * ν {y | r < T g y} ≤ A₀ * (∫⁻ x, ‖g x‖ₑ ^ p₀ ∂μ) ^ (q₀ / p₀))
    (h0 : A₀ * (∫⁻ x, ‖v x‖ₑ ^ p₀ ∂μ) ^ (q₀ / p₀) = 0) :
    ∫⁻ y, T v y ^ q ∂ν = 0 := by
  rw [lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν hTv hq]
  refine mul_eq_zero_of_right _ ((setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_).trans
    lintegral_zero)
  have hnull := meas_ofReal_lt_le_of_weak ht (hweak₀ v hv _)
  rw [h0, mul_zero, nonpos_iff_eq_zero] at hnull
  rw [hnull, zero_mul]

/-! ### An `L^∞` bound at the second endpoint -/

/-- The exponents of interpolation between weak type `(p₀, q₀)` and an `L^∞` bound: `p₀ < p`,
`q₀ < q`, `p ≤ q`, and the relations of the height exponent `γ = 1`. -/
private theorem exponents_top (hp₀ : 0 < p₀) (hpq₀ : p₀ ≤ q₀) {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) (hp : p⁻¹ = (1 - θ) / p₀) (hq : q⁻¹ = (1 - θ) / q₀) :
    p₀ < p ∧ q₀ < q ∧ p ≤ q ∧ (q - q₀) / 1 = q₀ * (p - p₀) / p₀ ∧
      q₀ * (p₀ - p) / p₀ = q₀ - q ∧ q₀ / p₀ = q / p := by
  have hθ : 0 < 1 - θ := by linarith
  have hq₀ : 0 < q₀ := hp₀.trans_le hpq₀
  have hp' : p = p₀ / (1 - θ) := by rw [← inv_inv p, hp, inv_div]
  have hq' : q = q₀ / (1 - θ) := by rw [← inv_inv q, hq, inv_div]
  subst hp' hq'
  refine ⟨(lt_div_iff₀ hθ).2 (by nlinarith), (lt_div_iff₀ hθ).2 (by nlinarith),
    div_le_div_of_nonneg_right hpq₀ hθ.le, ?_, ?_, ?_⟩ <;> field_simp

/-- **Off-diagonal Marcinkiewicz interpolation with an `L^∞` endpoint.** Let `P` be a class of
functions that contains the truncation `v 1_S` for every null-measurable set `S`, and let `T` be
subadditive on `P`, of weak type `(p₀, q₀)` with constant `A₀`,

`r ^ q₀ * ν {T g > r} ≤ A₀ * (∫⁻ ‖g‖ ^ p₀ ∂μ) ^ (q₀ / p₀)` for every `g ∈ P` and every `r`,

with `0 < p₀ ≤ q₀`, and bounded on `L^∞`, `T g ≤ b ‖g‖_∞`. For `0 < θ < 1` let
`1 / p = (1 - θ) / p₀` and `1 / q = (1 - θ) / q₀`. Then `T` is of strong type `(p, q)`:

`∫⁻ (T v) ^ q ∂ν ≤ q / (q - q₀) · A₀ d ^ (-q₀) · (b / e) ^ (q - q₀) · (∫⁻ ‖v‖ ^ p ∂μ) ^ (q / p)`,

for any splitting parameters `d, e > 0` with `d + e ≤ 1`. For `p₀ = q₀ = 1` this is the diagonal
theorem `TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup` at its height parameter
`c = e / b`, with the same constant. -/
theorem lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_eLpNormEssSup
    (hv : AEMeasurable (‖v ·‖ₑ) μ) (hTv : AEMeasurable (T v) ν) (hp₀ : 0 < p₀)
    (hpq₀ : p₀ ≤ q₀) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hp : p⁻¹ = (1 - θ) / p₀)
    (hq : q⁻¹ = (1 - θ) / q₀)
    (hd : 0 < d) (he : 0 < e) (hde : d + e ≤ 1)
    (hP : ∀ S : Set α, NullMeasurableSet S μ → P (S.indicator v))
    (hadd : ∀ g h : α → G, P g → P h → T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak₀ : ∀ g : α → G, P g → ∀ r : ℝ≥0∞,
      r ^ q₀ * ν {y | r < T g y} ≤ A₀ * (∫⁻ x, ‖g x‖ₑ ^ p₀ ∂μ) ^ (q₀ / p₀))
    (hinfty : ∀ g : α → G, P g → T g ≤ᵐ[ν] fun _ => ENNReal.ofReal b * eLpNormEssSup g μ) :
    ∫⁻ y, T v y ^ q ∂ν ≤
      ENNReal.ofReal (q / (q - q₀)) * (A₀ * ENNReal.ofReal (d ^ (-q₀))) *
        ENNReal.ofReal ((b / e) ^ (q - q₀)) * (∫⁻ x, ‖v x‖ₑ ^ p ∂μ) ^ (q / p) := by
  obtain ⟨hlt₀, hqq, hpq, hγ₀, hE, hratio⟩ := exponents_top hp₀ hpq₀ hθ₀ hθ₁ hp hq
  have hq : 0 < q := (hp₀.trans hlt₀).trans_le hpq
  rcases le_or_gt b 0 with hb | hb
  · -- With `b ≤ 0` the operator vanishes almost everywhere.
    rw [lintegral_rpow_eq_zero_of_ae_le_ofReal_mul_of_nonpos hq hb
      (hinfty v (by simpa only [indicator_univ] using hP univ .univ))]
    exact zero_le
  -- Below the height `(e / b) t` the part of `v` is mapped under `e t`.
  refine (lintegral_rpow_le_of_ae_le_lower hv hTv hp₀ hlt₀ hpq₀ hpq le_rfl hγ₀ (div_pos he hb) hd
    he.le hde hP hadd hweak₀ fun t ht => ?_).trans_eq ?_
  · have hR : NullMeasurableSet {x | ‖v x‖ₑ ≤ ENNReal.ofReal (e / b * t ^ (1 : ℝ))} μ :=
      nullMeasurableSet_le hv aemeasurable_const
    filter_upwards [hinfty _ (hP _ hR)] with y hy
    refine hy.trans ?_
    have hsup : eLpNormEssSup ({x | ‖v x‖ₑ ≤ ENNReal.ofReal (e / b * t ^ (1 : ℝ))}.indicator v) μ ≤
        ENNReal.ofReal (e / b * t ^ (1 : ℝ)) :=
      eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x => by
        by_cases hx : x ∈ {x | ‖v x‖ₑ ≤ ENNReal.ofReal (e / b * t ^ (1 : ℝ))}
        · rwa [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, eNorm_zero]
          exact zero_le)
    calc _ ≤ ENNReal.ofReal b * ENNReal.ofReal (e / b * t ^ (1 : ℝ)) := by gcongr
      _ = ENNReal.ofReal (e * t) := by
          rw [← ENNReal.ofReal_mul hb.le, Real.rpow_one]
          congr 1
          field_simp
  · rw [hE, hratio, ← neg_sub q q₀, Real.rpow_neg_eq_inv_rpow, inv_div, abs_of_pos (sub_pos.2 hqq),
      mul_div_right_comm, ENNReal.ofReal_mul (div_pos hq (sub_pos.2 hqq)).le]
    ring

/-! ### A strong `(p₁, ∞)` bound at the second endpoint -/

/-- The exponents of interpolation between weak type `(p₀, q₀)` and strong type `(p₁, ∞)`: `p`
lies strictly between `p₀` and `p₁`, `q₀ < q`, `p ≤ q`, and the height exponent
`γ = p₁ / (p₁ - p)` satisfies `(q - q₀) / γ = q₀ (p - p₀) / p₀`. -/
private theorem exponents_finite (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hpq₀ : p₀ ≤ q₀) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hp : p⁻¹ = (1 - θ) / p₀ + θ / p₁) (hq : q⁻¹ = (1 - θ) / q₀) :
    0 < p ∧ q₀ < q ∧ p ≤ q ∧ (p₀ < p₁ → p₀ < p ∧ p < p₁) ∧ (p₁ < p₀ → p₁ < p ∧ p < p₀) ∧
      (q - q₀) / (p₁ / (p₁ - p)) = q₀ * (p - p₀) / p₀ := by
  have hθ : 0 < 1 - θ := by linarith
  have hq₀ : 0 < q₀ := hp₀.trans_le hpq₀
  have hP : 0 < p⁻¹ := by rw [hp]; positivity
  have hp0 : 0 < p := inv_pos.1 hP
  have hq' : q = q₀ / (1 - θ) := by rw [← inv_inv q, hq, inv_div]
  have hp' : p⁻¹ = (1 - θ) * p₀⁻¹ + θ * p₁⁻¹ := by rw [hp]; ring
  have hqq : q₀ < q := hq' ▸ (lt_div_iff₀ hθ).2 (by nlinarith)
  have hpq : p ≤ q := by
    refine (inv_le_inv₀ (hq₀.trans hqq) hp0).1 ?_
    rw [hq, hp]
    calc (1 - θ) / q₀ ≤ (1 - θ) / p₀ := div_le_div_of_nonneg_left hθ.le hp₀ hpq₀
      _ ≤ (1 - θ) / p₀ + θ / p₁ := le_add_of_nonneg_right (by positivity)
  have hp2 : p₀ * p₁ = p * ((1 - θ) * p₁ + θ * p₀) := by
    field_simp at hp
    linear_combination hp
  have hq2 : q * (1 - θ) = q₀ := by rw [hq']; field_simp
  refine ⟨hp0, hqq, hpq, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, ?_⟩
  · exact (inv_lt_inv₀ hp0 hp₀).1 (by rw [hp']; nlinarith [inv_strictAnti₀ hp₀ h])
  · exact (inv_lt_inv₀ hp₁ hp0).1 (by rw [hp']; nlinarith [inv_strictAnti₀ hp₀ h])
  · exact (inv_lt_inv₀ hp0 hp₁).1 (by rw [hp']; nlinarith [inv_strictAnti₀ hp₁ h])
  · exact (inv_lt_inv₀ hp₀ hp0).1 (by rw [hp']; nlinarith [inv_strictAnti₀ hp₁ h])
  · rw [div_div_eq_mul_div, div_eq_div_iff hp₁.ne' hp₀.ne']
    linear_combination q * hp2 + ((p₁ - p) * p₀ + (p - p₀) * p₁) * hq2

/-- The strong-type bound maps the part of `v` on `R` under `e t`, if on `R` the `p₁`-th power of
`‖v‖ₑ` is at most `a ^ (p₁ - p)` times its `p`-th power and `a ^ (p₁ - p) N = ((e / b) t) ^ p₁` for
`N = ∫⁻ ‖v‖ₑ ^ p`. -/
private theorem indicator_ae_le_ofReal_mul (hv : AEMeasurable (‖v ·‖ₑ) μ) (hb : 0 < b) (he : 0 < e)
    (ht : 0 < t) (hp₁ : 0 < p₁) {a : ℝ} (ha : 0 < a) (hNt : ∫⁻ x, ‖v x‖ₑ ^ p ∂μ ≠ ∞)
    {R : Set α} (hR : P (R.indicator v))
    (hstrong : ∀ g : α → G, P g →
      T g ≤ᵐ[ν] fun _ => ENNReal.ofReal b * (∫⁻ x, ‖g x‖ₑ ^ p₁ ∂μ) ^ (1 / p₁))
    (hpt : ∀ x ∈ R, ‖v x‖ₑ ^ p₁ ≤ ENNReal.ofReal a ^ (p₁ - p) * ‖v x‖ₑ ^ p)
    (ha' : a ^ (p₁ - p) * (∫⁻ x, ‖v x‖ₑ ^ p ∂μ).toReal = (e / b * t) ^ p₁) :
    T (R.indicator v) ≤ᵐ[ν] fun _ => ENNReal.ofReal (e * t) := by
  filter_upwards [hstrong _ hR] with y hy
  refine hy.trans ?_
  have hint : ∫⁻ x, ‖R.indicator v x‖ₑ ^ p₁ ∂μ ≤
      ENNReal.ofReal a ^ (p₁ - p) * ∫⁻ x, ‖v x‖ₑ ^ p ∂μ := by
    rw [← lintegral_const_mul'' _ (hv.pow_const p)]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ R
    · rw [indicator_of_mem hx]
      exact hpt x hx
    · rw [indicator_of_notMem hx, eNorm_zero, ENNReal.zero_rpow_of_pos hp₁]
      exact zero_le
  have hpow : ENNReal.ofReal a ^ (p₁ - p) * ∫⁻ x, ‖v x‖ₑ ^ p ∂μ =
      ENNReal.ofReal ((e / b * t) ^ p₁) := by
    rw [← ha', ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos ha,
      ENNReal.ofReal_toReal hNt]
  have hroot : ENNReal.ofReal ((e / b * t) ^ p₁) ^ (1 / p₁) = ENNReal.ofReal (e / b * t) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), one_div,
      Real.rpow_rpow_inv (by positivity) hp₁.ne']
  calc _ ≤ ENNReal.ofReal b *
        (ENNReal.ofReal a ^ (p₁ - p) * ∫⁻ x, ‖v x‖ₑ ^ p ∂μ) ^ (1 / p₁) := by
        gcongr
    _ = ENNReal.ofReal (b * (e / b * t)) := by rw [hpow, hroot, ENNReal.ofReal_mul hb.le]
    _ = ENNReal.ofReal (e * t) := by
        congr 1
        field_simp

/-- At the height `c t ^ γ`, `c = (e / b) ^ γ N ^ ((1 - γ) / p)` with `γ (p₁ - p) = p₁`, the power
bound `(c t ^ γ) ^ (p₁ - p) N` of the strong-type part is exactly `((e / b) t) ^ p₁`. -/
private theorem height_rpow_sub_mul_eq (hp : 0 < p) (hb : 0 < b) (he : 0 < e) (ht : 0 < t)
    {N : ℝ} (hN : 0 < N) (hγ : γ * (p₁ - p) = p₁) :
    ((e / b) ^ γ * N ^ ((1 - γ) / p) * t ^ γ) ^ (p₁ - p) * N = (e / b * t) ^ p₁ := by
  have hNe : (1 - γ) / p * (p₁ - p) = -1 := by
    rw [div_mul_eq_mul_div, div_eq_iff hp.ne']
    linear_combination -hγ
  -- Raised to `p₁ - p`, the factors `(e / b) ^ γ`, `N ^ ((1 - γ) / p)` and `t ^ γ` become
  -- `(e / b) ^ p₁`, `N⁻¹` and `t ^ p₁`.
  have heb : ((e / b) ^ γ) ^ (p₁ - p) = (e / b) ^ p₁ := by
    rw [← Real.rpow_mul (div_pos he hb).le, hγ]
  have hN' : (N ^ ((1 - γ) / p)) ^ (p₁ - p) = N⁻¹ := by
    rw [← Real.rpow_mul hN.le, hNe, Real.rpow_neg_one]
  have htγ : (t ^ γ) ^ (p₁ - p) = t ^ p₁ := by rw [← Real.rpow_mul ht.le, hγ]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    heb, hN', htγ, Real.mul_rpow (div_pos he hb).le ht.le]
  field_simp

/-- At the height constant `c = (e / b) ^ γ N ^ ((1 - γ) / p)`, the constant of the distributional
estimate becomes `q / (q - q₀) · (b / e) ^ (q - q₀)` and the power of `N` becomes `q / p`: the
factor `N ^ ((1 - γ) / p)` is handled by `TauCeti.ofReal_mul_rpow_div_mul_rpow_eq`, and the factor
`(e / b) ^ γ` contributes `(e / b) ^ (q₀ - q)`. -/
private theorem ofReal_mul_rpow_div_mul_rpow_eq_div_rpow (hp : 0 < p) (hp₀ : 0 < p₀)
    (hq : 0 < q) (hb : 0 < b) (he : 0 < e) (hqq : q₀ < q) (hγ : γ ≠ 0)
    (hγ₀ : (q - q₀) / γ = q₀ * (p - p₀) / p₀) {N : ℝ≥0∞} (hN0 : N ≠ 0) (hNt : N ≠ ∞)
    (A : ℝ≥0∞) :
    ENNReal.ofReal (q * ((e / b) ^ γ * N.toReal ^ ((1 - γ) / p)) ^ (q₀ * (p₀ - p) / p₀) /
        |q - q₀|) * A * N ^ (q₀ / p₀) =
      ENNReal.ofReal (q / (q - q₀)) * A * ENNReal.ofReal ((b / e) ^ (q - q₀)) * N ^ (q / p) := by
  have hNr : 0 < N.toReal := ENNReal.toReal_pos hN0 hNt
  -- The power of `e / b` is `γ q₀ (p₀ - p) / p₀ = q₀ - q`.
  have hE : γ * (q₀ * (p₀ - p) / p₀) = q₀ - q := by
    rw [div_eq_iff hγ] at hγ₀
    rw [show q₀ * (p₀ - p) / p₀ = -(q₀ * (p - p₀) / p₀) by ring]
    linear_combination hγ₀
  have hsplit : q * ((e / b) ^ γ * N.toReal ^ ((1 - γ) / p)) ^ (q₀ * (p₀ - p) / p₀) / |q - q₀| =
      (b / e) ^ (q - q₀) * (q * (N.toReal ^ ((1 - γ) / p)) ^ (q₀ * (p₀ - p) / p₀) / (q - q₀)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (div_pos he hb).le, hE,
      ← neg_sub q q₀, Real.rpow_neg_eq_inv_rpow, inv_div, abs_of_pos (sub_pos.2 hqq)]
    ring
  rw [hsplit, ENNReal.ofReal_mul (by positivity), mul_assoc (ENNReal.ofReal ((b / e) ^ (q - q₀))),
    mul_assoc (ENNReal.ofReal ((b / e) ^ (q - q₀))),
    ofReal_mul_rpow_div_mul_rpow_eq hp hp₀ hγ hq (sub_pos.2 hqq).le A hγ₀ hN0 hNt]
  ring

/-- Off-diagonal Marcinkiewicz interpolation with target exponent `q₁ = ∞`, when `b > 0` and
`∫⁻ ‖v‖ₑ ^ p` is finite and nonzero: `v` is split at the height `c t ^ γ` with `γ = p₁ / (p₁ - p)`
and `c = (e / b) ^ γ N ^ ((1 - γ) / p)`, `N = ∫⁻ ‖v‖ₑ ^ p`. -/
private theorem lintegral_rpow_le_of_le_lintegral_rpow_of_ne_zero_of_ne_top
    (hv : AEMeasurable (‖v ·‖ₑ) μ) (hTv : AEMeasurable (T v) ν) (hpp : p₀ ≠ p₁) (hp₀ : 0 < p₀)
    (hp₁ : 0 < p₁) (hpq₀ : p₀ ≤ q₀) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hp : p⁻¹ = (1 - θ) / p₀ + θ / p₁) (hq : q⁻¹ = (1 - θ) / q₀) (hb : 0 < b) (hd : 0 < d)
    (he : 0 < e) (hde : d + e ≤ 1)
    (hP : ∀ S : Set α, NullMeasurableSet S μ → P (S.indicator v))
    (hadd : ∀ g h : α → G, P g → P h → T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak₀ : ∀ g : α → G, P g → ∀ r : ℝ≥0∞,
      r ^ q₀ * ν {y | r < T g y} ≤ A₀ * (∫⁻ x, ‖g x‖ₑ ^ p₀ ∂μ) ^ (q₀ / p₀))
    (hstrong : ∀ g : α → G, P g →
      T g ≤ᵐ[ν] fun _ => ENNReal.ofReal b * (∫⁻ x, ‖g x‖ₑ ^ p₁ ∂μ) ^ (1 / p₁))
    (hN0 : ∫⁻ x, ‖v x‖ₑ ^ p ∂μ ≠ 0) (hNt : ∫⁻ x, ‖v x‖ₑ ^ p ∂μ ≠ ∞) :
    ∫⁻ y, T v y ^ q ∂ν ≤
      ENNReal.ofReal (q / (q - q₀)) * (A₀ * ENNReal.ofReal (d ^ (-q₀))) *
        ENNReal.ofReal ((b / e) ^ (q - q₀)) * (∫⁻ x, ‖v x‖ₑ ^ p ∂μ) ^ (q / p) := by
  obtain ⟨hp0, hqq, hpq, hlo, hhi, hγ₀⟩ := exponents_finite hp₀ hp₁ hpq₀ hθ₀ hθ₁ hp hq
  have hq : 0 < q := hp0.trans_le hpq
  set N := ∫⁻ x, ‖v x‖ₑ ^ p ∂μ
  have hNr : 0 < N.toReal := ENNReal.toReal_pos hN0 hNt
  have hpp₁ : p₁ - p ≠ 0 := by
    rcases hpp.lt_or_gt with h | h
    · exact sub_ne_zero.2 (hlo h).2.ne'
    · exact sub_ne_zero.2 (hhi h).1.ne
  set γ := p₁ / (p₁ - p)
  set c := (e / b) ^ γ * N.toReal ^ ((1 - γ) / p)
  have hc : 0 < c := by positivity
  have ha : ∀ t : ℝ, 0 < t → (c * t ^ γ) ^ (p₁ - p) * N.toReal = (e / b * t) ^ p₁ :=
    fun t ht => height_rpow_sub_mul_eq hp0 hb he ht hNr (div_mul_cancel₀ _ hpp₁)
  have hconst := ofReal_mul_rpow_div_mul_rpow_eq_div_rpow hp0 hp₀ hq hb he hqq
    (div_ne_zero hp₁.ne' hpp₁) hγ₀ hN0 hNt (A₀ * ENNReal.ofReal (d ^ (-q₀)))
  rcases hpp.lt_or_gt with h | h
  · -- For `p₀ < p₁` the weak-type endpoint takes the part of `v` above the height.
    obtain ⟨hlt₀, hlt⟩ := hlo h
    refine (lintegral_rpow_le_of_ae_le_lower hv hTv hp₀ hlt₀
      hpq₀ hpq ((le_div_iff₀ (sub_pos.2 hlt)).2 (by linarith)) hγ₀ hc hd he.le hde hP hadd
      hweak₀ fun t ht => indicator_ae_le_ofReal_mul hv hb he ht hp₁ (by positivity) hNt
        (hP _ (nullMeasurableSet_le hv aemeasurable_const)) hstrong (fun x hx => ?_)
        (ha t ht)).trans_eq hconst
    exact ENNReal.rpow_le_rpow_sub_mul_rpow hp₁ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx)
      (ENNReal.rpow_le_rpow hx (sub_nonneg.2 hlt.le))
  · -- For `p₁ < p₀` the weak-type endpoint takes the part of `v` up to the height.
    obtain ⟨hlt, hlt₀⟩ := hhi h
    refine (lintegral_rpow_le_of_ae_le_upper hv hTv hp0 hlt₀
      hpq₀ hpq (div_neg_of_pos_of_neg hp₁ (sub_neg.2 hlt)) hγ₀ hc hd he.le hde hP hadd
      hweak₀ fun t ht => indicator_ae_le_ofReal_mul hv hb he ht hp₁ (by positivity) hNt
        (hP _ (nullMeasurableSet_lt aemeasurable_const hv)) hstrong (fun x hx => ?_)
        (ha t ht)).trans_eq hconst
    rcases eq_or_ne ‖v x‖ₑ ∞ with hxt | hxt
    · -- At an infinite value both sides are infinite.
      have hpos : ENNReal.ofReal (c * t ^ γ) ^ (p₁ - p) ≠ 0 := by
        simp [ENNReal.rpow_eq_zero_iff, hlt.le]
      rw [hxt, ENNReal.top_rpow_of_pos hp₁, ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top hpos]
    · exact ENNReal.rpow_le_rpow_sub_mul_rpow hp₁ hxt
        (ENNReal.rpow_le_rpow_of_nonpos hx.le (sub_nonpos.2 hlt.le))

/-- **Off-diagonal Marcinkiewicz interpolation with target exponent `q₁ = ∞`.** Let `P` be a class
of functions that contains the truncation `v 1_S` for every null-measurable set `S`, and let `T` be
subadditive on `P`, of weak type `(p₀, q₀)` with constant `A₀`,

`r ^ q₀ * ν {T g > r} ≤ A₀ * (∫⁻ ‖g‖ ^ p₀ ∂μ) ^ (q₀ / p₀)` for every `g ∈ P` and every `r`,

with `0 < p₀ ≤ q₀`, and of strong type `(p₁, ∞)`, `T g ≤ b (∫⁻ ‖g‖ ^ p₁ ∂μ) ^ (1 / p₁)`, with
`0 < p₁` and `p₁ ≠ p₀`. For `0 < θ < 1` let `1 / p = (1 - θ) / p₀ + θ / p₁` and
`1 / q = (1 - θ) / q₀`. Then `T` is of strong type `(p, q)`:

`∫⁻ (T v) ^ q ∂ν ≤ q / (q - q₀) · A₀ d ^ (-q₀) · (b / e) ^ (q - q₀) · (∫⁻ ‖v‖ ^ p ∂μ) ^ (q / p)`,

for any splitting parameters `d, e > 0` with `d + e ≤ 1`. The case `p₁ = ∞` is
`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_eLpNormEssSup`. -/
theorem lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_lintegral_rpow
    (hv : AEMeasurable (‖v ·‖ₑ) μ) (hTv : AEMeasurable (T v) ν) (hpp : p₀ ≠ p₁) (hp₀ : 0 < p₀)
    (hp₁ : 0 < p₁) (hpq₀ : p₀ ≤ q₀) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hp : p⁻¹ = (1 - θ) / p₀ + θ / p₁) (hq : q⁻¹ = (1 - θ) / q₀) (hd : 0 < d)
    (he : 0 < e) (hde : d + e ≤ 1)
    (hP : ∀ S : Set α, NullMeasurableSet S μ → P (S.indicator v))
    (hadd : ∀ g h : α → G, P g → P h → T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak₀ : ∀ g : α → G, P g → ∀ r : ℝ≥0∞,
      r ^ q₀ * ν {y | r < T g y} ≤ A₀ * (∫⁻ x, ‖g x‖ₑ ^ p₀ ∂μ) ^ (q₀ / p₀))
    (hstrong : ∀ g : α → G, P g →
      T g ≤ᵐ[ν] fun _ => ENNReal.ofReal b * (∫⁻ x, ‖g x‖ₑ ^ p₁ ∂μ) ^ (1 / p₁)) :
    ∫⁻ y, T v y ^ q ∂ν ≤
      ENNReal.ofReal (q / (q - q₀)) * (A₀ * ENNReal.ofReal (d ^ (-q₀))) *
        ENNReal.ofReal ((b / e) ^ (q - q₀)) * (∫⁻ x, ‖v x‖ₑ ^ p ∂μ) ^ (q / p) := by
  obtain ⟨hp0, hqq, hpq, -, -, -⟩ := exponents_finite hp₀ hp₁ hpq₀ hθ₀ hθ₁ hp hq
  have hq0 : 0 < q := hp0.trans_le hpq
  have hPv : P v := by simpa only [indicator_univ] using hP univ .univ
  rcases le_or_gt b 0 with hb | hb
  · -- With `b ≤ 0` the operator vanishes almost everywhere.
    rw [lintegral_rpow_eq_zero_of_ae_le_ofReal_mul_of_nonpos hq0 hb (hstrong v hPv)]
    exact zero_le
  by_cases h0 : A₀ * (∫⁻ x, ‖v x‖ₑ ^ p₀ ∂μ) ^ (q₀ / p₀) = 0
  · rw [lintegral_rpow_eq_zero_of_mul_eq_zero hPv hTv hq0 hweak₀ h0]
    exact zero_le
  have hN0 : ∫⁻ x, ‖v x‖ₑ ^ p ∂μ ≠ 0 := by
    -- If `∫⁻ ‖v‖ ^ p = 0`, then `v` vanishes almost everywhere, and so does the weak-type bound.
    refine fun hN0 => h0 ?_
    have hv0 : ∀ᵐ x ∂μ, ‖v x‖ₑ = 0 := by
      filter_upwards [(lintegral_eq_zero_iff' (hv.pow_const p)).1 hN0] with x hx
      simpa [ENNReal.rpow_eq_zero_iff, hp0, hp0.not_gt] using hx
    rw [lintegral_congr_ae (hv0.mono fun x hx => by rw [hx, ENNReal.zero_rpow_of_pos hp₀]),
      lintegral_zero, ENNReal.zero_rpow_of_pos (div_pos (hp₀.trans_le hpq₀) hp₀), mul_zero]
  rcases eq_or_ne (∫⁻ x, ‖v x‖ₑ ^ p ∂μ) ∞ with hNt | hNt
  · -- With `∫⁻ ‖v‖ ^ p = ∞` the right-hand side is infinite.
    rw [hNt, ENNReal.top_rpow_of_pos (div_pos hq0 hp0), ENNReal.mul_top]
    · exact le_top
    · exact mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 (div_pos hq0 (sub_pos.2 hqq))).ne'
        (mul_ne_zero (left_ne_zero_of_mul h0) (ENNReal.ofReal_pos.2 (by positivity)).ne'))
        (ENNReal.ofReal_pos.2 (by positivity)).ne'
  exact lintegral_rpow_le_of_le_lintegral_rpow_of_ne_zero_of_ne_top hv hTv hpp hp₀ hp₁ hpq₀ hθ₀
    hθ₁ hp hq hb hd he hde hP hadd hweak₀ hstrong hN0 hNt

/-! ### The diagonal case `p₀ = q₀ = 1` -/

/-- **Marcinkiewicz interpolation between weak type `(1, 1)` and `L^∞`.** Let `T` be a subadditive
operator of weak type `(1, 1)` with constant `A`, `s * ν {T g > s} ≤ A * ∫⁻ ‖g‖ ∂μ`, and bounded on
`L^∞`, `T g ≤ b ‖g‖_∞`. Then `T` is of strong type `(p, p)` for every `1 < p < ∞`:

`∫⁻ (T v) ^ p ∂ν ≤ p c ^ (1 - p) / (p - 1) · d⁻¹ A · ∫⁻ ‖v‖ ^ p ∂μ`,

for any splitting parameters `c, d > 0` with `b c + d ≤ 1`. This is the case `p₀ = q₀ = 1` of
`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_eLpNormEssSup` with `e = b c`; its
distributional form is `TauCeti.lintegral_rpow_le_of_mul_meas_ofReal_lt_le`. -/
theorem lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup [MeasurableSpace G]
    [OpensMeasurableSpace G] {A : ℝ≥0∞}
    (hv : AEMeasurable v μ) (hTv : AEMeasurable (T v) ν) (hp : 1 < p)
    (hc : 0 < c) (hd : 0 < d) (hbcd : b * c + d ≤ 1)
    (hadd : ∀ (g h : α → G), AEMeasurable g μ → AEMeasurable h μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak : ∀ (g : α → G), AEMeasurable g μ → ∀ s : ℝ≥0∞,
      s * ν {y | s < T g y} ≤ A * ∫⁻ x, ‖g x‖ₑ ∂μ)
    (hinfty : ∀ (g : α → G), AEMeasurable g μ → T g ≤ᵐ[ν]
      fun _ => ENNReal.ofReal b * eLpNormEssSup g μ) :
    ∫⁻ y, T v y ^ p ∂ν ≤
      ENNReal.ofReal (p * c ^ (1 - p) / (p - 1)) * (ENNReal.ofReal d⁻¹ * A) *
        ∫⁻ x, ‖v x‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := one_pos.trans hp
  rcases le_or_gt b 0 with hb | hb
  · -- With `b ≤ 0` the operator vanishes almost everywhere.
    rw [lintegral_rpow_eq_zero_of_ae_le_ofReal_mul_of_nonpos hp0 hb (hinfty v hv)]
    exact zero_le
  -- Interpolate at `θ = 1 - 1 / p` with the splitting parameter `e = b c`.
  have h := lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_eLpNormEssSup (p := p) (q := p)
    (θ := 1 - p⁻¹) (e := b * c) (P := fun g => AEMeasurable g μ) hv.eNorm hTv one_pos
    le_rfl (sub_pos.2 (inv_lt_one_of_one_lt₀ hp))
    (sub_lt_self _ (inv_pos.2 hp0)) (by ring) (by ring) hd (mul_pos hb hc)
    (by linarith) (fun S hS => hv.indicator₀ hS) hadd
    (fun g hg r => by simpa only [ENNReal.rpow_one, div_one] using hweak g hg r)
    hinfty
  have hbc : (b / (b * c)) ^ (p - 1) = c ^ (1 - p) := by
    rw [div_mul_cancel_left₀ hb.ne', Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, neg_sub]
  refine h.trans_eq ?_
  rw [hbc, Real.rpow_neg_one, div_self hp0.ne', ENNReal.rpow_one, mul_div_right_comm,
    ENNReal.ofReal_mul (div_pos hp0 (sub_pos.2 hp)).le]
  ring

end TauCeti
