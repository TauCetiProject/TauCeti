/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz
public import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.SMulMeasure
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint

/-!
# Marcinkiewicz interpolation for operators on `L^{p₀} ∩ L^{p₁}`

Let `T` be a subadditive operator defined on `L^{p₀}(μ) ∩ L^{p₁}(μ)`, of **weak types**
`(p₀, q₀)` and `(p₁, q₁)`:

`‖T g‖_{q₀, ∞} ≤ M₀ ‖g‖_{p₀}` and `‖T g‖_{q₁, ∞} ≤ M₁ ‖g‖_{p₁}` for `g ∈ L^{p₀} ∩ L^{p₁}`,

where `0 < pᵢ ≤ qᵢ ≤ ∞`, `p₀ ≠ p₁` and `q₀ ≠ q₁`. For `0 < θ < 1` let
`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`. Then

`‖T g‖_q ≤ K M₀ ^ (1 - θ) M₁ ^ θ ‖g‖_p` for `g ∈ L^{p₀} ∩ L^{p₁}`

with a constant `K` that depends only on `q₀`, `q₁` and `q`
(`TauCeti.eLpNorm_le_marcinkiewiczConst_mul_of_eLorentzNorm_top_le`). At an infinite target
exponent the weak norm `‖·‖_{∞, ∞}` is the `L^∞` norm, so one statement covers finite and infinite
endpoints. The constant `TauCeti.marcinkiewiczConst` blows up as `q` approaches a finite endpoint
`qᵢ`: an operator of weak type `(pᵢ, qᵢ)` need not be of strong type `(pᵢ, qᵢ)`.

If `T` is linear, with values in almost everywhere classes of functions into a Banach space, and
`p, q ≥ 1`, then `T` extends uniquely to a bounded operator `Lᵖ(μ) → L^q(ν)` of norm at most
`K M₀ ^ (1 - θ) M₁ ^ θ` (`LinearMap.exists_continuousLinearMap_of_eLorentzNorm_top_le`): the
exponent `p` is finite because `p₀ ≠ p₁`, so the simple functions in `Lᵖ`, which lie in every
Lebesgue space, are dense.

## The argument

For `M₀ = M₁ = 1` the bound is one of the three off-diagonal theorems of
`TauCeti.MeasureTheory.Integral.Marcinkiewicz.OffDiagonal` and
`TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint`. These apply to an operator on any
class of functions containing the truncations of the given one, and `L^{p₀} ∩ L^{p₁}` is such a
class. For general positive `M₀` and `M₁`, replace `T` by `λ T` and `μ` by `κ μ`. This multiplies
`Mᵢ` by `λ κ ^ (-1 / pᵢ)`, and since `p₀ ≠ p₁` both products are `1` for a suitable choice of `κ`
and `λ`. As `1 / p` is the interpolated exponent, undoing the scaling produces the geometric mean
`M₀ ^ (1 - θ) M₁ ^ θ`. Vanishing `Mᵢ` are limits of positive ones.

## Main declarations

* `TauCeti.marcinkiewiczConst`: the constant `K`.
* `TauCeti.eLpNorm_le_marcinkiewiczConst_mul_of_eLorentzNorm_top_le`: the interpolation theorem for
  subadditive operators on `L^{p₀} ∩ L^{p₁}`.
* `LinearMap.eLpNorm_le_marcinkiewiczConst_mul_of_eLorentzNorm_top_le`: the same bound for linear
  operators.
* `LinearMap.exists_continuousLinearMap_of_eLorentzNorm_top_le`: the bounded extension of a linear
  operator on `L^{p₀} ∩ L^{p₁}` to `Lᵖ`.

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

/-- An endpoint exponent `0` makes the interpolated exponent `0` or the other endpoint. -/
private theorem eq_zero_or_eq_of_inv_eq {p₁ p : ℝ≥0∞} {θ : ℝ} (hθ : θ ≤ 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * (0 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    p = 0 ∨ p = p₁ := by
  rcases hθ.lt_or_eq with hθ | rfl
  · rw [ENNReal.inv_zero, ENNReal.mul_top (by simpa using hθ), top_add, ENNReal.inv_eq_top] at hp
    exact .inl hp
  · exact .inr (by simpa using hp)

/-- A function in `L^{p₀} ∩ L^{p₁}` lies in `Lᵖ` at the interpolated exponent `p`. -/
private theorem memLp_of_inv_eq {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {v : α → ε}
    {p₀ p₁ p : ℝ≥0∞} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hv₀ : MemLp v p₀ μ)
    (hv₁ : MemLp v p₁ μ) : MemLp v p μ := by
  rcases eq_or_ne p₀ 0 with rfl | hp₀
  · rcases eq_zero_or_eq_of_inv_eq hθ.2 hp with rfl | rfl <;> assumption
  rcases eq_or_ne p₁ 0 with rfl | hp₁
  · rcases eq_zero_or_eq_of_inv_eq (p := p) (p₁ := p₀) (θ := 1 - θ) (by linarith [hθ.1])
      (by rw [sub_sub_cancel, hp, add_comm]) with rfl | rfl <;> assumption
  rcases mem_uIcc.1 (mem_uIcc_of_inv_eq hθ hp) with h | h
  · exact hv₀.of_le_of_le hv₁ hp₀ h.1 h.2
  · exact hv₁.of_le_of_le hv₀ hp₁ h.1 h.2

section Sublinear

variable [TopologicalSpace E] [ESeminormedAddMonoid E] {T : (α → E) → β → ℝ≥0∞} {g v : α → E}
  {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} {θ : ℝ}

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

/-- An operator with a finite weak-type bound at `v` has an a.e. strongly measurable image. -/
private theorem aestronglyMeasurable_of_eLorentzNorm_top_le {u : β → ℝ≥0∞} {M : ℝ≥0}
    (hv : MemLp v p μ) (h : eLorentzNorm u q ∞ ν ≤ M * eLpNorm v p μ) :
    AEStronglyMeasurable u ν :=
  aestronglyMeasurable_of_eLorentzNorm_ne_top
    (h.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hv.eLpNorm_lt_top)).ne

/-- `(1 / 2) ^ (-a) = 2 ^ a`, the constants of the splitting parameters `1 / 2`. -/
private theorem one_half_rpow_neg (a : ℝ) : (1 / 2 : ℝ) ^ (-a) = 2 ^ a := by
  rw [one_div, Real.rpow_neg_eq_inv_rpow, inv_inv]

/-- Interpolation on `L^{p₀} ∩ L^{p₁}` with weak-type constants `1` and splitting parameters
`1 / 2`, when `q₀` is finite and `q₁ = ∞`, so that the second bound is an `L^∞` bound. -/
private theorem lintegral_rpow_le_of_eLorentzNorm_top_top_le (hp₀ : p₀ ≠ 0) (hp₀t : p₀ ≠ ∞)
    (hp₁ : p₁ ≠ 0) (hpp : p₀ ≠ p₁) (hPQ₀ : p₀.toReal ≤ q₀.toReal) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p.toReal⁻¹ = (1 - θ) / p₀.toReal + θ / p₁.toReal)
    (hq : q.toReal⁻¹ = (1 - θ) / q₀.toReal)
    (hadd : ∀ g h : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ → MemLp h p₀ μ ∧ MemLp h p₁ μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (hw₀ : ∀ g : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ → ∀ r : ℝ≥0∞,
      r ^ q₀.toReal * ν {y | r < T g y} ≤
        1 * (∫⁻ x, ‖g x‖ₑ ^ p₀.toReal ∂μ) ^ (q₀.toReal / p₀.toReal))
    (h₁ : ∀ g : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ →
      eLorentzNorm (T g) ∞ ∞ ν ≤ eLpNorm g p₁ μ)
    (hv : MemLp v p₀ μ ∧ MemLp v p₁ μ) (hTv : AEMeasurable (T v) ν) :
    ∫⁻ y, T v y ^ q.toReal ∂ν ≤
      ENNReal.ofReal (2 ^ q.toReal * (q.toReal / |q.toReal - q₀.toReal|)) *
        (∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ) ^ (q.toReal / p.toReal) := by
  have hP₀ := ENNReal.toReal_pos hp₀ hp₀t
  have hvm := hv.1.aestronglyMeasurable.eNorm
  have hS (S : Set α) (hS : NullMeasurableSet S μ) :
      MemLp (S.indicator v) p₀ μ ∧ MemLp (S.indicator v) p₁ μ :=
    ⟨hv.1.indicator hS, hv.2.indicator hS⟩
  have hle (g : α → E) (hg : MemLp g p₀ μ ∧ MemLp g p₁ μ) :
      T g ≤ᵐ[ν] fun _ => ENNReal.ofReal 1 * eLpNorm g p₁ μ := by
    have hTg : AEStronglyMeasurable (T g) ν :=
      aestronglyMeasurable_of_eLorentzNorm_top_le (M := 1) (q := ∞) hg.2
        (by simpa only [ENNReal.coe_one, one_mul] using h₁ g hg)
    have h := h₁ g hg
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
      hθ.1 hθ.2 hp hq (by norm_num) (by norm_num) (by norm_num) hS hadd hw₀ fun g hg => ?_
    simpa only [eLpNorm_exponent_top hg.2.aestronglyMeasurable] using hle g hg
  · refine lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_lintegral_rpow hvm hTv
      (fun h => hpp ((ENNReal.toReal_eq_toReal_iff' hp₀t hp₁t).1 h)) hP₀
      (ENNReal.toReal_pos hp₁ hp₁t) hPQ₀ hθ.1 hθ.2 hp hq (by norm_num) (by norm_num)
      (by norm_num) hS hadd hw₀ fun g hg => ?_
    simpa only [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₁ hp₁t hg.2.aestronglyMeasurable]
      using hle g hg

/-- Interpolation on `L^{p₀} ∩ L^{p₁}` with weak-type constants `1` and splitting parameters
`1 / 2`, when `q₀` is finite: the three off-diagonal theorems, in one statement. -/
private theorem lintegral_rpow_le_of_eLorentzNorm_top_le (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁) (hqq : q₀ ≠ q₁) (hq₀ : q₀ ≠ ∞)
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p.toReal⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹)
    (hq : q.toReal⁻¹ = (1 - θ) * q₀.toReal⁻¹ + θ * q₁.toReal⁻¹)
    (hadd : ∀ g h : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ → MemLp h p₀ μ ∧ MemLp h p₁ μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (h₀ : ∀ g : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ →
      eLorentzNorm (T g) q₀ ∞ ν ≤ eLpNorm g p₀ μ)
    (h₁ : ∀ g : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ →
      eLorentzNorm (T g) q₁ ∞ ν ≤ eLpNorm g p₁ μ)
    (hv : MemLp v p₀ μ ∧ MemLp v p₁ μ) (hTv : AEMeasurable (T v) ν) :
    ∫⁻ y, T v y ^ q.toReal ∂ν ≤
      ENNReal.ofReal (if q₁ = ∞ then 2 ^ q.toReal * (q.toReal / |q.toReal - q₀.toReal|) else
        q.toReal / |q.toReal - q₀.toReal| * 2 ^ q₀.toReal +
          q.toReal / |q.toReal - q₁.toReal| * 2 ^ q₁.toReal) *
        (∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ) ^ (q.toReal / p.toReal) := by
  have hq₀0 : q₀ ≠ 0 := (hp₀.bot_lt.trans_le hpq₀).ne'
  have hp₀t : p₀ ≠ ∞ := ne_top_of_le_ne_top hq₀ hpq₀
  have hP₀ := ENNReal.toReal_pos hp₀ hp₀t
  have hPQ₀ := ENNReal.toReal_mono hq₀ hpq₀
  have hvm := hv.1.aestronglyMeasurable.eNorm
  have hS (S : Set α) (hS : NullMeasurableSet S μ) :
      MemLp (S.indicator v) p₀ μ ∧ MemLp (S.indicator v) p₁ μ :=
    ⟨hv.1.indicator hS, hv.2.indicator hS⟩
  have hw₀ (g : α → E) (hg : MemLp g p₀ μ ∧ MemLp g p₁ μ) :=
    rpow_mul_meas_lt_le hg.1.aestronglyMeasurable hp₀ hp₀t hq₀0 hq₀ (h₀ g hg)
  rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hp hq
  split_ifs with hq₁
  · -- The second target exponent is infinite, and the second weak-type bound is an `L^∞` bound.
    subst hq₁
    exact lintegral_rpow_le_of_eLorentzNorm_top_top_le hp₀ hp₀t hp₁ hpp hPQ₀ hθ hp
      (by simpa using hq) hadd hw₀ h₁ hv hTv
  · -- Both target exponents are finite.
    have hp₁t : p₁ ≠ ∞ := ne_top_of_le_ne_top hq₁ hpq₁
    have hw₁ (g : α → E) (hg : MemLp g p₀ μ ∧ MemLp g p₁ μ) :=
      rpow_mul_meas_lt_le hg.2.aestronglyMeasurable hp₁ hp₁t
        (hp₁.bot_lt.trans_le hpq₁).ne' hq₁ (h₁ g hg)
    refine (lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow (d := 1 / 2) (e := 1 / 2) hvm hTv
      (fun h => hpp ((ENNReal.toReal_eq_toReal_iff' hp₀t hp₁t).1 h)) hP₀
      (ENNReal.toReal_pos hp₁ hp₁t) hPQ₀ (ENNReal.toReal_mono hq₁ hpq₁)
      (fun h => hqq ((ENNReal.toReal_eq_toReal_iff' hq₀ hq₁).1 h)) hθ.1 hθ.2 hp hq (by norm_num)
      (by norm_num) (by norm_num) hS hadd hw₀ hw₁).trans_eq ?_
    rw [one_half_rpow_neg, one_half_rpow_neg, one_mul, one_mul,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Interpolation on `L^{p₀} ∩ L^{p₁}` with weak-type constants `1`, when `q₀` is finite. -/
private theorem eLpNorm_le_of_eLorentzNorm_top_le_of_ne_top (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁) (hqq : q₀ ≠ q₁) (hq₀ : q₀ ≠ ∞)
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hadd : ∀ g h : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ → MemLp h p₀ μ ∧ MemLp h p₁ μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (h₀ : ∀ g : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ →
      eLorentzNorm (T g) q₀ ∞ ν ≤ eLpNorm g p₀ μ)
    (h₁ : ∀ g : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ →
      eLorentzNorm (T g) q₁ ∞ ν ≤ eLpNorm g p₁ μ)
    (hv : MemLp v p₀ μ ∧ MemLp v p₁ μ) :
    eLpNorm (T v) q ν ≤ marcinkiewiczConst q₀ q₁ q * eLpNorm v p μ := by
  have hq₀0 : q₀ ≠ 0 := (hp₀.bot_lt.trans_le hpq₀).ne'
  have hq₁0 : q₁ ≠ 0 := (hp₁.bot_lt.trans_le hpq₁).ne'
  have hθ' := Ioo_subset_Icc_self hθ
  have hQ := toReal_pos_of_inv_eq hq₀0 hq₁0 hq₀ hθ hq
  obtain ⟨hp0, hpt⟩ := ENNReal.toReal_pos_iff.1
    (toReal_pos_of_inv_eq hp₀ hp₁ (ne_top_of_le_ne_top hq₀ hpq₀) hθ hp)
  obtain ⟨hq0, hqt⟩ := ENNReal.toReal_pos_iff.1 hQ
  have hTv : AEStronglyMeasurable (T v) ν :=
    aestronglyMeasurable_of_eLorentzNorm_top_le (M := 1) hv.1 (by simpa using h₀ v hv)
  refine eLpNorm_le_marcinkiewiczConst_mul hTv hv.1.aestronglyMeasurable hp0.ne' hpt.ne hq0.ne'
    hqt.ne ?_ (lintegral_rpow_le_of_eLorentzNorm_top_le hp₀ hp₁ hpq₀ hpq₁ hpp hqq hq₀ hθ
      (inv_toReal_eq_of_inv_eq hp₀ hp₁ hθ' hp) (inv_toReal_eq_of_inv_eq hq₀0 hq₁0 hθ' hq) hadd h₀
      h₁ hv hTv.aemeasurable)
  split_ifs
  · gcongr
    refine le_add_of_le_of_nonneg (le_mul_of_one_le_right (by positivity) ?_) (by positivity)
    exact Real.one_le_rpow one_le_two (abs_nonneg _)
  · rw [mul_add]
    exact add_le_add (div_mul_two_rpow_le hQ) (div_mul_two_rpow_le hQ)

/-- Interpolation on `L^{p₀} ∩ L^{p₁}` with weak-type constants `1`. -/
private theorem eLpNorm_le_of_eLorentzNorm_top_le (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁) (hqq : q₀ ≠ q₁) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hadd : ∀ g h : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ → MemLp h p₀ μ ∧ MemLp h p₁ μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (h₀ : ∀ g : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ →
      eLorentzNorm (T g) q₀ ∞ ν ≤ eLpNorm g p₀ μ)
    (h₁ : ∀ g : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ →
      eLorentzNorm (T g) q₁ ∞ ν ≤ eLpNorm g p₁ μ)
    (hv : MemLp v p₀ μ ∧ MemLp v p₁ μ) :
    eLpNorm (T v) q ν ≤ marcinkiewiczConst q₀ q₁ q * eLpNorm v p μ := by
  by_cases hq₀ : q₀ = ∞
  · -- Exchange the endpoints.
    rw [marcinkiewiczConst_comm]
    exact eLpNorm_le_of_eLorentzNorm_top_le_of_ne_top hp₁ hp₀ hpq₁ hpq₀ hpp.symm hqq.symm
      (fun h => hqq (hq₀.trans h.symm)) (θ := 1 - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      (by rw [hp, sub_sub_cancel, add_comm]) (by rw [hq, sub_sub_cancel, add_comm])
      (fun g h hg hh => hadd g h hg.symm hh.symm) (fun g hg => h₁ g hg.symm)
      (fun g hg => h₀ g hg.symm) hv.symm
  · exact eLpNorm_le_of_eLorentzNorm_top_le_of_ne_top hp₀ hp₁ hpq₀ hpq₁ hpp hqq hq₀ hθ hp hq hadd
      h₀ h₁ hv

/-- The off-diagonal Marcinkiewicz theorem on `L^{p₀} ∩ L^{p₁}` for positive weak-type constants,
by scaling the operator and the source measure. -/
private theorem eLpNorm_le_marcinkiewiczConst_mul_of_ne_zero (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁) (hqq : q₀ ≠ q₁) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (hM₀ : M₀ ≠ 0) (hM₁ : M₁ ≠ 0)
    (hadd : ∀ g h : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ → MemLp h p₀ μ ∧ MemLp h p₁ μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (h₀ : ∀ g : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ →
      eLorentzNorm (T g) q₀ ∞ ν ≤ M₀ * eLpNorm g p₀ μ)
    (h₁ : ∀ g : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ →
      eLorentzNorm (T g) q₁ ∞ ν ≤ M₁ * eLpNorm g p₁ μ)
    (hv : MemLp v p₀ μ ∧ MemLp v p₁ μ) :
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
  -- Membership in the intersection does not see the scaling of `μ`.
  have hmem {r : ℝ≥0∞} {g : α → E} : MemLp g r (κ • μ) → MemLp g r μ :=
    (memLp_smul_measure_nnreal_iff hκ).1
  have hTm (g : α → E) (hg : MemLp g p₀ μ ∧ MemLp g p₁ μ) : AEStronglyMeasurable (T g) ν :=
    aestronglyMeasurable_of_eLorentzNorm_top_le hg.1 (h₀ g hg)
  -- The scaled weak-type bounds have constant `1`.
  have hbound {r s : ℝ≥0∞} {M : ℝ≥0} (hκr : κ ^ r.toReal⁻¹ = l * M) {g : α → E}
      (hg : MemLp g p₀ μ ∧ MemLp g p₁ μ)
      (h : eLorentzNorm (T g) s ∞ ν ≤ M * eLpNorm g r μ) :
      eLorentzNorm (fun y => (l : ℝ≥0∞) * T g y) s ∞ ν ≤ eLpNorm g r (κ • μ) := by
    rw [eLorentzNorm_const_mul_ennreal _ (hTm g hg), eLpNorm_smul_measure_of_ne_zero' hκ, hκr,
      ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
    gcongr
  have key := eLpNorm_le_of_eLorentzNorm_top_le (μ := κ • μ) (ν := ν)
    (T := fun g y => (l : ℝ≥0∞) * T g y) hp₀ hp₁ hpq₀ hpq₁ hpp hqq hθ hp hq
    (fun g h hg hh => (hadd g h (hg.imp hmem hmem) (hh.imp hmem hmem)).mono fun y hy => by
      simpa only [Pi.add_apply, mul_add] using mul_le_mul_right hy (l : ℝ≥0∞))
    (fun g hg => hbound hκ₀ (hg.imp hmem hmem) (h₀ g (hg.imp hmem hmem)))
    (fun g hg => hbound hκ₁ (hg.imp hmem hmem) (h₁ g (hg.imp hmem hmem)))
    ⟨hv.1.smul_measure_nnreal, hv.2.smul_measure_nnreal⟩
  -- Undo the scaling: `κ ^ (1 / p) = l M₀ ^ (1 - θ) M₁ ^ θ`.
  have hκp : κ ^ p.toReal⁻¹ = l * (M₀ ^ (1 - θ) * M₁ ^ θ) := by
    have hl1 : l ^ (1 - θ) * l ^ θ = l := by
      rw [← NNReal.rpow_add hl, sub_add_cancel, NNReal.rpow_one]
    rw [inv_toReal_eq_of_inv_eq hp₀ hp₁ (Ioo_subset_Icc_self hθ) hp, NNReal.rpow_add hκ,
      mul_comm (1 - θ), mul_comm θ, NNReal.rpow_mul, NNReal.rpow_mul, hκ₀, hκ₁, NNReal.mul_rpow,
      NNReal.mul_rpow, mul_mul_mul_comm, hl1]
  rw [eLpNorm_const_mul_ennreal (hTm v hv), eLpNorm_smul_measure_of_ne_zero' hκ, hκp,
    ENNReal.smul_def, smul_eq_mul] at key
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.2 hl) ENNReal.coe_ne_top).1
    (key.trans_eq ?_)
  push_cast
  ring

/-- **The off-diagonal Marcinkiewicz interpolation theorem on `L^{p₀} ∩ L^{p₁}`.** Let `T` be an
operator, with values in `[0, ∞]`-valued functions, that is subadditive on `L^{p₀} ∩ L^{p₁}` and
there of weak types `(p₀, q₀)` and `(p₁, q₁)`:

`‖T g‖_{q₀, ∞} ≤ M₀ ‖g‖_{p₀}` and `‖T g‖_{q₁, ∞} ≤ M₁ ‖g‖_{p₁}`,

where `0 < pᵢ ≤ qᵢ ≤ ∞`, `p₀ ≠ p₁` and `q₀ ≠ q₁`. For `0 < θ < 1`,
`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`, every
`v ∈ L^{p₀} ∩ L^{p₁}` satisfies

`‖T v‖_q ≤ K M₀ ^ (1 - θ) M₁ ^ θ ‖v‖_p`, `K = TauCeti.marcinkiewiczConst q₀ q₁ q`.

The values of `T` outside `L^{p₀} ∩ L^{p₁}` play no role. -/
theorem eLpNorm_le_marcinkiewiczConst_mul_of_eLorentzNorm_top_le (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁) (hqq : q₀ ≠ q₁) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (hadd : ∀ g h : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ → MemLp h p₀ μ ∧ MemLp h p₁ μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (h₀ : ∀ g : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ →
      eLorentzNorm (T g) q₀ ∞ ν ≤ M₀ * eLpNorm g p₀ μ)
    (h₁ : ∀ g : α → E, MemLp g p₀ μ ∧ MemLp g p₁ μ →
      eLorentzNorm (T g) q₁ ∞ ν ≤ M₁ * eLpNorm g p₁ μ)
    (hv : MemLp v p₀ μ ∧ MemLp v p₁ μ) :
    eLpNorm (T v) q ν ≤
      ↑(marcinkiewiczConst q₀ q₁ q * M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm v p μ := by
  -- Replace `Mᵢ` by `Mᵢ + ε` and let `ε → 0`.
  have hlim : Tendsto (fun ε : ℝ≥0 =>
      ↑(marcinkiewiczConst q₀ q₁ q * (M₀ + ε) ^ (1 - θ) * (M₁ + ε) ^ θ) * eLpNorm v p μ) (𝓝[>] 0)
      (𝓝 (↑(marcinkiewiczConst q₀ q₁ q * M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm v p μ)) := by
    have hvp : eLpNorm v p μ ≠ ∞ :=
      (memLp_of_inv_eq (Ioo_subset_Icc_self hθ) hp hv.1 hv.2).eLpNorm_ne_top
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.2 ?_) (Or.inr hvp)
    have hM (M : ℝ≥0) {t : ℝ} (ht : 0 < t) :
        Tendsto (fun ε : ℝ≥0 => (M + ε) ^ t) (𝓝[>] 0) (𝓝 (M ^ t)) := by
      have h : Tendsto (fun ε : ℝ≥0 => M + ε) (𝓝[>] 0) (𝓝 (M + 0)) :=
        tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
      rw [add_zero] at h
      exact h.nnrpow tendsto_const_nhds (Or.inr ht)
    exact (tendsto_const_nhds.mul (hM M₀ (sub_pos.2 hθ.2))).mul (hM M₁ hθ.1)
  refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  have hε : ε ≠ 0 := (mem_Ioi.1 hε).ne'
  exact eLpNorm_le_marcinkiewiczConst_mul_of_ne_zero hp₀ hp₁ hpq₀ hpq₁ hpp hqq hθ hp hq
    (by simp [hε]) (by simp [hε]) hadd
    (fun g hg => (h₀ g hg).trans (by gcongr; exact le_self_add))
    (fun g hg => (h₁ g hg).trans (by gcongr; exact le_self_add)) hv

end Sublinear

end TauCeti

namespace LinearMap

open TauCeti

variable {α β 𝕜 E F : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} {θ : ℝ}

/-- **The off-diagonal Marcinkiewicz bound for a linear operator** `T` on
`L^{p₀}(μ; E) ∩ L^{p₁}(μ; E)` with values in almost everywhere classes of functions. If `T` is of
weak types `(p₀, q₀)` and `(p₁, q₁)` with constants `M₀` and `M₁`, then
`‖T f‖_q ≤ K M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p` at the interpolated exponents, with
`K = TauCeti.marcinkiewiczConst q₀ q₁ q`. This is
`TauCeti.eLpNorm_le_marcinkiewiczConst_mul_of_eLorentzNorm_top_le` for the subadditive operator
`f ↦ ‖T f‖`; no lower bound on the exponents beyond `pᵢ > 0` is needed. -/
theorem eLpNorm_le_marcinkiewiczConst_mul_of_eLorentzNorm_top_le
    (T : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁ →ₗ[𝕜] (β →ₘ[ν] F)) (hp₀ : p₀ ≠ 0)
    (hp₁ : p₁ ≠ 0) (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁) (hqq : q₀ ≠ q₁)
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLorentzNorm (T f) q₀ ∞ ν ≤ M₀ * eLpNorm f.val p₀ μ)
    (h₁ : ∀ f, eLorentzNorm (T f) q₁ ∞ ν ≤ M₁ * eLpNorm f.val p₁ μ)
    (f : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁) :
    eLpNorm (T f) q ν ≤
      ↑(marcinkiewiczConst q₀ q₁ q * M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f.val p μ := by
  classical
  -- `j g` is the class of `g ∈ L^{p₀} ∩ L^{p₁}`, and `S g = ‖T (j g)‖`.
  let j (g : α → E) (hg : MemLp g p₀ μ ∧ MemLp g p₁ μ) :
      memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁ :=
    ⟨hg.1.toLp g, mem_memLpSubmodule.2 (hg.2.ae_eq hg.1.coeFn_toLp.symm)⟩
  have hj (g : α → E) (hg) : ((j g hg).val : α → E) =ᵐ[μ] g := hg.1.coeFn_toLp
  let S (g : α → E) (y : β) : ℝ≥0∞ :=
    if hg : MemLp g p₀ μ ∧ MemLp g p₁ μ then ‖T (j g hg) y‖ₑ else 0
  have hS (g : α → E) (hg) : S g = fun y => ‖T (j g hg) y‖ₑ := funext fun y => dite_eq_left hg
  have hweak {r s : ℝ≥0∞} {M : ℝ≥0}
      (h : ∀ f, eLorentzNorm (T f) s ∞ ν ≤ M * eLpNorm f.val r μ) (g : α → E)
      (hg : MemLp g p₀ μ ∧ MemLp g p₁ μ) : eLorentzNorm (S g) s ∞ ν ≤ M * eLpNorm g r μ := by
    rw [hS g hg, eLorentzNorm_eNorm (T _).aestronglyMeasurable, ← eLpNorm_congr_ae (hj g hg)]
    exact h _
  have hf : MemLp f.val p₀ μ ∧ MemLp f.val p₁ μ := ⟨Lp.memLp f.val, memLpSubmodule.memLp f⟩
  have key := TauCeti.eLpNorm_le_marcinkiewiczConst_mul_of_eLorentzNorm_top_le (T := S) (ν := ν)
    hp₀ hp₁ hpq₀ hpq₁ hpp hqq hθ hp hq (fun g h hg hh => ?_) (hweak h₀) (hweak h₁) hf
  · have hjf : j f.val hf = f := Subtype.ext (Lp.ext (hj _ hf))
    rwa [hS _ hf, hjf, eLpNorm_eNorm _ (T f).aestronglyMeasurable] at key
  · have hgh : MemLp (g + h) p₀ μ ∧ MemLp (g + h) p₁ μ := ⟨hg.1.add hh.1, hg.2.add hh.2⟩
    have hjadd : j (g + h) hgh = j g hg + j h hh := Subtype.ext (MemLp.toLp_add hg.1 hh.1)
    rw [hS _ hgh, hS _ hg, hS _ hh, hjadd, map_add]
    filter_upwards [AEEqFun.coeFn_add (T (j g hg)) (T (j h hh))] with y hy
    rw [hy]
    exact eNorm_add_le _ _

/-- **The Marcinkiewicz extension.** Let `T` be a linear operator on `L^{p₀}(μ; E) ∩ L^{p₁}(μ; E)`
with values in almost everywhere classes of functions into a Banach space `F`, of weak types
`(p₀, q₀)` and `(p₁, q₁)` with constants `M₀` and `M₁`, where `0 < pᵢ ≤ qᵢ ≤ ∞`, `p₀ ≠ p₁` and
`q₀ ≠ q₁`. For `0 < θ < 1` let `1 / p = (1 - θ) / p₀ + θ / p₁` and
`1 / q = (1 - θ) / q₀ + θ / q₁`, and suppose `p, q ≥ 1`. Then there is a bounded operator
`S : Lᵖ(μ; E) → L^q(ν; F)` with `‖S‖ ≤ K M₀ ^ (1 - θ) M₁ ^ θ`,
`K = TauCeti.marcinkiewiczConst q₀ q₁ q`, that agrees with `T` on `L^{p₀} ∩ L^{p₁}`, and it is the
only bounded operator that does. -/
theorem exists_continuousLinearMap_of_eLorentzNorm_top_le [CompleteSpace F] [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (T : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁ →ₗ[𝕜] (β →ₘ[ν] F))
    (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hpp : p₀ ≠ p₁)
    (hqq : q₀ ≠ q₁) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLorentzNorm (T f) q₀ ∞ ν ≤ M₀ * eLpNorm f.val p₀ μ)
    (h₁ : ∀ f, eLorentzNorm (T f) q₁ ∞ ν ≤ M₁ * eLpNorm f.val p₁ μ) :
    ∃ S : Lp E p μ →L[𝕜] Lp F q ν,
      ‖S‖ ≤ marcinkiewiczConst q₀ q₁ q * M₀ ^ (1 - θ) * M₁ ^ θ ∧
      (∀ (f : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁) (g : Lp E p μ),
        g =ᵐ[μ] f.val → S g =ᵐ[ν] T f) ∧
      ∀ S' : Lp E p μ →L[𝕜] Lp F q ν,
        (∀ (f : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁) (g : Lp E p μ),
          g =ᵐ[μ] f.val → S' g =ᵐ[ν] T f) → S' = S := by
  have hpt : p ≠ ∞ := fun h =>
    have h' := (eq_top_iff_of_inv_eq hθ hp).1 h
    hpp (h'.1.trans h'.2.symm)
  set C : ℝ≥0 := marcinkiewiczConst q₀ q₁ q * M₀ ^ (1 - θ) * M₁ ^ θ
  let D := memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁
  have hD (f : D) : MemLp f.val p μ :=
    memLp_of_inv_eq (Ioo_subset_Icc_self hθ) hp (Lp.memLp f.val) (memLpSubmodule.memLp f)
  have hT (f : D) : eLpNorm (T f) q ν ≤ C * eLpNorm f.val p μ :=
    T.eLpNorm_le_marcinkiewiczConst_mul_of_eLorentzNorm_top_le hp₀ hp₁ hpq₀ hpq₁ hpp hqq hθ hp hq
      h₀ h₁ f
  have hTq (f : D) : MemLp (T f) q ν :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne').2
      ((hT f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (hD f).eLpNorm_lt_top))
  -- The inclusion of the intersection in `Lᵖ`, and `T` as a map into `L^q`.
  let e : D →ₗ[𝕜] Lp E p μ :=
    { toFun f := ⟨f.val.val, Lp.mem_Lp_iff_memLp.2 (hD f)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let c : D →ₗ[𝕜] Lp F q ν :=
    { toFun f := ⟨T f, Lp.mem_Lp_iff_memLp.2 (hTq f)⟩
      map_add' f g := Subtype.ext (map_add T f g)
      map_smul' a f := Subtype.ext (map_smul T a f) }
  have hnorm (f : D) : ‖c f‖ ≤ C * ‖e f‖ := by
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (hD f).eLpNorm_ne_top) (hT f)
  have hdense : DenseRange e := by
    -- A simple function in `Lᵖ` lies in every Lebesgue space.
    refine (Lp.simpleFunc.denseRange hpt).mono ?_
    rintro _ ⟨g, rfl⟩
    have hg (r : ℝ≥0∞) : MemLp (g : Lp E p μ) r μ := Lp.simpleFunc.memLp_of_ne_top hpt r g
    refine ⟨⟨(hg p₀).toLp _, mem_memLpSubmodule.2 ((hg p₁).ae_eq (hg p₀).coeFn_toLp.symm)⟩, ?_⟩
    exact Lp.ext (hg p₀).coeFn_toLp
  have he {f : D} {g : Lp E p μ} (hg : g =ᵐ[μ] f.val) : g = e f := Lp.ext hg
  refine ⟨c.extendOfNorm e, ?_, fun f g hg => ?_, fun S' hS' => ?_⟩
  · exact_mod_cast LinearMap.opNorm_extendOfNorm_le hdense C.coe_nonneg hnorm
  · rw [he hg, LinearMap.extendOfNorm_eq hdense ⟨C, hnorm⟩]
    rfl
  · exact (LinearMap.extendOfNorm_unique hdense C hnorm S'
      (LinearMap.ext fun f => Lp.ext (hS' f (e f) .rfl))).symm

end LinearMap
