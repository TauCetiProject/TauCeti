/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Algebra.Field.Basic
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic

/-!
# Lattice series and row sums on the upper-half-plane period lattice

This file records the Weierstrass functions `℘(x; ℤ z + ℤ)`, `℘'(x; ℤ z + ℤ)`, `ζ(x; ℤ z + ℤ)`,
and the quasi-periods `η(l; ℤ z + ℤ)` of `UpperHalfPlane.periodPair` in the coordinates of modular
forms:

* as series over integer pairs `y`,
  `℘(x; ℤ z + ℤ) = ∑_y ((x - (y₀ z + y₁))⁻² - (y₀ z + y₁)⁻²)`,
  `℘'(x; ℤ z + ℤ) = ∑_y -2 / (x - (y₀ z + y₁))³`, and
  `ζ(x; ℤ z + ℤ) = ∑_y (1 / (x - (y₀ z + y₁)) + 1 / (y₀ z + y₁) + x / (y₀ z + y₁)²)`;
* under `γ ∈ SL(2, ℤ)` the lattice of `γ z` is `(c z + d)⁻¹ (ℤ z + ℤ)`, giving the modular
  transformation laws `℘(x / (c z + d); ℤ γz + ℤ) = (c z + d)² ℘(x; ℤ z + ℤ)`,
  `ζ(x / (c z + d); ℤ γz + ℤ) = (c z + d) ζ(x; ℤ z + ℤ)`, and
  `η(l / (c z + d); ℤ γz + ℤ) = (c z + d) η(l; ℤ z + ℤ)`;
* summing first along the rows `y₀ = m`,
  `℘(x; ℤ z + ℤ) = ∑_m (P(x - m z) - P(m z))` with `P(w) = ∑_n (w + n)⁻²`
  (`TauCeti.UpperHalfPlane.rowSum`), and `P(w)` decays like `e^(-2π |Im w|)` as `|Im w| → ∞`
  (`TauCeti.UpperHalfPlane.norm_rowSum_le`,
  `TauCeti.UpperHalfPlane.norm_rowSum_le_of_le_abs_im`);
* in exponential form, `P(w) = (2π i)² e / (1 - e)²` and
  `∑_n (w + n)⁻³ = -(2π i)³ e (1 + e) / (2 (1 - e)³)` with `e = e^(2π i w)`, for every `w ∉ ℤ`;
  similarly `℘'(x; ℤ z + ℤ) = ∑_m -2 ∑_n (x - m z + n)⁻³`. Summed along the rows, these
  exponential forms are the series of the Tate coordinates;
* for `ζ`, summing along the rows `y₀ = m` gives a series of cotangents,
  `ζ(x; ℤ z + ℤ) = ∑_m (π cot (π (x - m z)) + π cot (π m z) + x P(m z))` for `x ∉ ℤ z + ℤ`, and
  the lattice series of `ζ` at a division point `(b₀ z + b₁) / M` converges locally uniformly in
  `z`, so these division values are holomorphic on `ℍ`.

These are the inputs that make the values of `℘` at the `N`-division points of `ℤ z + ℤ`
weight-two modular forms of level `Γ(N)`, and supply the inputs for weight one (division values of
`ζ` corrected by quasi-periods).

## Main definitions

* `TauCeti.UpperHalfPlane.rowSum`: a row `∑_n (w + n)⁻²` of the lattice series.

## Main results

* `UpperHalfPlane.hasSum_weierstrassP_periodPair`,
  `UpperHalfPlane.hasSum_derivWeierstrassP_periodPair`,
  `UpperHalfPlane.hasSum_weierstrassZeta_periodPair`: the series of `℘`, `℘'`, and `ζ` over integer
  pairs.
* `UpperHalfPlane.weierstrassP_periodPair_smul`,
  `UpperHalfPlane.weierstrassZeta_periodPair_smul`,
  `UpperHalfPlane.quasiPeriod_periodPair_smul`: the modular transformation laws of `℘`, `ζ`, and the
  quasi-periods.
* `UpperHalfPlane.hasSum_weierstrassP_periodPair_rows`,
  `UpperHalfPlane.hasSum_derivWeierstrassP_periodPair_rows`,
  `UpperHalfPlane.hasSum_weierstrassZeta_periodPair_rows`: the sums along rows.
* `TauCeti.UpperHalfPlane.rowSum_eq_cexp`,
  `TauCeti.UpperHalfPlane.tsum_one_div_add_intCast_pow_three_eq_cexp`: the rows `∑_n (w + n)⁻²`
  and `∑_n (w + n)⁻³` as rational functions of `e^(2π i w)`, for every `w ∉ ℤ`.
* `TauCeti.UpperHalfPlane.norm_rowSum_le`, `TauCeti.UpperHalfPlane.norm_rowSum_le_of_le_abs_im`:
  the exponential decay of the rows.
* `TauCeti.UpperHalfPlane.tendsto_pi_mul_cot_pi_mul_add_pi_mul_I_atImInfty`,
  `TauCeti.UpperHalfPlane.tendsto_pi_mul_cot_pi_mul_sub_pi_mul_I_atImInfty`: cotangents of points
  whose imaginary part grows linearly in `Im z` tend to `∓ π i` at `i∞`.
* `TauCeti.UpperHalfPlane.tendsto_rowSum_atImInfty`: rows whose imaginary part grows linearly in
  `Im z` vanish at `i∞`.
* `TauCeti.UpperHalfPlane.rowSum_zero`: the row at `0` is `2 ζ(2)`.
* `TauCeti.UpperHalfPlane.tendstoLocallyUniformly_weierstrassZeta_periodPair_div`,
  `TauCeti.UpperHalfPlane.mdifferentiable_weierstrassZeta_periodPair_div`: the division values
  `z ↦ ζ((b₀ z + b₁) / M; ℤ z + ℤ)` are locally uniform limits of their partial sums, hence
  holomorphic on `ℍ`.
-/

public section

noncomputable section

open Complex PeriodPair Matrix UpperHalfPlane
open scoped MatrixGroups Real

namespace UpperHalfPlane

/-- A point `x ∉ ℤ z + ℤ` stays off the integers after subtracting an integer multiple of `z`. -/
lemma sub_intCast_mul_mem_integerComplement (z : ℍ) {x : ℂ}
    (hx : x ∉ z.periodPair.lattice) (m : ℤ) : x - m * z ∈ integerComplement := by
  rintro ⟨n, hn⟩
  refine hx ?_
  rw [show x = m * z + n by rw [hn]; ring]
  exact intCast_mul_add_intCast_mem_lattice_periodPair z m n

/-- The integer pairs parametrize the lattice of `z.periodPair` by `y ↦ y₀ z + y₁`. -/
private def latticeEquiv (z : ℍ) : (Fin 2 → ℤ) ≃ z.periodPair.lattice :=
  (finTwoArrowEquiv ℤ).trans z.periodPair.latticeEquivProd.symm.toEquiv

private lemma coe_latticeEquiv (z : ℍ) (y : Fin 2 → ℤ) :
    (latticeEquiv z y : ℂ) = y 0 * z + y 1 := by
  simp [latticeEquiv, latticeEquiv_symm_apply]

/-- **The Weierstrass function of `ℤ z + ℤ` as a series over integer pairs**:
`℘(x; ℤ z + ℤ) = ∑_y ((x - (y₀ z + y₁))⁻² - (y₀ z + y₁)⁻²)`, the series converging absolutely. -/
theorem hasSum_weierstrassP_periodPair (z : ℍ) (x : ℂ) :
    HasSum (fun y : Fin 2 → ℤ ↦ 1 / (x - (y 0 * z + y 1)) ^ 2 - 1 / ((y 0 : ℂ) * z + y 1) ^ 2)
      (℘[z.periodPair] x) := by
  have h := z.periodPair.hasSum_weierstrassP x
  rw [← (latticeEquiv z).hasSum_iff] at h
  simpa only [Function.comp_def, coe_latticeEquiv] using h

/-- **The modular transformation of `℘`.** For `γ ∈ SL(2, ℤ)` the lattice of `γ z` is
`(c z + d)⁻¹ (ℤ z + ℤ)`, so `℘(x / (c z + d); ℤ γz + ℤ) = (c z + d)² ℘(x; ℤ z + ℤ)`. -/
theorem weierstrassP_periodPair_smul (γ : SL(2, ℤ)) (z : ℍ) (x : ℂ) :
    ℘[(γ • z).periodPair] (x / denom γ z) = denom γ z ^ 2 * ℘[z.periodPair] x := by
  have _ := denom_ne_zero γ z
  -- reindex the integer pairs by `y ↦ y γ`
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    Matrix.toLinearEquivRight'OfInv
      (M := ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
      (M' := (γ : Matrix (Fin 2) (Fin 2) ℤ))
      (by simp [Matrix.adjugate_mul]) (by simp [Matrix.mul_adjugate])
  have h := (hasSum_weierstrassP_periodPair z x).mul_left (denom γ z ^ 2)
  rw [← e.toEquiv.hasSum_iff] at h
  refine (hasSum_weierstrassP_periodPair (γ • z) (x / denom γ z)).unique (h.congr_fun fun y ↦ ?_)
  simp only [Function.comp_apply, LinearEquiv.coe_toEquiv, e,
    Matrix.toLinearEquivRight'OfInv_apply, Matrix.toLinearMapRight'_apply,
    intCast_mul_smul_add_intCast γ z y]
  rw [← sub_div, div_pow, div_pow, one_div_div, one_div_div]
  ring

/-- **The Weierstrass `ζ` function of `ℤ z + ℤ` as a series over integer pairs**:
`ζ(x; ℤ z + ℤ) = ∑_y (1 / (x - (y₀ z + y₁)) + 1 / (y₀ z + y₁) + x / (y₀ z + y₁)²)`, the series
converging absolutely. -/
theorem hasSum_weierstrassZeta_periodPair (z : ℍ) (x : ℂ) :
    HasSum (fun y : Fin 2 → ℤ ↦ 1 / (x - (y 0 * z + y 1)) + 1 / ((y 0 : ℂ) * z + y 1) +
      x / ((y 0 : ℂ) * z + y 1) ^ 2) (z.periodPair.weierstrassZeta x) := by
  have h := z.periodPair.hasSum_weierstrassZeta x
  rw [← (latticeEquiv z).hasSum_iff] at h
  simpa only [Function.comp_def, coe_latticeEquiv] using h

/-- **The Weierstrass derivative of `ℤ z + ℤ` as a series over integer pairs**:
`℘'(x; ℤ z + ℤ) = ∑_y -2 / (x - (y₀ z + y₁))³`, the series converging absolutely. -/
theorem hasSum_derivWeierstrassP_periodPair (z : ℍ) (x : ℂ) :
    HasSum (fun y : Fin 2 → ℤ ↦ -2 / (x - (y 0 * z + y 1)) ^ 3) (℘'[z.periodPair] x) := by
  have h := z.periodPair.hasSum_derivWeierstrassP x
  rw [← (latticeEquiv z).hasSum_iff] at h
  simpa only [Function.comp_def, coe_latticeEquiv] using h

/-- **The modular transformation of `ζ`.** For `γ ∈ SL(2, ℤ)` the lattice of `γ z` is
`(c z + d)⁻¹ (ℤ z + ℤ)`, so `ζ(x / (c z + d); ℤ γz + ℤ) = (c z + d) ζ(x; ℤ z + ℤ)`. -/
theorem weierstrassZeta_periodPair_smul (γ : SL(2, ℤ)) (z : ℍ) (x : ℂ) :
    (γ • z).periodPair.weierstrassZeta (x / denom γ z) =
      denom γ z * z.periodPair.weierstrassZeta x := by
  have hD := denom_ne_zero γ z
  -- reindex the integer pairs by `y ↦ y γ`
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    Matrix.toLinearEquivRight'OfInv
      (M := ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
      (M' := (γ : Matrix (Fin 2) (Fin 2) ℤ))
      (by simp [Matrix.adjugate_mul]) (by simp [Matrix.mul_adjugate])
  have h := (hasSum_weierstrassZeta_periodPair z x).mul_left (denom γ z)
  rw [← e.toEquiv.hasSum_iff] at h
  refine (hasSum_weierstrassZeta_periodPair (γ • z) (x / denom γ z)).unique
    (h.congr_fun fun y ↦ ?_)
  simp only [Function.comp_apply, LinearEquiv.coe_toEquiv, e,
    Matrix.toLinearEquivRight'OfInv_apply, Matrix.toLinearMapRight'_apply,
    intCast_mul_smul_add_intCast γ z y]
  rw [← sub_div, one_div_div, one_div_div, div_pow, div_div_div_eq, pow_two (denom γ z),
    ← mul_assoc, mul_comm (denom γ z) (_ ^ 2), mul_div_mul_right _ _ hD]
  ring

/-- **The modular transformation of the quasi-periods.** The quasi-period of the lattice
point `l / (c z + d)` of `ℤ γz + ℤ` is `(c z + d)` times that of `l` in `ℤ z + ℤ`. -/
theorem quasiPeriod_periodPair_smul (γ : SL(2, ℤ)) (z : ℍ) (l : z.periodPair.lattice) :
    (γ • z).periodPair.quasiPeriod
        ⟨l / denom γ z, (div_denom_mem_lattice_periodPair_smul_iff γ z l).mpr l.property⟩ =
      denom γ z * z.periodPair.quasiPeriod l := by
  rw [← weierstrassZeta_coe, ← weierstrassZeta_coe, weierstrassZeta_periodPair_smul]

end UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- A row `P(w) = ∑_n (w + n)⁻²` of the lattice series of `ℤ z + ℤ`: the row `y₀ = m` of
`℘(x; ℤ z + ℤ)` is `P(x - m z) - P(m z)`. -/
def rowSum (w : ℂ) : ℂ := ∑' n : ℤ, 1 / (w + n) ^ 2

lemma rowSum_def (w : ℂ) : rowSum w = ∑' n : ℤ, 1 / (w + n) ^ 2 := (rfl)

/-- The rows `∑_n (w + n)⁻²` of the lattice series are absolutely convergent. -/
lemma summable_one_div_add_intCast_sq (w : ℂ) :
    Summable fun n : ℤ ↦ 1 / (w + n) ^ 2 := by
  simpa [one_div] using EisensteinSeries.linear_right_summable w 1 (k := 2) le_rfl

/-- The row `∑_n (w + n)⁻²` converges to `rowSum w`. -/
lemma hasSum_rowSum (w : ℂ) : HasSum (fun n : ℤ ↦ 1 / (w + n) ^ 2) (rowSum w) := by
  rw [rowSum_def]
  exact (summable_one_div_add_intCast_sq w).hasSum

/-- The rows are even functions. -/
lemma rowSum_neg (w : ℂ) : rowSum (-w) = rowSum w := by
  rw [rowSum_def, rowSum_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg]
  ring

/-- **The rows decay exponentially**: for `w` in the upper half-plane and `q = e^(2π i w)`,
`‖∑_n (w + n)⁻²‖ ≤ 4 π² ‖q‖ / (1 - ‖q‖)²`. -/
theorem norm_rowSum_le (w : ℍ) :
    ‖rowSum w‖ ≤
      4 * π ^ 2 * ‖cexp (2 * π * Complex.I * w)‖ /
        (1 - ‖cexp (2 * π * Complex.I * w)‖) ^ 2 := by
  have H := EisensteinSeries.qExpansion_identity (k := 1) le_rfl w
  simp only [Nat.reduceAdd, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at H
  set q := cexp (2 * π * Complex.I * w)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one w
  have h1 : 1 - ‖q‖ ≤ ‖1 - q‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) q
  have h2 : ‖(-2 * π * Complex.I : ℂ)‖ ^ 2 = 4 * π ^ 2 := by
    simp [abs_of_pos Real.pi_pos]
    ring
  rw [rowSum_def, H, tsum_coe_mul_geometric_of_norm_lt_one hq, norm_mul, norm_div, norm_pow,
    norm_pow, h2, mul_div_assoc]
  gcongr

/-- **The rows decay exponentially away from the real axis**: if `0 < t ≤ |Im w|`, then
`‖∑_n (w + n)⁻²‖ ≤ 4 π² e^(-2π |Im w|) / (1 - e^(-2π t))²`. -/
theorem norm_rowSum_le_of_le_abs_im {w : ℂ} {t : ℝ} (ht : 0 < t) (hw : t ≤ |w.im|) :
    ‖rowSum w‖ ≤ 4 * π ^ 2 / (1 - Real.exp (-2 * π * t)) ^ 2 * Real.exp (-2 * π * |w.im|) := by
  have hθ : Real.exp (-2 * π * t) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  -- reduce to `0 < Im w` by evenness
  wlog hpos : 0 < w.im generalizing w
  · have hne : w.im ≠ 0 := by
      intro h
      rw [h, abs_zero] at hw
      linarith
    have := this (w := -w) (by simpa using hw)
      (by simpa using lt_of_le_of_ne (not_lt.mp hpos) hne)
    rwa [rowSum_neg, Complex.neg_im, abs_neg] at this
  rw [abs_of_pos hpos] at hw ⊢
  have hq : ‖cexp (2 * π * Complex.I * w)‖ = Real.exp (-2 * π * w.im) := by
    rw [Complex.norm_exp]
    congr 1
    simp
  have h := norm_rowSum_le (UpperHalfPlane.mk w hpos)
  simp only [hq] at h
  have hle : Real.exp (-2 * π * w.im) ≤ Real.exp (-2 * π * t) := by
    rw [Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  refine h.trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
  gcongr

/-- The row at `0` is `P(0) = ∑_{n ≠ 0} n⁻² = 2 ζ(2)`, the value at `i∞` of Mathlib's
`EisensteinSeries.G2`. -/
@[simp]
lemma rowSum_zero : rowSum 0 = 2 * riemannZeta 2 := by
  have h := two_mul_riemannZeta_eq_tsum_int_inv_pow_of_even (k := 2) le_rfl even_two
  push_cast at h
  rw [h, rowSum_def]
  exact tsum_congr fun n ↦ by simp

open Filter Topology in
/-- The row series `∑_n (w + n)^(-k)` is continuous along vertical approach to a real point `w`
off the integers: the terms `(w + i ε + n)^(-k)` are dominated by `|w + n|^(-k)`. -/
private theorem tendsto_tsum_one_div_add_intCast_pow {w : ℂ} (hw₀ : w.im = 0)
    (hw : w ∈ integerComplement) {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun ε : ℝ ↦ ∑' n : ℤ, 1 / (w + ε * Complex.I + n) ^ k) (𝓝 0)
      (𝓝 (∑' n : ℤ, 1 / (w + n) ^ k)) := by
  have hsum : Summable fun n : ℤ ↦ ‖1 / (w + n) ^ k‖ := by
    refine summable_norm_iff.mpr ?_
    simpa [one_div] using
      EisensteinSeries.linear_right_summable w 1 (k := k) (by exact_mod_cast hk)
  refine tendsto_tsum_of_dominated_convergence hsum (fun n ↦ ?_)
    (Eventually.of_forall fun ε n ↦ ?_)
  · have hne : w + n ≠ 0 := integerComplement_add_ne_zero hw n
    have : Tendsto (fun ε : ℝ ↦ w + ε * Complex.I + n) (𝓝 0) (𝓝 (w + n)) := by
      have hc : Continuous fun ε : ℝ ↦ w + ε * Complex.I + n := by fun_prop
      simpa using hc.tendsto 0
    simpa using (this.pow k).inv₀ (pow_ne_zero k hne)
  · have hre : ‖w + n‖ ≤ ‖w + ε * Complex.I + n‖ := by
      have h₁ : ‖w + n‖ = |(w + ε * Complex.I + n).re| := by
        rw [show w + n = ((w.re + n : ℝ) : ℂ) from Complex.ext (by simp) (by simp [hw₀]),
          Complex.norm_real, Real.norm_eq_abs]
        simp
      exact h₁ ▸ abs_re_le_norm _
    have hpos : 0 < ‖w + n‖ := norm_pos_iff.mpr (integerComplement_add_ne_zero hw n)
    simp only [one_div, norm_inv, norm_pow]
    gcongr

open Filter Topology in
/-- A closed form `g(e^(2π i w))` for the row series `∑_n (w + n)^(-k)`, proved in the upper
half-plane, extends to every `w ∉ ℤ` when `g(e⁻¹) = (-1)ᵏ g(e)` and `g` is continuous away
from `1`: the lower half-plane follows by `w ↦ -w`, and the real axis by approaching it
vertically. -/
private theorem tsum_one_div_add_intCast_pow_eq {k : ℕ} (hk : 2 ≤ k) {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, 0 < w.im → ∑' n : ℤ, 1 / (w + n) ^ k = g (cexp (2 * π * Complex.I * w)))
    (hinv : ∀ e : ℂ, e ≠ 0 → e ≠ 1 → g e⁻¹ = (-1) ^ k * g e)
    (hcont : ∀ e : ℂ, e ≠ 1 → ContinuousAt g e) {w : ℂ} (hw : w ∈ integerComplement) :
    ∑' n : ℤ, 1 / (w + n) ^ k = g (cexp (2 * π * Complex.I * w)) := by
  have he : cexp (2 * π * Complex.I * w) ≠ 1 := by
    rw [Ne, Complex.exp_eq_one_iff]
    rintro ⟨n, hn⟩
    rw [mul_comm] at hn
    exact hw ⟨n, (mul_right_cancel₀ two_pi_I_ne_zero hn).symm⟩
  rcases lt_trichotomy w.im 0 with h | h | h
  · have hneg : ∑' n : ℤ, 1 / (w + n) ^ k = (-1) ^ k * ∑' n : ℤ, 1 / (-w + n) ^ k := by
      rw [← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]
      refine tsum_congr fun n ↦ ?_
      have h₁ : ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k := by rw [← inv_pow, inv_neg, inv_one]
      simp only [Equiv.neg_apply, Int.cast_neg]
      rw [show w + -(n : ℂ) = (-1) * (-w + n) by ring, mul_pow, one_div, mul_inv, h₁, one_div]
    rw [hneg, hg (-w) (by simpa using h),
      show 2 * π * Complex.I * -w = -(2 * π * Complex.I * w) by ring, Complex.exp_neg,
      hinv _ (Complex.exp_ne_zero _) he, ← mul_assoc, ← mul_pow]
    norm_num
  · have hlim := (tendsto_tsum_one_div_add_intCast_pow h hw hk).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hcexp : Tendsto (fun ε : ℝ ↦ cexp (2 * π * Complex.I * (w + ε * Complex.I))) (𝓝[>] 0)
        (𝓝 (cexp (2 * π * Complex.I * w))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have : Continuous fun ε : ℝ ↦ cexp (2 * π * Complex.I * (w + ε * Complex.I)) := by
        fun_prop
      simpa using this.tendsto 0
    refine tendsto_nhds_unique hlim (((hcont _ he).tendsto.comp hcexp).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Function.comp_apply]
    rw [← hg (w + ε * Complex.I) (by simpa [h] using hε)]
  · exact hg w h

/-- **The rows in exponential form**: for `w ∉ ℤ` and `e = e^(2π i w)`,
`∑_n (w + n)⁻² = (2π i)² e / (1 - e)²`, which is `π² / sin² (π w)`. -/
theorem rowSum_eq_cexp {w : ℂ} (hw : w ∈ integerComplement) :
    rowSum w = (2 * π * Complex.I) ^ 2 *
      (cexp (2 * π * Complex.I * w) / (1 - cexp (2 * π * Complex.I * w)) ^ 2) := by
  rw [rowSum_def]
  refine tsum_one_div_add_intCast_pow_eq le_rfl
    (g := fun e ↦ (2 * π * Complex.I) ^ 2 * (e / (1 - e) ^ 2)) (fun w hw ↦ ?_) (fun e _ _ ↦ ?_)
    (fun e he ↦ ?_) hw
  · have h := EisensteinSeries.qExpansion_identity (k := 1) le_rfl ⟨w, hw⟩
    simp only [Nat.reduceAdd, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h
    rw [h, tsum_coe_mul_geometric_of_norm_lt_one
      (UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨w, hw⟩)]
    ring
  · rw [inv_div_one_sub_inv_sq]
    ring
  · have : (1 - e) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm he))
    fun_prop (disch := exact this)

/-- **The cubic rows in exponential form**: for `w ∉ ℤ` and `e = e^(2π i w)`,
`∑_n (w + n)⁻³ = -(2π i)³ e (1 + e) / (2 (1 - e)³)`. -/
theorem tsum_one_div_add_intCast_pow_three_eq_cexp {w : ℂ} (hw : w ∈ integerComplement) :
    ∑' n : ℤ, 1 / (w + n) ^ 3 = -(2 * π * Complex.I) ^ 3 / 2 *
      (cexp (2 * π * Complex.I * w) * (1 + cexp (2 * π * Complex.I * w)) /
        (1 - cexp (2 * π * Complex.I * w)) ^ 3) := by
  refine tsum_one_div_add_intCast_pow_eq (k := 3) (by norm_num)
    (g := fun e ↦ -(2 * π * Complex.I) ^ 3 / 2 * (e * (1 + e) / (1 - e) ^ 3)) (fun w hw ↦ ?_)
    (fun e he₀ he₁ ↦ ?_) (fun e he ↦ ?_) hw
  · have h := EisensteinSeries.qExpansion_identity (k := 2) one_le_two ⟨w, hw⟩
    simp only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at h
    rw [h, tsum_sq_mul_geometric_of_norm_lt_one
      (UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨w, hw⟩)]
    ring
  · have h₁ : 1 - e ≠ 0 := sub_ne_zero.mpr (Ne.symm he₁)
    field_simp
    ring
  · have : (1 - e) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr (Ne.symm he))
    fun_prop (disch := exact this)

open Filter Topology in
/-- **The rows vanish at `i∞`**: if the imaginary part of `w(z)` grows at least like `c Im z` for
some `c > 0`, then `P(w(z)) → 0` as `Im z → ∞`. -/
theorem tendsto_rowSum_atImInfty {w : ℍ → ℂ} {c : ℝ} (hc : 0 < c)
    (hw : ∀ z, c * z.im ≤ |(w z).im|) :
    Tendsto (fun z ↦ rowSum (w z)) atImInfty (𝓝 0) := by
  have him : Tendsto (fun z : ℍ ↦ z.im) atImInfty atTop := tendsto_comap
  have hexp : Tendsto (fun z : ℍ ↦ 4 * π ^ 2 / (1 - Real.exp (-2 * π * 1)) ^ 2 *
      Real.exp (-(2 * π * c * z.im))) atImInfty (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (him.const_mul_atTop (by positivity : 0 < 2 * π * c))).const_mul
        (4 * π ^ 2 / (1 - Real.exp (-2 * π * 1)) ^ 2)
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [him.eventually_ge_atTop (1 / c)] with z hz
  have hw1 : 1 ≤ |(w z).im| := by
    refine le_trans ?_ (hw z)
    rwa [div_le_iff₀' hc] at hz
  refine (norm_rowSum_le_of_le_abs_im one_pos hw1).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hw z, Real.pi_pos]))
      (div_nonneg (by positivity) (sq_nonneg _)))

open Filter Topology in
/-- **The cotangent tends to `-i` at `i∞`**: if the imaginary part of `w(z)` grows at least like
`c Im z` for some `c > 0`, then `π cot (π w(z)) → -π i` as `Im z → ∞`. -/
theorem tendsto_pi_mul_cot_pi_mul_add_pi_mul_I_atImInfty {w : ℍ → ℂ} {c : ℝ} (hc : 0 < c)
    (hw : ∀ z, c * z.im ≤ (w z).im) :
    Tendsto (fun z ↦ π * cot (π * w z) + π * Complex.I) atImInfty (𝓝 0) := by
  have him : Tendsto (fun z : ℍ ↦ z.im) atImInfty atTop := tendsto_comap
  set K : ℝ := 2 * π / (1 - Real.exp (-2 * π * c))
  have hK : 0 ≤ K := div_nonneg (by positivity)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])))
  have hexp : Tendsto (fun z : ℍ ↦ K * Real.exp (-(2 * π * c * z.im))) atImInfty (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (him.const_mul_atTop (by positivity : 0 < 2 * π * c))).const_mul K
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [him.eventually_ge_atTop 1] with z hz
  refine (norm_pi_mul_cot_pi_mul_add_pi_mul_I_le hc (by nlinarith [hw z])).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK)
  nlinarith [hw z, Real.pi_pos]

open Filter Topology in
/-- **The cotangent tends to `i` at `i∞` in the lower half-plane**: if the imaginary part of
`w(z)` decreases at least like `-c Im z` for some `c > 0`, then `π cot (π w(z)) → π i` as
`Im z → ∞`. -/
theorem tendsto_pi_mul_cot_pi_mul_sub_pi_mul_I_atImInfty {w : ℍ → ℂ} {c : ℝ} (hc : 0 < c)
    (hw : ∀ z, c * z.im ≤ -(w z).im) :
    Tendsto (fun z ↦ π * cot (π * w z) - π * Complex.I) atImInfty (𝓝 0) := by
  have h := (tendsto_pi_mul_cot_pi_mul_add_pi_mul_I_atImInfty (w := fun z ↦ -w z) hc
    (by simpa using hw)).neg
  rw [neg_zero] at h
  refine h.congr fun z ↦ ?_
  simp only [mul_neg, cot_neg]
  ring

end TauCeti.UpperHalfPlane

namespace UpperHalfPlane

open TauCeti.UpperHalfPlane

/-- **The Weierstrass function of `ℤ z + ℤ` summed along rows**:
`℘(x; ℤ z + ℤ) = ∑_m (∑_n (x - m z + n)⁻² - ∑_n (m z + n)⁻²)`. -/
theorem hasSum_weierstrassP_periodPair_rows (z : ℍ) (x : ℂ) :
    HasSum (fun m : ℤ ↦ rowSum (x - m * z) - rowSum (m * z)) (℘[z.periodPair] x) := by
  have h := hasSum_weierstrassP_periodPair z x
  rw [← (finTwoArrowEquiv ℤ).symm.hasSum_iff] at h
  refine h.prod_fiberwise fun m ↦ ?_
  have h₁ : HasSum (fun n : ℤ ↦ 1 / (x - (m * z + n)) ^ 2) (rowSum (x - m * z)) := by
    rw [← rowSum_neg]
    convert hasSum_rowSum (-(x - m * z)) using 2 with n
    ring
  simpa [Function.comp_def] using h₁.sub (hasSum_rowSum ((m : ℂ) * z))

/-- **The derivative of the Weierstrass function of `ℤ z + ℤ` summed along rows**:
`℘'(x; ℤ z + ℤ) = ∑_m -2 ∑_n (x - m z + n)⁻³`. -/
theorem hasSum_derivWeierstrassP_periodPair_rows (z : ℍ) (x : ℂ) :
    HasSum (fun m : ℤ ↦ -2 * ∑' n : ℤ, 1 / (x - m * z + n) ^ 3) (℘'[z.periodPair] x) := by
  have h := hasSum_derivWeierstrassP_periodPair z x
  rw [← (finTwoArrowEquiv ℤ).symm.hasSum_iff] at h
  refine h.prod_fiberwise fun m ↦ ?_
  have hs : Summable fun n : ℤ ↦ 1 / (x - m * z + n) ^ 3 := by
    simpa [one_div] using
      EisensteinSeries.linear_right_summable (x - m * z) 1 (k := 3) (by norm_num)
  have h₁ := hs.hasSum.mul_left (-2)
  rw [← (Equiv.neg ℤ).hasSum_iff] at h₁
  convert h₁ using 1
  ext n
  simp only [Function.comp_apply, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Equiv.neg_apply, Int.cast_neg]
  ring

/-- **The Weierstrass `ζ` function of `ℤ z + ℤ` summed along rows**: for `x ∉ ℤ z + ℤ`,
`ζ(x; ℤ z + ℤ) = ∑_m (π cot (π (x - m z)) + π cot (π m z) + x ∑_n (m z + n)⁻²)`. Each row of the
lattice series is summed by the expansion of the cotangent over `ℤ`; the row `m = 0` is
`π cot (π x) + x ∑_{n ≠ 0} n⁻²`, as `cot 0 = 0`. -/
theorem hasSum_weierstrassZeta_periodPair_rows (z : ℍ) {x : ℂ} (hx : x ∉ z.periodPair.lattice) :
    HasSum (fun m : ℤ ↦ π * cot (π * (x - m * z)) + π * cot (π * (m * z)) + x * rowSum (m * z))
      (z.periodPair.weierstrassZeta x) := by
  have h := hasSum_weierstrassZeta_periodPair z x
  rw [← (finTwoArrowEquiv ℤ).symm.hasSum_iff] at h
  refine h.prod_fiberwise fun m ↦ ?_
  have h₁ : HasSum (fun n : ℤ ↦ 1 / (x - m * z - n) + 1 / (n : ℂ))
      (π * cot (π * (x - m * z))) := by
    exact TauCeti.hasSum_one_div_sub_intCast_add_one_div_intCast
      (sub_intCast_mul_mem_integerComplement z hx m)
  have h₂ : HasSum (fun n : ℤ ↦ 1 / (-((m : ℂ) * z) - n) + 1 / (n : ℂ))
      (π * cot (π * -((m : ℂ) * z))) := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    refine TauCeti.hasSum_one_div_sub_intCast_add_one_div_intCast fun ⟨n, hn⟩ ↦ hm ?_
    have him := congrArg Complex.im hn
    simp only [Complex.intCast_im, Complex.neg_im, Complex.mul_im, Complex.intCast_re,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, add_zero] at him
    exact_mod_cast (mul_eq_zero.mp (neg_eq_zero.mp him.symm)).resolve_right z.im_ne_zero
  convert (h₁.sub h₂).add ((hasSum_rowSum ((m : ℂ) * z)).mul_left x) using 1
  · ext n
    have hneg : -((m : ℂ) * z) - n = -(m * z + n) := by ring
    simp only [Function.comp_apply, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hneg, one_div_neg_eq_neg_one_div]
    ring
  · rw [mul_neg, cot_neg]
    ring

end UpperHalfPlane

namespace TauCeti.UpperHalfPlane

open EisensteinSeries Filter
open scoped Topology Manifold

/-- Subtracting the lattice point `y₀ z + y₁` from the division point `(b₀ z + b₁) / N` and
scaling by `N` gives the point of the integer pair `b - N y`. -/
lemma intCast_sub_nsmul_mul_add_intCast {N : ℕ} [NeZero N] (b y : Fin 2 → ℤ) (z : ℂ) :
    ((b - N • y) 0 : ℂ) * z + (b - N • y) 1 =
      N * (((b 0 : ℂ) * z + b 1) / N - (y 0 * z + y 1)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Int.cast_sub,
    Int.cast_mul, Int.cast_natCast]
  field_simp
  ring

/-- The lattice series of `ζ` at the division point `(b₀ z + b₁) / M` converges locally uniformly
in `z`. -/
theorem tendstoLocallyUniformly_weierstrassZeta_periodPair_div (M : ℕ) (b : Fin 2 → ℤ) :
    TendstoLocallyUniformly
      (fun (s : Finset (Fin 2 → ℤ)) (z : ℍ) ↦ ∑ y ∈ s,
        (1 / (((b 0 : ℂ) * z + b 1) / M - (y 0 * z + y 1)) + 1 / ((y 0 : ℂ) * z + y 1) +
          ((b 0 : ℂ) * z + b 1) / M / ((y 0 : ℂ) * z + y 1) ^ 2))
      (fun z : ℍ ↦ z.periodPair.weierstrassZeta (((b 0 : ℂ) * z + b 1) / M)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, B, hB, HABK⟩ := subset_verticalStrip_of_isCompact hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun z : ℍ ↦ (z : ℂ))
    continuous_coe.continuousOn
  set r₀ := r ⟨⟨A, B⟩, hB⟩
  have hr₀ : 0 < r₀ := r_pos _
  set R : ℝ := ‖(b 0 : ℂ)‖ * |C| + ‖(b 1 : ℂ)‖ + 1
  have hR : 0 < R := by positivity
  have hlim : (fun z : ℍ ↦ z.periodPair.weierstrassZeta (((b 0 : ℂ) * z + b 1) / M)) =
      fun z : ℍ ↦ ∑' y : Fin 2 → ℤ, (1 / (((b 0 : ℂ) * z + b 1) / M - (y 0 * z + y 1)) +
        1 / ((y 0 : ℂ) * z + y 1) + ((b 0 : ℂ) * z + b 1) / M / ((y 0 : ℂ) * z + y 1) ^ 2) :=
    funext fun z ↦ (hasSum_weierstrassZeta_periodPair z _).tsum_eq.symm
  rw [hlim]
  refine tendstoUniformlyOn_tsum_of_cofinite_eventually
    (u := fun y ↦ 2 * R ^ 2 * r₀ ^ (-3 : ℝ) * ‖y‖ ^ (-3 : ℝ))
    ((summable_one_div_norm_rpow (by norm_num)).mul_left _) ?_
  have hev : ∀ᶠ y : Fin 2 → ℤ in cofinite, 2 * R / r₀ ≤ ‖y‖ := by
    rw [← cocompact_eq_cofinite]
    exact tendsto_norm_cocompact_atTop.eventually_ge_atTop _
  filter_upwards [hev] with y hy z hz
  have hy' : 2 * R ≤ r₀ * ‖y‖ := by
    rwa [div_le_iff₀' hr₀] at hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp only [norm_zero, mul_zero] at hy'
    linarith
  have hl : r₀ * ‖y‖ ≤ ‖(y 0 : ℂ) * z + y 1‖ :=
    (mul_le_mul_of_nonneg_right (r_lower_bound_on_verticalStrip z hB (HABK hz))
      (norm_nonneg _)).trans (r_mul_max_le z hy0)
  have hx : ‖((b 0 : ℂ) * z + b 1) / M‖ < R :=
    (Complex.norm_mul_add_div_natCast_le M _ _ ((hC z hz).trans (le_abs_self C))).trans_lt
      (lt_add_one _)
  refine (weierstrassZeta_bound hx (hy'.trans hl)).trans ?_
  rw [mul_assoc (2 * R ^ 2), ← Real.mul_rpow hr₀.le (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hl (by norm_num)) (by positivity)

/-- The partial sums of the lattice series of `ζ` at a division point are holomorphic: in
Eisenstein summands, the terms are `M (b - M y)⁻¹ + y⁻¹ + x y⁻²` with `x = (b₀ z + b₁) / M`. -/
private lemma mdifferentiable_weierstrassZeta_periodPair_div_term (M : ℕ) [NeZero M]
    (b y : Fin 2 → ℤ) :
    MDiff fun z : ℍ ↦ (1 / (((b 0 : ℂ) * z + b 1) / M - (y 0 * z + y 1)) +
      1 / ((y 0 : ℂ) * z + y 1) + ((b 0 : ℂ) * z + b 1) / M / ((y 0 : ℂ) * z + y 1) ^ 2 : ℂ) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hS (k : ℤ) (v : Fin 2 → ℤ) : MDiff (eisSummand k v) :=
    UpperHalfPlane.mdifferentiable_iff.mpr (eisSummand_extension_differentiableOn k v)
  have hx : MDiff fun z : ℍ ↦ ((b 0 : ℂ) * z + b 1) / M :=
    ((mdifferentiable_const.mul mdifferentiable_coe).add mdifferentiable_const).mul
      mdifferentiable_const
  have h : (fun z : ℍ ↦ 1 / (((b 0 : ℂ) * z + b 1) / M - (y 0 * z + y 1)) +
      1 / ((y 0 : ℂ) * z + y 1) + ((b 0 : ℂ) * z + b 1) / M / ((y 0 : ℂ) * z + y 1) ^ 2) =
      fun z ↦ M * eisSummand 1 (b - M • y) z + eisSummand 1 y z +
        ((b 0 : ℂ) * z + b 1) / M * eisSummand 2 y z := by
    ext z
    rw [eisSummand, eisSummand, eisSummand, intCast_sub_nsmul_mul_add_intCast,
      _root_.zpow_neg_one, _root_.zpow_neg_one, _root_.zpow_neg, zpow_ofNat, mul_inv,
      mul_inv_cancel_left₀ hM]
    simp only [div_eq_mul_inv, one_mul]
  rw [h]
  exact ((mdifferentiable_const.mul (hS 1 _)).add (hS 1 y)).add (hx.mul (hS 2 y))

/-- Each division value of `ζ` is holomorphic on `ℍ`. -/
theorem mdifferentiable_weierstrassZeta_periodPair_div (M : ℕ) (b : Fin 2 → ℤ) :
    MDiff fun z : ℍ ↦ z.periodPair.weierstrassZeta (((b 0 : ℂ) * z + b 1) / M) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simpa [PeriodPair.weierstrassZeta_zero] using
      (mdifferentiable_const : MDiff fun _ : ℍ ↦ (0 : ℂ))
  have : NeZero M := ⟨hM⟩
  exact mdifferentiable_of_tendstoLocallyUniformly
    (tendstoLocallyUniformly_weierstrassZeta_periodPair_div M b) (Eventually.of_forall fun s ↦ by
      convert MDifferentiable.sum (t := s)
        fun y _ ↦ mdifferentiable_weierstrassZeta_periodPair_div_term M b y using 1
      ext z
      simp [Finset.sum_apply])

end TauCeti.UpperHalfPlane
