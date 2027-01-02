/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Bornology.BoundedOperation

/-!
# Regularized hypergeometric functions with large lower parameters

For fixed complex `c` and `w`, the regularized function
`₀F₁(; c + n; w) = ∑ₖ wᵏ / (k! Γ(c + n + k))` (`Complex.regularizedHGFun 0 {c + n} w`)
satisfies `Γ(c + n) ₀F₁(; c + n; w) → 1` as the natural number `n` tends to infinity: the lower
parameter eventually has real part at least `1`, the terms after the first are then bounded by
`‖w‖ᵏ / k!` and tend to `0`, and Tannery's theorem applies. No restriction on `c` is needed.
Consequently `₀F₁(; c + n; w)` is eventually nonzero and the ratio
`₀F₁(; c + n + 1; w) / ₀F₁(; c + n; w)` tends to `0`. Through
`J_ν(z) = (z / 2)^ν ₀F₁(; ν + 1; -z² / 4)` this is the behaviour of the Bessel functions for large
order.

For `₁F₂` with lower parameters `a ± μ`, the Gamma-normalized factor at `x` differs
from one by at most `2|x| exp(2|x|/δ)/|μ|²` when `2|a|² ≤ |μ|²` and `μ` stays at distance
at least `δ > 0` from every `±(a + j)`, `j ∈ ℕ`. This combines the two series estimates from
B. Braams, `lean-DLMF`, `DLMF/Struve/Asymptotics/BinomialAndAnger.lean` and
`DLMF/Struve/Asymptotics/AngerWeberExpansions.lean`.

## Main results

* `Complex.norm_Gamma_mul_regularizedHGFun_zero_singleton_le`:
  `|Γ(s) ₀F₁(; s; w)| ≤ e^{|w|}` for `Re s ≥ 1`.
* `Complex.tendsto_Gamma_mul_regularizedHGFun_zero_singleton_add_natCast`:
  `Γ(c + n) ₀F₁(; c + n; w) → 1`.
* `Complex.eventually_regularizedHGFun_zero_singleton_add_natCast_ne_zero`:
  `₀F₁(; c + n; w)` is eventually nonzero.
* `Complex.tendsto_regularizedHGFun_zero_singleton_add_natCast_add_one_div`:
  `₀F₁(; c + n + 1; w) / ₀F₁(; c + n; w) → 0`.

* `Complex.norm_Gamma_mul_Gamma_mul_regularizedHGFun_pair_sub_one_le`: an explicit bound for
  the deviation of `Γ(a + μ) Γ(a - μ) 𝐅₁₂(a + μ, a - μ; x)` from one.
* `Complex.isBigO_Gamma_mul_Gamma_mul_regularizedHGFun_pair_sub_one`: this deviation is
  `O(μ⁻²)` away from the poles.
* `Complex.tendsto_Gamma_mul_Gamma_mul_regularizedHGFun_pair`: convergence to one along
  functions tending to infinity away from the poles.
* `Complex.exists_norm_ascPochhammer_mul_tsum_norm_coeff_le`: for `|z| < ρ < 1` the majorant
  series of `(a)ₖ 𝐅(a + k, b + k; c + k; z)` grows at most like `(ρ - |z|)⁻ᵏ`.

## References

* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §13.3.

The `₀F₁` argument follows `tendsto_Gamma_mul_regularized0F1` of B. Braams, `lean-DLMF`, file
`DLMF/Bessel/LargeOrder.lean` (<https://github.com/bjbraams/lean-DLMF>), there for a real
parameter tending to infinity, and the structure of
`Complex.tendsto_Gamma_mul_regularizedHGFun_singleton_exp`.
-/

public section

open Filter
open scoped Nat Topology

namespace Complex

/-- The lower parameter `c + n` eventually has real part at least `1`. -/
private theorem eventually_one_le_re_add_natCast (c : ℂ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ (c + n).re := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 - c.re))]
    with n hn
  simp only [add_re, natCast_re]
  linarith

/-- The consecutive coefficients of `Γ(s) ₀F₁(; s; ·)`. Where `Γ(s)` is the junk value `0` both
sides vanish. -/
private theorem Gamma_mul_regularizedHGFunCoeff_zero_singleton_succ (s : ℂ) (k : ℕ) :
    Gamma s * regularizedHGFunCoeff 0 {s} (k + 1) =
      Gamma s * regularizedHGFunCoeff 0 {s} k / ((s + k) * (k + 1)) := by
  rcases eq_or_ne (Gamma s) 0 with hG0 | hG0
  · simp [hG0]
  -- Since `s` is not a pole, neither is `s + k`.
  have hG : Gamma (s + k) ≠ 0 := Gamma_ne_zero fun m h => hG0 <|
    (Gamma_eq_zero_iff s).2 ⟨m + k, by push_cast; linear_combination h⟩
  have hsk : s + k ≠ 0 := fun h => hG (by rw [h, Gamma_zero])
  rw [regularizedHGFunCoeff_add_one (a := 0) (b := {s})
    (by simpa [eq_neg_iff_add_eq_zero] using hsk)]
  simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton,
    Multiset.prod_singleton]
  ring

/-- The coefficients of `Γ(s) ₀F₁(; s; ·)` are bounded by `1 / k!` when `Re s ≥ 1`. -/
private theorem norm_Gamma_mul_regularizedHGFunCoeff_zero_singleton_le {s : ℂ} (hs : 1 ≤ s.re)
    (k : ℕ) : ‖Gamma s * regularizedHGFunCoeff 0 {s} k‖ ≤ (k ! : ℝ)⁻¹ := by
  induction k with
  | zero => simp [Gamma_ne_zero_of_re_pos (by linarith : 0 < s.re)]
  | succ k ih =>
    have h1 : 1 ≤ ‖s + k‖ := by
      refine le_trans ?_ (re_le_norm _)
      simp only [add_re, natCast_re]
      linarith [k.cast_nonneg (α := ℝ)]
    have h2 : ‖(k : ℂ) + 1‖ = k + 1 := by exact_mod_cast norm_natCast (k + 1)
    rw [Gamma_mul_regularizedHGFunCoeff_zero_singleton_succ s k]
    rw [norm_div, norm_mul (s + k)]
    rw [h2, Nat.factorial_succ, Nat.cast_mul, mul_inv, Nat.cast_add_one]
    calc _ ≤ ‖Gamma s * regularizedHGFunCoeff 0 {s} k‖ / (1 * ((k : ℝ) + 1)) := by gcongr
      _ ≤ (k ! : ℝ)⁻¹ / (1 * ((k : ℝ) + 1)) := by gcongr
      _ = _ := by ring

/-- For `Re s ≥ 1`, `|Γ(s) ₀F₁(; s; w)| ≤ e^{|w|}`. -/
theorem norm_Gamma_mul_regularizedHGFun_zero_singleton_le {s : ℂ} (hs : 1 ≤ s.re) (w : ℂ) :
    ‖Gamma s * regularizedHGFun 0 {s} w‖ ≤ Real.exp ‖w‖ := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp ‖w‖
  rw [← Real.exp_eq_exp_ℝ] at hexp
  refine ((hasSum_regularizedHGFun (a := 0) (b := {s}) (by simp) w).mul_left
    (Gamma s)).norm_le_of_bounded hexp fun k => ?_
  rw [← mul_assoc, norm_mul, norm_pow, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    (norm_Gamma_mul_regularizedHGFunCoeff_zero_singleton_le hs k) (by positivity)

/-- For fixed `k`, the `k`-th coefficient of `Γ(c + n) ₀F₁(; c + n; ·)` tends to `1` for `k = 0`
and to `0` otherwise. -/
private theorem tendsto_Gamma_mul_regularizedHGFunCoeff_zero_singleton_add_natCast (c : ℂ)
    (k : ℕ) :
    Tendsto (fun n : ℕ => Gamma (c + n) * regularizedHGFunCoeff 0 {c + n} k) atTop
      (𝓝 (if k = 0 then 1 else 0)) := by
  induction k with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_one_le_re_add_natCast c] with n hn
    simp [Gamma_ne_zero_of_re_pos (by linarith : 0 < (c + n).re)]
  | succ k ih =>
    have hinv : Tendsto (fun n : ℕ => ((c + n + k) * (k + 1))⁻¹) atTop (𝓝 0) := by
      refine (tendsto_inv₀_cobounded.comp ((tendsto_mul_right_cobounded
        (Nat.cast_add_one_ne_zero k)).comp ((tendsto_const_add_cobounded (c + k)).comp
          tendsto_natCast_atTop_cobounded))).congr fun n => ?_
      simp only [Function.comp_apply]
      ring
    have hlim := ih.mul hinv
    rw [mul_zero] at hlim
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    refine hlim.congr fun n => ?_
    rw [Gamma_mul_regularizedHGFunCoeff_zero_singleton_succ _ k, div_eq_mul_inv]

/-- For fixed `c` and `w`, `Γ(c + n) ₀F₁(; c + n; w) → 1` as the natural number `n` tends to
infinity. -/
theorem tendsto_Gamma_mul_regularizedHGFun_zero_singleton_add_natCast (c w : ℂ) :
    Tendsto (fun n : ℕ => Gamma (c + n) * regularizedHGFun 0 {c + n} w) atTop (𝓝 1) := by
  have hlim := tendsto_tsum_of_dominated_convergence
    (f := fun (n k : ℕ) => (Gamma (c + n) * regularizedHGFunCoeff 0 {c + n} k) * w ^ k)
    (g := fun k => (if k = 0 then 1 else 0 : ℂ) * w ^ k)
    (Real.summable_pow_div_factorial ‖w‖)
    (fun k => (tendsto_Gamma_mul_regularizedHGFunCoeff_zero_singleton_add_natCast c k).mul_const
      (w ^ k)) ?_
  · rw [tsum_eq_single 0 fun k hk => by simp [hk]] at hlim
    simp only [↓reduceIte, pow_zero, mul_one] at hlim
    refine hlim.congr fun n => ?_
    simpa only [mul_assoc] using ((hasSum_regularizedHGFun (a := 0) (b := {c + n}) (by simp)
      w).mul_left (Gamma (c + n))).tsum_eq
  · filter_upwards [eventually_one_le_re_add_natCast c] with n hn k
    rw [norm_mul, norm_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_Gamma_mul_regularizedHGFunCoeff_zero_singleton_le hn k) (by positivity)

/-- For fixed `c` and `w`, `₀F₁(; c + n; w)` is nonzero for all large natural numbers `n`. -/
theorem eventually_regularizedHGFun_zero_singleton_add_natCast_ne_zero (c w : ℂ) :
    ∀ᶠ n : ℕ in atTop, regularizedHGFun 0 {c + n} w ≠ 0 :=
  ((tendsto_Gamma_mul_regularizedHGFun_zero_singleton_add_natCast c w).eventually_ne
    one_ne_zero).mono fun _ hn => right_ne_zero_of_mul hn

/-- For fixed `c` and `w`, `₀F₁(; c + n + 1; w) / ₀F₁(; c + n; w) → 0` as the natural number `n`
tends to infinity. -/
theorem tendsto_regularizedHGFun_zero_singleton_add_natCast_add_one_div (c w : ℂ) :
    Tendsto (fun n : ℕ => regularizedHGFun 0 {c + n + 1} w / regularizedHGFun 0 {c + n} w)
      atTop (𝓝 0) := by
  have hG := tendsto_Gamma_mul_regularizedHGFun_zero_singleton_add_natCast c w
  have hG1 : Tendsto (fun n : ℕ => Gamma (c + n + 1) * regularizedHGFun 0 {c + n + 1} w) atTop
      (𝓝 1) :=
    (hG.comp (tendsto_add_atTop_nat 1)).congr fun n => by
      simp only [Function.comp_apply, Nat.cast_add_one, add_assoc]
  have hinv : Tendsto (fun n : ℕ => (c + n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv₀_cobounded.comp ((tendsto_const_add_cobounded c).comp
      tendsto_natCast_atTop_cobounded)
  have hlim := (hG1.div hG one_ne_zero).mul hinv
  rw [div_one, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_one_le_re_add_natCast c] with n hn
  have hs : c + n ≠ 0 := fun h => by
    rw [h, zero_re] at hn
    linarith
  have hG0 : Gamma (c + n) ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  simp only [Pi.div_apply]
  rw [Gamma_add_one _ hs]
  rcases eq_or_ne (regularizedHGFun 0 {c + n} w) 0 with h0 | h0
  · simp [h0]
  · field_simp

open Asymptotics Bornology

/-! ### The normalized entire factor -/

/-- If `δ > 0`, `‖a + j ± μ‖ ≥ δ` for every `j ∈ ℕ`, and `2|a|² ≤ |μ|²`, then
`|Γ(a + μ) Γ(a - μ) 𝐅₁₂(a + μ, a - μ; x) - 1| ≤ 2|x| exp(2|x|/δ) / |μ|²`, where
`𝐅₁₂(b₁, b₂; x) = Complex.regularizedHGFun {1} {b₁, b₂} x`. -/
theorem norm_Gamma_mul_Gamma_mul_regularizedHGFun_pair_sub_one_le (a : ℂ) {δ : ℝ} (hδ : 0 < δ)
    {μ : ℂ} (hμ : ∀ j : ℕ, δ ≤ ‖(a + j : ℂ) + μ‖ ∧ δ ≤ ‖(a + j : ℂ) - μ‖)
    (hμa : 2 * ‖a‖ ^ 2 ≤ ‖μ‖ ^ 2) (x : ℂ) :
    ‖Gamma (a + μ) * Gamma (a - μ) *
        regularizedHGFun {1} {a + μ, a - μ} x - 1‖ ≤
      2 * ‖x‖ * Real.exp (2 * ‖x‖ / δ) / ‖μ‖ ^ 2 := by
  have ha := ne_neg_natCast_of_le_norm (b := a + μ) hδ fun j => by
    rw [add_right_comm]
    exact (hμ j).1
  have hc := ne_neg_natCast_of_le_norm (b := a - μ) hδ fun j => by
    rw [← add_sub_right_comm]
    exact (hμ j).2
  have hsum := hasSum_Gamma_mul_Gamma_mul_regularizedHGFun_sub_one ha hc x
  have hac : ‖μ‖ ^ 2 / 2 ≤ ‖(a + μ : ℂ) * (a - μ)‖ := by
    have h := norm_sub_norm_le (μ ^ 2) ((a : ℂ) ^ 2)
    rw [show (a + μ : ℂ) * (a - μ) = -(μ ^ 2 - (a : ℂ) ^ 2) by ring,
      norm_neg]
    rw [norm_pow, norm_pow] at h
    linarith
  have hμ₀ : 0 < ‖μ‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    have h' := (hμ 0).1
    simp [h0] at h' hμa
    nlinarith
  have hle : ‖a‖ ≤ ‖μ‖ := by nlinarith [norm_nonneg a]
  have hb (k : ℕ) : ‖x ^ (k + 1) /
      ((ascPochhammer ℂ (k + 1)).eval (a + μ : ℂ) *
        (ascPochhammer ℂ (k + 1)).eval (a - μ : ℂ))‖ ≤
      2 * ‖x‖ / ‖μ‖ ^ 2 * ((2 * ‖x‖ / δ) ^ k / k !) := by
    have hP := (mul_le_mul_of_nonneg_right hac (by positivity)).trans
      (TauCeti.mul_pow_mul_factorial_le_norm_ascPochhammer_pair hδ.le hle k (fun j _ _ => hμ j))
    rw [norm_div, norm_pow]
    calc _ ≤ ‖x‖ ^ (k + 1) / (‖μ‖ ^ 2 / 2 * ((δ / 2) ^ k * k !)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hP
      _ = _ := by
          simp only [div_pow, mul_pow]
          field_simp
          ring
  have hE : HasSum (fun k : ℕ => (2 * ‖x‖ / δ) ^ k / (k ! : ℝ)) (Real.exp (2 * ‖x‖ / δ)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  refine (hsum.norm_le_of_bounded (hE.mul_left _) hb).trans_eq ?_
  ring

/-- The asymptotic form of `Complex.norm_Gamma_mul_Gamma_mul_regularizedHGFun_pair_sub_one_le`: as
`μ → ∞` keeping distance at least `δ > 0` from all the numbers `±(a + j)`, `j ∈ ℕ`,
`Γ(a + μ) Γ(a - μ) 𝐅₁₂(a + μ, a - μ; x) = 1 + O(μ⁻²)`. -/
theorem isBigO_Gamma_mul_Gamma_mul_regularizedHGFun_pair_sub_one (a : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (x : ℂ) :
    (fun μ : ℂ => Gamma (a + μ) * Gamma (a - μ) *
        regularizedHGFun {1} {a + μ, a - μ} x - 1)
      =O[cobounded ℂ ⊓ 𝓟 {μ | ∀ j : ℕ, δ ≤ ‖(a + j : ℂ) + μ‖ ∧ δ ≤ ‖(a + j : ℂ) - μ‖}]
        fun μ => μ ^ (-2 : ℤ) := by
  refine IsBigO.of_bound (2 * ‖x‖ * Real.exp (2 * ‖x‖ / δ)) ?_
  rw [eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (2 * ‖a‖ + 1 : ℝ)] with μ hμa hμ
  have h2 : 2 * ‖a‖ ^ 2 ≤ ‖μ‖ ^ 2 := by nlinarith [norm_nonneg a]
  refine (norm_Gamma_mul_Gamma_mul_regularizedHGFun_pair_sub_one_le a hδ hμ h2 x).trans_eq ?_
  rw [norm_zpow, zpow_neg, zpow_ofNat, div_eq_mul_inv]

/-- If `f t → ∞` while staying at distance at least `δ > 0` from each `±(a + j)`, `j ∈ ℕ`, then
`Γ(a + f t) Γ(a - f t) 𝐅₁₂(a + f t, a - f t; x) → 1`. -/
theorem tendsto_Gamma_mul_Gamma_mul_regularizedHGFun_pair {α : Type*} {L : Filter α}
    {f : α → ℂ} (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (x : ℂ)
    (hf : Tendsto f L (cobounded ℂ))
    (hS : ∀ᶠ t in L, ∀ j : ℕ, δ ≤ ‖(a + j : ℂ) + f t‖ ∧ δ ≤ ‖(a + j : ℂ) - f t‖) :
    Tendsto (fun t => Gamma (a + f t) * Gamma (a - f t) *
      regularizedHGFun {1} {a + f t, a - f t} x) L (𝓝 1) := by
  have h0 : Tendsto (fun μ : ℂ => μ ^ (-2 : ℤ)) (cobounded ℂ) (𝓝 0) := by
    have := tendsto_inv₀_cobounded.pow 2 (M := ℂ)
    simpa only [zpow_neg, zpow_ofNat, inv_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using this
  have h := ((isBigO_Gamma_mul_Gamma_mul_regularizedHGFun_pair_sub_one a hδ x).comp_tendsto
    (tendsto_inf.2 ⟨hf, tendsto_principal.2 hS⟩)).trans_tendsto (h0.comp hf)
  exact tendsto_sub_nhds_zero_iff.1 h

/-- **Geometric growth of the Gauss series along a diagonal shift of the parameters**: for
`|z| < ρ < 1`, the sums `|(a)ₖ| ∑ₘ |cₘ zᵐ|`, where `cₘ` are the coefficients of
`𝐅(a + k, b + k; c + k; ·)`, are at most `C (ρ - |z|)⁻ᵏ` with `C` independent of `k`. -/
theorem exists_norm_ascPochhammer_mul_tsum_norm_coeff_le (a b c : ℂ) {z : ℂ} {ρ : ℝ}
    (hz : ‖z‖ < ρ) (hρ : ρ < 1) :
    ∃ C, ∀ k : ℕ, ‖(ascPochhammer ℂ k).eval a‖ *
      ∑' m, ‖(regularizedGaussHGFunSeries (a + k) (b + k) (c + k)).coeff m‖ * ‖z‖ ^ m ≤
        C * (ρ - ‖z‖)⁻¹ ^ k := by
  have hρ0 : 0 < ρ := (norm_nonneg z).trans_lt hz
  have hq : |‖z‖ / ρ| < 1 := by rwa [abs_of_nonneg (by positivity), div_lt_one hρ0]
  -- the numbers `(a)ₙ / Γ(c + n)` are the coefficients of `𝐅(a, 1; c; ·)`
  have hS := summable_norm_regularizedGaussHGFun a 1 c (z := ρ)
    (by rwa [norm_real, Real.norm_of_nonneg hρ0.le])
  set A := ∑' n, ‖(regularizedGaussHGFunSeries a 1 c).coeff n * (ρ : ℂ) ^ n‖
  have hA (n : ℕ) : ‖(ascPochhammer ℂ n).eval a / Gamma (c + n)‖ ≤ A * (ρ ^ n)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_of_eq_of_le ?_ (hS.le_tsum n fun _ _ ↦ norm_nonneg _)
    simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hρ0.le]
    rw [coeff_regularizedGaussHGFunSeries, ascPochhammer_eval_one]
    rw [mul_comm (n ! : ℂ), mul_div_mul_right _ _
        (Nat.cast_ne_zero.2 n.factorial_ne_zero)]
  refine ⟨A * (1 - ‖z‖ / ρ) ^ (-‖b‖), fun k ↦ ?_⟩
  have hterm (m : ℕ) : ‖(ascPochhammer ℂ k).eval a‖ *
      (‖(regularizedGaussHGFunSeries (a + k) (b + k) (c + k)).coeff m‖ * ‖z‖ ^ m) ≤
        A * (ρ ^ k)⁻¹ * (Ring.multichoose (‖b‖ + k) m * (‖z‖ / ρ) ^ m) := by
    have hb := TauCeti.norm_eval_ascPochhammer_div_factorial_le (w := b + k) (r := ‖b‖ + k)
      ((norm_add_le _ _).trans (by simp)) m
    calc _ = ‖(ascPochhammer ℂ (k + m)).eval a / Gamma (c + (k + m : ℕ))‖ *
          ‖(ascPochhammer ℂ m).eval (b + k) / (m ! : ℂ)‖ * ‖z‖ ^ m := by
          rw [← mul_assoc, ← norm_mul, ← norm_mul]
          rw [coeff_regularizedGaussHGFunSeries, TauCeti.ascPochhammer_add_eval]
          simp only [Nat.cast_add, add_assoc]
          ring_nf
      _ ≤ A * (ρ ^ (k + m))⁻¹ * Ring.multichoose (‖b‖ + k) m * ‖z‖ ^ m := by
          gcongr
          exact hA _
      _ = _ := by rw [pow_add, div_pow]; ring
  have hsum := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := ‖b‖ + k) hq).mul_left
    (A * (ρ ^ k)⁻¹)
  have hq' : 0 < 1 - ‖z‖ / ρ := sub_pos.2 (abs_lt.1 hq).2
  rw [← tsum_mul_left]
  refine (Summable.tsum_le_tsum hterm (.of_nonneg_of_le (fun m ↦ by positivity) hterm hsum.summable)
    hsum.summable).trans_eq ?_
  rw [hsum.tsum_eq, Real.rpow_add_natCast hq'.ne', Real.rpow_neg hq'.le]
  rw [show ρ - ‖z‖ = ρ * (1 - ‖z‖ / ρ) by field_simp]
  simp only [mul_inv, mul_pow, inv_pow]
  ring

end Complex
