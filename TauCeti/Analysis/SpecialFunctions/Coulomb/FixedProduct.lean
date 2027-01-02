/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Coulomb.Connection
public import TauCeti.Analysis.SpecialFunctions.Coulomb.Recurrence

/-!
# The regular Coulomb wave for large coupling and fixed product `ηρ`

When `|η| → ∞` with the product `ηρ = c` fixed, the regular Coulomb wave `F_ℓ(η, ρ)` is governed
by the regular Coulomb function at zero energy: by DLMF 33.16.1,
`F_ℓ(η, c/η) = (2ℓ + 1)! C_ℓ(η)/(-2η)^{ℓ+1} · f(1/η², ℓ; -c)`, and `f` is analytic in the energy,
so that `f(1/η², ℓ; -c) = f(0, ℓ; -c) + O(η^{-2})`. At zero energy `f` is a Bessel function, `J`
for attractive coupling (`η < 0`) and `I` for repulsive coupling (`η > 0`).

The forms with `J_{2ℓ+1}` are additive and not asymptotic equivalences, since `J_{2ℓ+1}` has
positive zeros. The form with `I_{2ℓ+1}` is an equivalence, since `I_{2ℓ+1} > 0` on `(0, ∞)`.

## Main results

* `TauCeti.isBigO_coulombF_div_sub_coulombEnergyF`: for every real `c`, the quotient of
  `F_ℓ(η, c/η)` by `(2ℓ + 1)! C_ℓ(η)/(-2η)^{ℓ+1}` is `f(0, ℓ; -c) + O(η^{-2})` as `|η| → ∞`.
* `TauCeti.isEquivalent_coulombF_besselI_atTop`: for `x ≥ 0`, as `η → +∞`,
  `F_ℓ(η, x/η) ∼ (2ℓ + 1)! C_ℓ(η)/(2η)^{ℓ+1} · (2x)^{1/2} I_{2ℓ+1}((8x)^{1/2})` (DLMF 33.10.3).
* `TauCeti.isBigO_coulombF_div_sub_besselJ_atBot`: for `x ≥ 0`, as `η → -∞`, the quotient of
  `F_ℓ(η, -x/η)` by `(2ℓ + 1)! C_ℓ(η)/(-2η)^{ℓ+1}` is `(2x)^{1/2} J_{2ℓ+1}((8x)^{1/2}) + O(η^{-2})`
  (DLMF 33.10.7, with a sharper remainder).
* `TauCeti.isBigO_coulombF_zero_sub_besselJ_atBot`: for `x ≥ 0` and `ρ = -x/η`, as `η → -∞`,
  `F_0(η, ρ) = (πρ)^{1/2} J_1((8x)^{1/2}) + O(|η|^{-5/2})` (DLMF 33.10.8, with a sharper remainder).

## References

* *NIST Digital Library of Mathematical Functions*, §33.10(ii) and §33.10(iii),
  <https://dlmf.nist.gov/33.10>. The limits are for `ηρ` fixed, as in the online edition since
  version 1.0.19; the printed handbook states them for `ρ` fixed.

The statements with fixed product follow the lean-DLMF project (B. Braams, `lean-DLMF`,
<https://github.com/bjbraams/lean-DLMF>), files `FixedProduct.lean`, `PositiveParameter.lean` and
`NegativeParameter.lean` in `DLMF/Coulomb/RhoEtaLimits/`, where they are proved by estimating the
Kummer series term by term; the proofs here, through the regular function of `(ε, r)`, are
different.
-/

public section

noncomputable section

open Asymptotics Bornology Complex Filter Topology
open scoped Real Nat

namespace TauCeti

/-- The factor of DLMF 33.16.1 between `F_ℓ(η, ρ)` and `f(1/η², ℓ; -ηρ)` does not vanish. -/
private theorem coulombEnergyF_factor_ne_zero (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) :
    (2 * ℓ + 1)! * coulombC ℓ η / (-2 * η) ^ (ℓ + 1) ≠ 0 :=
  div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) (coulombC_ne_zero ℓ η))
    (pow_ne_zero _ (mul_ne_zero (by norm_num) hη))

/-- **The regular Coulomb wave for large coupling and fixed product**: for every real `c`, the
quotient of `F_ℓ(η, c/η)` by `(2ℓ + 1)! C_ℓ(η)/(-2η)^{ℓ+1}` differs from the zero-energy function
`f(0, ℓ; -c)` by `O(η^{-2})` as `|η| → ∞`. -/
theorem isBigO_coulombF_div_sub_coulombEnergyF (ℓ : ℕ) (c : ℝ) :
    (fun η : ℝ ↦ coulombF ℓ η (c / η) /
        (((2 * ℓ + 1)! * coulombC ℓ η / (-2 * η) ^ (ℓ + 1) : ℝ) : ℂ) -
      (coulombEnergyF 0 ℓ (-c) : ℂ)) =O[cobounded ℝ] fun η ↦ (η ^ 2)⁻¹ := by
  -- `ε ↦ f(ε, ℓ; -c)` is differentiable at `0`, and `1/η² → 0`.
  have hd : DifferentiableAt ℝ (fun ε : ℝ ↦ coulombEnergyF ε ℓ (-c)) 0 :=
    (analyticOnNhd_coulombEnergyF_joint ℓ (0, -c) (Set.mem_univ _)).differentiableAt.comp
      (f := fun ε : ℝ ↦ (ε, -c)) 0 (by fun_prop)
  have hε : Tendsto (fun η : ℝ ↦ (η ^ 2)⁻¹) (cobounded ℝ) (𝓝 0) := by
    simpa only [inv_pow, zero_pow two_ne_zero] using (tendsto_inv₀_cobounded (α := ℝ)).pow 2
  have h := hd.isBigO_sub.comp_tendsto hε
  simp only [Function.comp_def, sub_zero] at h
  refine .congr' (isBigO_ofReal_left.2 h) ?_ .rfl
  filter_upwards [eventually_ne_cobounded 0] with η hη
  rw [coulombF_eq_coulombEnergyF ℓ hη, neg_mul η, mul_div_cancel₀ c hη, ← ofReal_div,
    mul_div_cancel_left₀ _ (coulombEnergyF_factor_ne_zero ℓ hη), ← ofReal_sub, one_div]

/-- **The regular wave for strong repulsion** (DLMF 33.10.3): for fixed `x = ηρ ≥ 0`, as
`η → +∞`, `F_ℓ(η, x/η) ∼ (2ℓ + 1)! C_ℓ(η)/(2η)^{ℓ+1} · (2x)^{1/2} I_{2ℓ+1}((8x)^{1/2})`. -/
theorem isEquivalent_coulombF_besselI_atTop (ℓ : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (fun η : ℝ ↦ coulombF ℓ η (x / η)) ~[atTop] fun η ↦
      (((2 * ℓ + 1)! * coulombC ℓ η / (2 * η) ^ (ℓ + 1) *
        (√(2 * x) * Real.besselI (2 * ℓ + 1 : ℕ) √(8 * x)) : ℝ) : ℂ) := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using IsEquivalent.refl
  have hI : 0 < Real.besselI (2 * ℓ + 1 : ℕ) √(8 * x) :=
    Real.besselI_pos (by linarith [(2 * ℓ + 1).cast_nonneg (α := ℝ)]) (by positivity)
  have hf : coulombEnergyF 0 ℓ (-x) =
      (-1) ^ (ℓ + 1) * (√(2 * x) * Real.besselI (2 * ℓ + 1 : ℕ) √(8 * x)) := by
    rw [coulombEnergyF_zero_left_of_nonpos ℓ (neg_nonpos.2 hx.le), abs_neg, abs_of_pos hx,
      mul_assoc]
  have hf0 : coulombEnergyF 0 ℓ (-x) ≠ 0 := by
    rw [hf]
    positivity
  have hlim := tendsto_sub_nhds_zero_iff.1
    (((isBigO_coulombF_div_sub_coulombEnergyF ℓ x).mono
      IsOrderBornology.atTop_le_cobounded).trans_tendsto
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)))
  have h := (IsEquivalent.refl (u := fun η : ℝ ↦
    (((2 * ℓ + 1)! * coulombC ℓ η / (-2 * η) ^ (ℓ + 1) : ℝ) : ℂ)) (l := atTop)).mul
      ((isEquivalent_const_iff_tendsto (ofReal_ne_zero.2 hf0)).2 hlim)
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ne_atTop 0] with η hη
    exact mul_div_cancel₀ _ (ofReal_ne_zero.2 (coulombEnergyF_factor_ne_zero ℓ hη))
  · filter_upwards with η
    -- The sign `(-1)^{ℓ+1}` of `f(0, ℓ; -x)` cancels that of `(-2η)^{ℓ+1}`.
    rw [Pi.mul_apply, Function.const_apply, ← ofReal_mul, hf, neg_mul, neg_pow (2 * η),
      mul_comm ((-1) ^ (ℓ + 1)) ((2 * η) ^ (ℓ + 1)), ← div_div, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))]

/-- **The regular wave for strong attraction** (DLMF 33.10.7, with a sharper remainder): for fixed
`x = -ηρ ≥ 0`, as `η → -∞`, the quotient of `F_ℓ(η, -x/η)` by `(2ℓ + 1)! C_ℓ(η)/(-2η)^{ℓ+1}` is
`(2x)^{1/2} J_{2ℓ+1}((8x)^{1/2}) + O(η^{-2})`. -/
theorem isBigO_coulombF_div_sub_besselJ_atBot (ℓ : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (fun η : ℝ ↦ coulombF ℓ η (-x / η) /
        (((2 * ℓ + 1)! * coulombC ℓ η / (-2 * η) ^ (ℓ + 1) : ℝ) : ℂ) -
      √(2 * x) * besselJ (2 * ℓ + 1 : ℕ) √(8 * x)) =O[atBot] fun η ↦ (η ^ 2)⁻¹ := by
  simpa only [neg_neg, coulombEnergyF_zero_left ℓ hx] using
    (isBigO_coulombF_div_sub_coulombEnergyF ℓ (-x)).mono IsOrderBornology.atBot_le_cobounded

/-- For attractive coupling `C_0(η)` is `(-2πη)^{1/2}` up to a relative error of at most
`1/(2π²η²)`. The error is in fact exponentially small; this form is all that is needed here. -/
private theorem abs_coulombC_zero_sub_sqrt_le {η : ℝ} (hη : η < 0) :
    |coulombC 0 η - √(-2 * π * η)| ≤ √(-2 * π * η) * (2 * π ^ 2 * η ^ 2)⁻¹ := by
  set t := -2 * π * η with ht
  have ht0 : 0 < t := by
    rw [ht, mul_assoc, neg_mul, ← mul_neg, ← mul_neg]
    have := neg_pos.2 hη
    positivity
  have he : t ^ 2 / 2 ≤ Real.exp t - 1 := by linarith [Real.quadratic_le_exp_of_nonneg ht0.le]
  have he0 : 0 < Real.exp t - 1 := lt_of_lt_of_le (by positivity) he
  -- `C_0(η)² = t (1 + 1/(e^t - 1))` with `t = -2πη`.
  have hC : coulombC 0 η ^ 2 = t * (1 + (Real.exp t - 1)⁻¹) := by
    have h1 : 2 * π * η = -t := by rw [ht]; ring
    have h2 : (Real.exp t)⁻¹ - 1 ≠ 0 :=
      (sub_neg.2 (inv_lt_one_of_one_lt₀ (by linarith))).ne
    rw [coulombC_sq 0 hη.ne, h1, Real.exp_neg]
    simp only [pow_zero, one_mul, zero_lt_one, Finset.Icc_eq_empty_of_lt, Finset.prod_empty,
      mul_one, mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, one_pow, div_one]
    rw [div_eq_iff h2]
    have := Real.exp_ne_zero t
    have := he0.ne'
    field_simp
    ring
  have hle : √t ≤ coulombC 0 η := Real.sqrt_le_iff.2 ⟨(coulombC_pos 0 η).le, by
    rw [hC]
    exact le_mul_of_one_le_right ht0.le (le_add_of_nonneg_right (inv_nonneg.2 he0.le))⟩
  have hq : (Real.exp t - 1)⁻¹ ≤ (2 * π ^ 2 * η ^ 2)⁻¹ := by
    refine inv_anti₀ (by have := hη.ne; positivity) (le_trans (le_of_eq ?_) he)
    rw [ht]
    ring
  rw [abs_of_nonneg (sub_nonneg.2 hle), sub_le_iff_le_add', ← mul_one_add]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [hC, mul_pow, Real.sq_sqrt ht0.le]
  gcongr
  nlinarith [inv_nonneg.2 he0.le]

/-- The comparison function of `C_0(η)` for attractive coupling, as a multiple of `|η|^{1/2}`. -/
private theorem sqrt_neg_two_mul_pi_mul {η : ℝ} (hη : η < 0) :
    √(-2 * π * η) = √(2 * π) * √|η| := by
  rw [abs_of_neg hη, ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- `C_0(η) = (-2πη)^{1/2} + O(|η|^{1/2} η^{-2})` as `η → -∞`. -/
private theorem isBigO_coulombC_zero_sub_sqrt :
    (fun η ↦ coulombC 0 η - √(-2 * π * η)) =O[atBot] fun η ↦ √|η| * (η ^ 2)⁻¹ := by
  refine .of_bound (√(2 * π) * (2 * π ^ 2)⁻¹) ((eventually_lt_atBot 0).mono fun η hη ↦ ?_)
  refine (abs_coulombC_zero_sub_sqrt_le hη).trans_eq ?_
  rw [sqrt_neg_two_mul_pi_mul hη, Real.norm_of_nonneg (by positivity), mul_inv]
  ring

/-- **The regular wave of order zero for strong attraction** (DLMF 33.10.8, with a sharper
remainder): for fixed `x = -ηρ ≥ 0` and `ρ = -x/η`, as `η → -∞`,
`F_0(η, ρ) = (πρ)^{1/2} J_1((8x)^{1/2}) + O(|η|^{-5/2})`; here `8x = -8ηρ`. -/
theorem isBigO_coulombF_zero_sub_besselJ_atBot {x : ℝ} (hx : 0 ≤ x) :
    (fun η : ℝ ↦ coulombF 0 η (-x / η) - √(π * (-x / η)) * besselJ 1 √(8 * x)) =O[atBot]
      fun η ↦ |η| ^ (-(5 / 2) : ℝ) := by
  set B : ℂ := √(2 * x) * besselJ 1 √(8 * x) with hB
  have hneg : ∀ᶠ η : ℝ in atBot, η < 0 := eventually_lt_atBot 0
  have hC := isBigO_coulombC_zero_sub_sqrt
  have hsq : Tendsto (fun η : ℝ ↦ (η ^ 2)⁻¹) atBot (𝓝 0) := by
    simpa only [inv_pow, zero_pow two_ne_zero] using (tendsto_inv_atBot_zero (𝕜 := ℝ)).pow 2
  have hC' : coulombC 0 =O[atBot] fun η ↦ √|η| := by
    have h1 : (fun η : ℝ ↦ √(-2 * π * η)) =O[atBot] fun η ↦ √|η| :=
      .of_bound _ (hneg.mono fun η hη ↦ by
        rw [sqrt_neg_two_mul_pi_mul hη, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg (2 * π))])
    have h2 := (isBigO_refl (fun η : ℝ ↦ √|η|) atBot).mul (hsq.isBigO_one ℝ)
    simp only [mul_one] at h2
    exact ((hC.trans h2).add h1).congr_left fun η ↦ sub_add_cancel _ _
  have hinv : (fun η : ℝ ↦ (-2 * η)⁻¹) =O[atBot] fun η ↦ |η|⁻¹ :=
    .of_bound 2⁻¹ (.of_forall fun η ↦ by simp [mul_comm])
  have hQ := isBigO_coulombF_div_sub_besselJ_atBot 0 hx
  simp only [mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, one_mul, pow_one, ← hB] at hQ
  have h1 := (isBigO_ofReal_left.2 (hC'.mul hinv)).mul hQ
  have h2 := (isBigO_ofReal_left.2 (hC.mul hinv)).mul
    (isBigO_const_const B (one_ne_zero (α := ℝ)) atBot)
  refine (h1.add (h2.congr_right fun η ↦ by ring)).congr' ?_ ?_
  · filter_upwards [hneg] with η hη
    have hη' : -2 * η ≠ 0 := by linarith
    -- `(πρ)^{1/2} = (-2πη)^{1/2} (2x)^{1/2}/(-2η)` at `ρ = -x/η`.
    have hsqrt : √(π * (-x / η)) = √(-2 * π * η) * (-2 * η)⁻¹ * √(2 * x) := by
      rw [show π * (-x / η) = (-2 * π * η) * (2 * x) / (-2 * η) ^ 2 by
        have := hη.ne; field_simp,
        Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by linarith),
        Real.sqrt_mul' _ (by positivity)]
      ring
    have hp : ((coulombC 0 η / (-2 * η) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (div_ne_zero (coulombC_ne_zero 0 η) hη')
    rw [← div_eq_mul_inv (coulombC 0 η), mul_sub, mul_div_cancel₀ _ hp, hsqrt, hB]
    push_cast
    ring
  · filter_upwards [hneg] with η hη
    have h0 : 0 < |η| := abs_pos.2 hη.ne
    rw [Real.sqrt_eq_rpow, ← sq_abs, ← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_neg_one,
      ← Real.rpow_mul h0.le, ← Real.rpow_add h0, ← Real.rpow_add h0]
    norm_num

end TauCeti
