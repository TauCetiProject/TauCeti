/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.SpecialFunctions.Coulomb.Wave
import Mathlib.Analysis.SpecificLimits.RCLike
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.LargeArgument
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The irregular Coulomb waves for large radius

For fixed `ℓ` and real `η`, the outgoing wave has the asymptotic expansion (DLMF 33.11.1)

`H⁺_ℓ(η, ρ) ∼ e^{iθ_ℓ(η,ρ)} ∑ (ℓ + 1 + iη)_k (−ℓ + iη)_k / (k! (2iρ)^k)` as `ρ → ∞`,

where `θ_ℓ(η, ρ) = ρ − η log(2ρ) − ℓπ/2 + σ_ℓ(η)`. It is the expansion of Tricomi's function
`U(ℓ + 1 + iη, 2ℓ + 2, z)` at `z = −2iρ`. The incoming wave `H⁻_ℓ` has the conjugate expansion.
With `c_k = f_k + i g_k` the coefficient of `ρ^{−k}`, the real part of `H⁺_ℓ` gives

`G_ℓ(η, ρ) ∼ cos θ_ℓ ∑ f_k ρ^{−k} − sin θ_ℓ ∑ g_k ρ^{−k}`.

In each case the remainder after `N` terms is `O(ρ^{−N})`. The real sequences satisfy
`f_0 = 1`, `g_0 = 0`, `f_{k+1} = λ_k f_k − μ_k g_k` and `g_{k+1} = λ_k g_k + μ_k f_k`, with
`λ_k = (2k + 1)η/(2k + 2)` and `μ_k = (ℓ(ℓ + 1) − k(k + 1) + η²)/(2k + 2)`.

## Main definitions

* `TauCeti.coulombHankelCoeff`: the coefficients `c_k`.

## Main results

* `TauCeti.coulombHankelCoeff_succ`, `TauCeti.re_coulombHankelCoeff_succ`,
  `TauCeti.im_coulombHankelCoeff_succ`: the recurrence for `c_k`, `f_k` and `g_k`.
* `TauCeti.conj_coulombHankelCoeff`: the conjugate coefficients are those at `−η`, up to `(−1)^k`.
* `TauCeti.hasAsymptoticExpansion_coulombHPlus`, `TauCeti.coulombHPlus_sub_sum_isBigO`: the
  expansion of `H⁺_ℓ`.
* `TauCeti.coulombHMinus_sub_sum_isBigO`: the expansion of `H⁻_ℓ`.
* `TauCeti.coulombG_sub_sum_isBigO`: the expansion of `G_ℓ`.

The derivation from the expansion of Tricomi's function on the imaginary axis follows
`DLMF/Coulomb/HankelAsymptotics.lean` in B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>).

## References

* NIST Digital Library of Mathematical Functions, [§33.11](https://dlmf.nist.gov/33.11),
  equations 33.11.1–33.11.6, with the sign of `2iρ` in 33.11.1 as corrected online.
-/

public section

noncomputable section

open Asymptotics Bornology Complex Filter
open scoped ComplexConjugate Nat Real

namespace TauCeti

/-! ### The coefficients -/

/-- The coefficient `c_k = (ℓ + 1 + iη)_k (−ℓ + iη)_k / (k! (2i)^k)` of `ρ^{−k}` in the expansion
of `e^{−iθ_ℓ} H⁺_ℓ(η, ρ)` for large `ρ`. -/
def coulombHankelCoeff (ℓ : ℕ) (η : ℝ) (k : ℕ) : ℂ :=
  (ascPochhammer ℂ k).eval ((ℓ : ℂ) + 1 + η * I) * (ascPochhammer ℂ k).eval (-(ℓ : ℂ) + η * I) /
    ((k ! : ℂ) * (2 * I) ^ k)

/-- The defining formula of the coefficients. -/
theorem coulombHankelCoeff_def (ℓ : ℕ) (η : ℝ) (k : ℕ) :
    coulombHankelCoeff ℓ η k =
      (ascPochhammer ℂ k).eval ((ℓ : ℂ) + 1 + η * I) *
        (ascPochhammer ℂ k).eval (-(ℓ : ℂ) + η * I) / ((k ! : ℂ) * (2 * I) ^ k) :=
  (rfl)

/-- The leading coefficient is `1`. -/
@[simp]
theorem coulombHankelCoeff_zero (ℓ : ℕ) (η : ℝ) : coulombHankelCoeff ℓ η 0 = 1 := by
  simp [coulombHankelCoeff_def]

/-- The recurrence `c_{k+1} = (λ_k + iμ_k) c_k` with `λ_k = (2k + 1)η/(2k + 2)` and
`μ_k = (ℓ(ℓ + 1) − k(k + 1) + η²)/(2k + 2)`. -/
theorem coulombHankelCoeff_succ (ℓ : ℕ) (η : ℝ) (k : ℕ) :
    coulombHankelCoeff ℓ η (k + 1) =
      (((2 * k + 1) * η / (2 * k + 2) : ℝ) +
        ((ℓ * (ℓ + 1) - k * (k + 1) + η ^ 2) / (2 * k + 2) : ℝ) * I) *
          coulombHankelCoeff ℓ η k := by
  have hk : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  have hf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have h2 : 2 * (k : ℂ) + 2 = 2 * (k + 1) := by ring
  rw [coulombHankelCoeff_def, coulombHankelCoeff_def, ascPochhammer_succ_eval,
    ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ]
  generalize (ascPochhammer ℂ k).eval ((ℓ : ℂ) + 1 + η * I) = A
  generalize (ascPochhammer ℂ k).eval (-(ℓ : ℂ) + η * I) = B
  push_cast
  rw [h2]
  field_simp
  linear_combination -(A * B * (ℓ * (ℓ + 1) - k * (k + 1) : ℂ)) * I_sq

/-- The recurrence for `f_k = Re c_k`: `f_{k+1} = λ_k f_k − μ_k g_k`. -/
theorem re_coulombHankelCoeff_succ (ℓ : ℕ) (η : ℝ) (k : ℕ) :
    (coulombHankelCoeff ℓ η (k + 1)).re =
      (2 * k + 1) * η / (2 * k + 2) * (coulombHankelCoeff ℓ η k).re -
        (ℓ * (ℓ + 1) - k * (k + 1) + η ^ 2) / (2 * k + 2) * (coulombHankelCoeff ℓ η k).im := by
  rw [coulombHankelCoeff_succ]
  generalize (2 * k + 1) * η / (2 * k + 2) = r
  generalize (ℓ * (ℓ + 1) - k * (k + 1) + η ^ 2) / (2 * k + 2) = s
  simp [mul_re]

/-- The recurrence for `g_k = Im c_k`: `g_{k+1} = λ_k g_k + μ_k f_k`. -/
theorem im_coulombHankelCoeff_succ (ℓ : ℕ) (η : ℝ) (k : ℕ) :
    (coulombHankelCoeff ℓ η (k + 1)).im =
      (2 * k + 1) * η / (2 * k + 2) * (coulombHankelCoeff ℓ η k).im +
        (ℓ * (ℓ + 1) - k * (k + 1) + η ^ 2) / (2 * k + 2) * (coulombHankelCoeff ℓ η k).re := by
  rw [coulombHankelCoeff_succ]
  generalize (2 * k + 1) * η / (2 * k + 2) = r
  generalize (ℓ * (ℓ + 1) - k * (k + 1) + η ^ 2) / (2 * k + 2) = s
  simp [mul_im]

/-- Conjugation of the coefficients changes the sign of `η`, up to the factor `(−1)^k`. -/
theorem conj_coulombHankelCoeff (ℓ : ℕ) (η : ℝ) (k : ℕ) :
    conj (coulombHankelCoeff ℓ η k) = (-1) ^ k * coulombHankelCoeff ℓ (-η) k := by
  have ha : conj ((ℓ : ℂ) + 1 + η * I) = ℓ + 1 + (-η : ℝ) * I := by simp
  have hb : conj (-(ℓ : ℂ) + η * I) = -ℓ + (-η : ℝ) * I := by simp
  have hd : conj ((2 * I) ^ k) = (-1) ^ k * (2 * I) ^ k := by
    rw [map_pow, map_mul, map_ofNat, conj_I, mul_neg, neg_pow]
  have hs : ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k := by rw [← inv_pow, inv_neg_one]
  rw [coulombHankelCoeff_def, coulombHankelCoeff_def, map_div₀, map_mul, map_mul,
    RingHom.map_ascPochhammer_eval, RingHom.map_ascPochhammer_eval, ha, hb, hd, map_natCast]
  simp only [div_eq_mul_inv, mul_inv, hs]
  ring

/-! ### The expansions -/

/-- **The expansion of the outgoing wave for large radius** (DLMF 33.11.1, upper sign): as
`ρ → ∞`, `H⁺_ℓ(η, ρ) ∼ ∑ c_k e^{iθ_ℓ(η,ρ)} ρ^{−k}`. -/
theorem hasAsymptoticExpansion_coulombHPlus (ℓ : ℕ) (η : ℝ) :
    HasAsymptoticExpansion atTop
      (fun k (ρ : ℝ) => cexp (coulombTheta ℓ η ρ * I) * ((ρ : ℂ) ^ k)⁻¹)
      (coulombHankelCoeff ℓ η) (coulombHPlus ℓ η) := by
  have hz : Tendsto (fun ρ : ℝ => -2 * (ρ : ℂ) * I) atTop (cobounded ℂ) :=
    (tendsto_mul_right_cobounded I_ne_zero).comp
      ((tendsto_mul_left_cobounded (by simp)).comp (RCLike.tendsto_ofReal_atTop_cobounded ℂ))
  refine (((((hasAsymptoticExpansion_kummerU ((ℓ : ℂ) + 1 + η * I) (2 * ℓ + 2)).comp_tendsto
    hz).smul_left fun ρ : ℝ => cexp (coulombTheta ℓ η ρ * I) *
      (-2 * ρ * I) ^ ((ℓ : ℂ) + 1 + η * I)).smul_scale (κ := fun k => ((-2 * I) ^ k)⁻¹)
        fun k => ?_).congr_coeff fun k => ?_).congr' (.of_forall fun ρ => ?_)
  · -- the leading power cancels: `z^a z^{−(a + k)} = z^{−k}`
    filter_upwards [eventually_gt_atTop 0] with ρ hρ
    have hz0 : -2 * (ρ : ℂ) * I ≠ 0 := by simp [hρ.ne']
    have hc : (-2 * (ρ : ℂ) * I) ^ ((ℓ : ℂ) + 1 + η * I) *
        (-2 * ρ * I) ^ (-((ℓ : ℂ) + 1 + η * I + k)) = ((-2 * I) ^ k)⁻¹ * ((ρ : ℂ) ^ k)⁻¹ := by
      rw [← cpow_add _ _ hz0, neg_add, add_neg_cancel_left, cpow_neg, cpow_natCast,
        mul_right_comm, mul_pow, mul_inv]
    linear_combination cexp (coulombTheta ℓ η ρ * I) * hc
  · have hb : (ℓ : ℂ) + 1 + η * I - (2 * ℓ + 2) + 1 = -ℓ + η * I := by ring
    have hs : ((-1 : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (by simp)
    rw [coulombHankelCoeff_def, hb, smul_eq_mul, neg_mul, neg_pow (2 * I)]
    field_simp
  · simp only [Function.comp_apply, smul_eq_mul, coulombHPlus_def]

/-- The remainder in the expansion of the outgoing wave, in terms of the coefficients `c_k`. -/
private theorem coulombHPlus_sub_sum_coulombHankelCoeff_isBigO (ℓ : ℕ) (η : ℝ) (N : ℕ) :
    (fun ρ : ℝ => coulombHPlus ℓ η ρ - cexp (coulombTheta ℓ η ρ * I) *
      ∑ k ∈ Finset.range N, coulombHankelCoeff ℓ η k * ((ρ : ℂ) ^ k)⁻¹) =O[atTop]
        fun ρ : ℝ => ρ ^ (-(N : ℤ)) := by
  refine (((hasAsymptoticExpansion_coulombHPlus ℓ η).isBigO N).congr_left fun ρ => ?_).trans
    (.of_bound 1 (.of_forall fun ρ => ?_))
  · rw [Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [smul_eq_mul]
    ring
  · simp [norm_exp_ofReal_mul_I]

/-- **The remainder in the expansion of the outgoing wave** (DLMF 33.11.1, upper sign): for every
`N`, `H⁺_ℓ − e^{iθ_ℓ} ∑_{k<N} (a)_k (b)_k/(k! (2iρ)^k) = O(ρ^{−N})` as `ρ → ∞`, with
`a = ℓ + 1 + iη` and `b = −ℓ + iη`. -/
theorem coulombHPlus_sub_sum_isBigO (ℓ : ℕ) (η : ℝ) (N : ℕ) :
    (fun ρ : ℝ => coulombHPlus ℓ η ρ - cexp ((coulombTheta ℓ η ρ : ℂ) * I) *
        ∑ k ∈ Finset.range N, (ascPochhammer ℂ k).eval ((ℓ : ℂ) + 1 + (η : ℂ) * I) *
          (ascPochhammer ℂ k).eval (-(ℓ : ℂ) + (η : ℂ) * I) /
            ((k ! : ℂ) * (2 * (ρ : ℂ) * I) ^ k)) =O[atTop]
      fun ρ : ℝ => ρ ^ (-(N : ℤ)) := by
  refine (coulombHPlus_sub_sum_coulombHankelCoeff_isBigO ℓ η N).congr_left fun ρ => ?_
  refine congrArg (fun S => _ - _ * S) (Finset.sum_congr rfl fun k _ => ?_)
  rw [coulombHankelCoeff_def, mul_right_comm 2 (ρ : ℂ), mul_pow (2 * I), ← mul_assoc,
    ← div_eq_mul_inv, div_div]

/-- **The remainder in the expansion of the incoming wave** (DLMF 33.11.1, lower sign): for every
`N`, `H⁻_ℓ − e^{−iθ_ℓ} ∑_{k<N} (a)_k (b)_k/(k! (−2iρ)^k) = O(ρ^{−N})` as `ρ → ∞`, with
`a = ℓ + 1 − iη` and `b = −ℓ − iη`. -/
theorem coulombHMinus_sub_sum_isBigO (ℓ : ℕ) (η : ℝ) (N : ℕ) :
    (fun ρ : ℝ => coulombHMinus ℓ η ρ - cexp (-((coulombTheta ℓ η ρ : ℂ) * I)) *
        ∑ k ∈ Finset.range N, (ascPochhammer ℂ k).eval ((ℓ : ℂ) + 1 - (η : ℂ) * I) *
          (ascPochhammer ℂ k).eval (-(ℓ : ℂ) - (η : ℂ) * I) /
            ((k ! : ℂ) * (-2 * (ρ : ℂ) * I) ^ k)) =O[atTop]
      fun ρ : ℝ => ρ ^ (-(N : ℤ)) := by
  refine IsBigO.of_norm_left
    ((coulombHPlus_sub_sum_coulombHankelCoeff_isBigO ℓ η N).norm_left.congr_left fun ρ => ?_)
  -- the remainder is the conjugate of that of the outgoing wave
  rw [← norm_conj, map_sub, conj_coulombHPlus, map_mul, ← exp_conj, map_mul, conj_ofReal, conj_I,
    mul_neg, map_sum]
  refine congrArg (fun S => ‖_ - _ * S‖) (Finset.sum_congr rfl fun k _ => ?_)
  have hs : ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k := by rw [← inv_pow, inv_neg_one]
  have hz : (-2 * (ρ : ℂ) * I) ^ k = (-1) ^ k * (2 * I) ^ k * (ρ : ℂ) ^ k := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  rw [map_mul, conj_coulombHankelCoeff, map_inv₀, map_pow, conj_ofReal, coulombHankelCoeff_def,
    ofReal_neg, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, hz]
  simp only [div_eq_mul_inv, mul_inv, hs]
  ring

/-- **The remainder in the expansion of the irregular wave** (DLMF 33.11.2): for every `N`, with
`c_k = f_k + i g_k` the coefficients of the outgoing wave,
`G_ℓ − (cos θ_ℓ ∑_{k<N} f_k ρ^{−k} − sin θ_ℓ ∑_{k<N} g_k ρ^{−k}) = O(ρ^{−N})` as `ρ → ∞`. For
`N = 1` this is `G_ℓ = cos θ_ℓ + O(ρ^{−1})`. -/
theorem coulombG_sub_sum_isBigO (ℓ : ℕ) (η : ℝ) (N : ℕ) :
    (fun ρ : ℝ => coulombG ℓ η ρ -
        (Real.cos (coulombTheta ℓ η ρ) *
            ∑ k ∈ Finset.range N, (coulombHankelCoeff ℓ η k).re * (ρ ^ k)⁻¹ -
          Real.sin (coulombTheta ℓ η ρ) *
            ∑ k ∈ Finset.range N, (coulombHankelCoeff ℓ η k).im * (ρ ^ k)⁻¹ : ℝ)) =O[atTop]
      fun ρ : ℝ => ρ ^ (-(N : ℤ)) := by
  refine (IsBigO.of_bound 1 (.of_forall fun ρ => ?_)).trans
    (coulombHPlus_sub_sum_coulombHankelCoeff_isBigO ℓ η N)
  -- the remainder is the real part of that of the outgoing wave
  have hS : ∑ k ∈ Finset.range N, coulombHankelCoeff ℓ η k * ((ρ : ℂ) ^ k)⁻¹ =
      (∑ k ∈ Finset.range N, (coulombHankelCoeff ℓ η k).re * (ρ ^ k)⁻¹ : ℝ) +
        (∑ k ∈ Finset.range N, (coulombHankelCoeff ℓ η k).im * (ρ ^ k)⁻¹ : ℝ) * I := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [← re_add_im (coulombHankelCoeff ℓ η k)]
    ring
  rw [one_mul, hS, coulombG_eq_re_coulombHPlus, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  generalize ∑ k ∈ Finset.range N, (coulombHankelCoeff ℓ η k).re * (ρ ^ k)⁻¹ = A
  generalize ∑ k ∈ Finset.range N, (coulombHankelCoeff ℓ η k).im * (ρ ^ k)⁻¹ = B
  refine (le_of_eq ?_).trans (abs_re_le_norm _)
  rw [sub_re, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  simp

end TauCeti
