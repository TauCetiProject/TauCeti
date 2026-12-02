/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.Analysis.Complex.Laurent.Series

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# The Laurent expansion of `exp (u z + v / z)`

For complex `u` and `v` the function `z ↦ exp (u z + v / z)` is holomorphic on `ℂ \ {0}`, and its
Laurent coefficients are

`expLaurentCoeff u v n = ∑ₛ u ^ (s + n⁺) v ^ (s + n⁻) / ((s + n⁺)! (s + n⁻)!)`,

with `n⁺ = max n 0` and `n⁻ = max (-n) 0`. They are obtained by multiplying the exponential
series of `u z` and of `v / z` and collecting the terms `(u z) ^ p (v / z) ^ q` with `p - q = n`.
Taking `u = x / 2`, `v = -x / 2` gives the generating function of the Bessel functions of integer
order, and the coefficients are the matrix elements of Miller's multiplier representation of the
complex group `T₃` (W. Miller, Jr., *Lie Theory and Special Functions*, Academic Press, 1968,
§3-1, (3.9)–(3.11)).

## Main statements

* `TauCeti.hasSum_expLaurentCoeff_mul_zpow`: for `z ≠ 0`,
  `∑_{n ∈ ℤ} expLaurentCoeff u v n * z ^ n = exp (u z + v / z)`; in the language of
  `TauCeti.HasLaurentSeriesOnAnnulus`, these are the Laurent coefficients of `exp (u z + v / z)` on
  `ℂ \ {0}` (`TauCeti.hasLaurentSeriesOnAnnulus_expLaurentCoeff`), so they are unique, and the
  series converges absolutely (`TauCeti.summable_norm_expLaurentCoeff_mul_zpow`).
* `TauCeti.hasSum_expLaurentCoeff_mul_expLaurentCoeff`: the coefficients of
  `exp ((u + u') z + (v + v') / z)` are the convolution of those of `exp (u z + v / z)` and
  `exp (u' z + v' / z)`.
* `TauCeti.expLaurentCoeff_neg`: exchanging `u` and `v` reflects the coefficients.
* `TauCeti.expLaurentCoeff_mul_mul_inv`: rescaling `z` by `t ≠ 0` multiplies the `n`-th
  coefficient by `t ^ n`.
* `TauCeti.expLaurentCoeff_natCast`, `TauCeti.expLaurentCoeff_neg_natCast`: for `n : ℕ` the
  coefficients are `u ^ n ₀F₁(; n + 1; u v) / n!` and `v ^ n ₀F₁(; n + 1; u v) / n!`, written with
  Mathlib's regularized `₀F₁(; c; w) / Γ(c) = regularizedHGFun 0 {c} w`.
-/

public section

open Complex Nat

namespace TauCeti

/-- The `n`-th Laurent coefficient of `z ↦ exp (u z + v / z)`:
`∑ₛ u ^ (s + n⁺) v ^ (s + n⁻) / ((s + n⁺)! (s + n⁻)!)`, where `n⁺ = max n 0` and
`n⁻ = max (-n) 0`. -/
noncomputable def expLaurentCoeff (u v : ℂ) (n : ℤ) : ℂ :=
  ∑' s : ℕ, u ^ (s + n.toNat) * v ^ (s + (-n).toNat) /
    (((s + n.toNat)! : ℂ) * ((s + (-n).toNat)! : ℂ))

/-- Unfolding `expLaurentCoeff` into its defining series. -/
theorem expLaurentCoeff_def (u v : ℂ) (n : ℤ) :
    expLaurentCoeff u v n = ∑' s : ℕ, u ^ (s + n.toNat) * v ^ (s + (-n).toNat) /
      (((s + n.toNat)! : ℂ) * ((s + (-n).toNat)! : ℂ)) := (rfl)

/-- `(n, s) ↦ (s + n⁺, s + n⁻)` enumerates `ℕ × ℕ` by the difference `n` and the minimum `s` of
the two coordinates. -/
private def diffMinEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun x := (x.2 + x.1.toNat, x.2 + (-x.1).toNat)
  invFun p := ((p.1 : ℤ) - p.2, min p.1 p.2)
  left_inv x := by ext <;> simp; omega
  right_inv p := by ext <;> simp <;> omega

/-- The term `(u z) ^ p / p! * (v / z) ^ q / q!` at `(p, q) = (s + n⁺, s + n⁻)` is the
`s`-th summand of `expLaurentCoeff u v n` times `z ^ n`. -/
private lemma pow_div_factorial_mul_pow_div_factorial (u v : ℂ) {z : ℂ} (hz : z ≠ 0) (n : ℤ)
    (s : ℕ) :
    (u * z) ^ (s + n.toNat) / ((s + n.toNat)! : ℂ) *
        ((v / z) ^ (s + (-n).toNat) / ((s + (-n).toNat)! : ℂ)) =
      u ^ (s + n.toNat) * v ^ (s + (-n).toNat) /
        (((s + n.toNat)! : ℂ) * ((s + (-n).toNat)! : ℂ)) * z ^ n := by
  have hzn : z ^ n = z ^ (s + n.toNat) / z ^ (s + (-n).toNat) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hz]
    congr 1
    push_cast
    omega
  rw [hzn, mul_pow, div_pow]
  field_simp

/-- The double series of `(u z) ^ p / p! * (v / z) ^ q / q!`, reindexed by `diffMinEquiv`, sums
to `exp (u z + v / z)`. -/
private lemma hasSum_prod (u v : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun x : ℤ × ℕ => u ^ (x.2 + x.1.toNat) * v ^ (x.2 + (-x.1).toNat) /
        (((x.2 + x.1.toNat)! : ℂ) * ((x.2 + (-x.1).toNat)! : ℂ)) * z ^ x.1)
      (exp (u * z + v / z)) := by
  set F : ℕ × ℕ → ℂ := fun p => (u * z) ^ p.1 / (p.1 ! : ℂ) * ((v / z) ^ p.2 / (p.2 ! : ℂ))
  have hF : HasSum F (exp (u * z + v / z)) := by
    rw [exp_add, exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (u * z)).mul
      (NormedSpace.expSeries_div_hasSum_exp (v / z))
      ((NormedSpace.norm_expSeries_div_summable (u * z)).mul_norm
        (NormedSpace.norm_expSeries_div_summable (v / z))).of_norm
  have hpt : ∀ x : ℤ × ℕ, F (diffMinEquiv x) = u ^ (x.2 + x.1.toNat) * v ^ (x.2 + (-x.1).toNat) /
      (((x.2 + x.1.toNat)! : ℂ) * ((x.2 + (-x.1).toNat)! : ℂ)) * z ^ x.1 :=
    fun x => pow_div_factorial_mul_pow_div_factorial u v hz x.1 x.2
  simpa only [Function.comp_def, hpt] using diffMinEquiv.hasSum_iff.2 hF

/-- The Laurent expansion of `exp (u z + v / z)` on `ℂ \ {0}`. -/
theorem hasSum_expLaurentCoeff_mul_zpow (u v : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun n : ℤ => expLaurentCoeff u v n * z ^ n) (exp (u * z + v / z)) := by
  have h := hasSum_prod u v hz
  refine h.prod_fiberwise fun n => ?_
  have hs := (summable_mul_right_iff (zpow_ne_zero n hz)).1 (h.summable.prod_factor n)
  exact hs.hasSum.mul_right _

/-- The coefficients `expLaurentCoeff u v` are the Laurent coefficients of `exp (u z + v / z)` on
the punctured plane `ℂ \ {0}`. -/
theorem hasLaurentSeriesOnAnnulus_expLaurentCoeff (u v : ℂ) :
    HasLaurentSeriesOnAnnulus (fun z => exp (u * z + v / z)) (expLaurentCoeff u v) 0 0 ⊤ := by
  refine ⟨le_rfl, by simp, fun {w} hw => ?_⟩
  have hw0 : w ≠ 0 := by simpa using hw.2
  simp only [sub_zero, smul_eq_mul]
  exact (hasSum_expLaurentCoeff_mul_zpow u v hw0).congr_fun fun n => mul_comm _ _

/-- The Laurent expansion of `exp (u z + v / z)` converges absolutely on `ℂ \ {0}`. -/
theorem summable_norm_expLaurentCoeff_mul_zpow (u v : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Summable (fun n : ℤ => ‖expLaurentCoeff u v n * z ^ n‖) := by
  simpa only [norm_mul, norm_zpow] using
    (hasLaurentSeriesOnAnnulus_expLaurentCoeff u v).summable_norm_mul_zpow (norm_pos_iff.2 hz)
      ENNReal.ofReal_lt_top

/-- Rescaling `z` by `t ≠ 0` multiplies the `n`-th Laurent coefficient of `exp (u z + v / z)` by
`t ^ n`. -/
theorem expLaurentCoeff_mul_mul_inv (u v : ℂ) {t : ℂ} (ht : t ≠ 0) (n : ℤ) :
    expLaurentCoeff (t * u) (t⁻¹ * v) n = t ^ n * expLaurentCoeff u v n := by
  rw [expLaurentCoeff_def, expLaurentCoeff_def, ← tsum_mul_left]
  congr 1
  ext s
  have htn : t ^ n = t ^ (s + n.toNat) / t ^ (s + (-n).toNat) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ ht]
    congr 1
    push_cast
    omega
  rw [htn, mul_pow, mul_pow, inv_pow]
  field_simp

/-- **Addition formula for the Laurent coefficients.** The coefficients of
`exp ((u + u') z + (v + v') / z)` are the convolution over `ℤ` of those of `exp (u z + v / z)`
and `exp (u' z + v' / z)`. -/
theorem hasSum_expLaurentCoeff_mul_expLaurentCoeff (u v u' v' : ℂ) (n : ℤ) :
    HasSum (fun m : ℤ => expLaurentCoeff u v (n - m) * expLaurentCoeff u' v' m)
      (expLaurentCoeff (u + u') (v + v') n) := by
  /- The shear `(n, m) ↦ (n - m, m)` turns the product of two series over `ℤ` into a series
  whose fibres over `n` are the convolution sums. -/
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun x => (x.1 - x.2, x.2)
      invFun := fun x => (x.1 + x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have hconv : ∀ k : ℤ, Summable fun m : ℤ =>
      expLaurentCoeff u v (k - m) * expLaurentCoeff u' v' m := fun k => by
    have h1 : ∀ a b : ℂ, Summable fun n : ℤ => ‖expLaurentCoeff a b n‖ := fun a b => by
      simpa using summable_norm_expLaurentCoeff_mul_zpow a b one_ne_zero
    simpa [e] using
      (e.summable_iff.2 (summable_mul_of_summable_norm (h1 u v) (h1 u' v'))).prod_factor k
  suffices hc : (fun k => ∑' m : ℤ, expLaurentCoeff u v (k - m) * expLaurentCoeff u' v' m) =
      expLaurentCoeff (u + u') (v + v') by
    rw [← hc]
    exact (hconv n).hasSum
  refine HasLaurentSeriesOnAnnulus.coeff_unique ⟨le_rfl, by simp, fun {w} hw => ?_⟩
    (hasLaurentSeriesOnAnnulus_expLaurentCoeff (u + u') (v + v'))
  have hw0 : w ≠ 0 := by simpa using hw.2
  simp only [sub_zero, smul_eq_mul]
  have hprod := (hasSum_expLaurentCoeff_mul_zpow u v hw0).mul
    (hasSum_expLaurentCoeff_mul_zpow u' v' hw0)
    (summable_mul_of_summable_norm (summable_norm_expLaurentCoeff_mul_zpow u v hw0)
      (summable_norm_expLaurentCoeff_mul_zpow u' v' hw0))
  rw [← exp_add, show u * w + v / w + (u' * w + v' / w) = (u + u') * w + (v + v') / w by ring,
    ← e.hasSum_iff] at hprod
  refine hprod.prod_fiberwise fun k => ?_
  have hterm : ∀ m : ℤ, expLaurentCoeff u v (k - m) * w ^ (k - m) *
      (expLaurentCoeff u' v' m * w ^ m) =
        w ^ k * (expLaurentCoeff u v (k - m) * expLaurentCoeff u' v' m) := fun m => by
    rw [show w ^ k = w ^ (k - m) * w ^ m by rw [← zpow_add₀ hw0, sub_add_cancel]]
    ring
  simpa only [Function.comp_apply, e, Equiv.coe_fn_mk, hterm] using
    (hconv k).hasSum.mul_left (w ^ k)

/-- For `n : ℕ` the `n`-th Laurent coefficient of `exp (u z + v / z)` is
`u ^ n ₀F₁(; n + 1; u v) / n!`, with the regularized `₀F₁(; c; w) / Γ(c) = regularizedHGFun 0 {c} w`
of Mathlib. -/
theorem expLaurentCoeff_natCast (u v : ℂ) (n : ℕ) :
    expLaurentCoeff u v n = u ^ n * regularizedHGFun 0 {(n : ℂ) + 1} (u * v) := by
  rw [expLaurentCoeff_def, ← ((hasSum_regularizedHGFun (by simp) (u * v)).mul_left _).tsum_eq]
  congr 1
  ext s
  rw [regularizedHGFunCoeff_zero_singleton,
    show (n : ℂ) + 1 + s = ((s + n : ℕ) : ℂ) + 1 by push_cast; ring, Gamma_nat_eq_factorial]
  simp only [Int.toNat_natCast, Int.toNat_neg_natCast, add_zero]
  field_simp
  ring

/-- Exchanging `u` and `v` reflects the Laurent coefficients of `exp (u z + v / z)`, as
`z ↦ 1 / z` exchanges `exp (u z + v / z)` and `exp (v z + u / z)`. -/
theorem expLaurentCoeff_neg (u v : ℂ) (n : ℤ) :
    expLaurentCoeff u v (-n) = expLaurentCoeff v u n := by
  rw [expLaurentCoeff_def, expLaurentCoeff_def, neg_neg]
  congr 1
  ext s
  ring

/-- For `n : ℕ` the `(-n)`-th Laurent coefficient of `exp (u z + v / z)` is
`v ^ n ₀F₁(; n + 1; u v) / n!`, with the regularized `₀F₁(; c; w) / Γ(c) = regularizedHGFun 0 {c} w`
of Mathlib. -/
theorem expLaurentCoeff_neg_natCast (u v : ℂ) (n : ℕ) :
    expLaurentCoeff u v (-n) = v ^ n * regularizedHGFun 0 {(n : ℂ) + 1} (u * v) := by
  rw [expLaurentCoeff_neg, expLaurentCoeff_natCast, mul_comm v u]

/-- At `u = v = 0` the Laurent expansion is the constant `1`. -/
@[simp]
theorem expLaurentCoeff_zero_zero (n : ℤ) :
    expLaurentCoeff 0 0 n = if n = 0 then 1 else 0 := by
  rw [expLaurentCoeff_def, tsum_eq_single 0]
  · split_ifs with hn
    · simp [hn]
    · simp [Ne.symm hn]
  · intro s hs
    simp [zero_pow (show s + n.toNat ≠ 0 by omega)]

end TauCeti
