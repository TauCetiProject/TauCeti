/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.Analysis.Complex.Laurent.Series

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Normed.Module.InfiniteSum
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Data.Nat.DiffMin

/-!
# The Laurent expansion of `exp (u z + v / z)`

For complex `u` and `v` the function `z ↦ exp (u z + v / z)` is holomorphic on `ℂ \ {0}`, and its
Laurent coefficients are

`expLaurentCoeff u v n = ∑ₛ u ^ (s + n⁺) v ^ (s + n⁻) / ((s + n⁺)! (s + n⁻)!)`,

with `n⁺ = max n 0` and `n⁻ = max (-n) 0`. They are obtained by multiplying the exponential
series of `u z` and of `v / z` and collecting the terms `(u z) ^ p (v / z) ^ q` with `p - q = n`.
Taking `u = x / 2`, `v = -x / 2` gives the generating function of the Bessel functions of integer
order, whose coefficients are the `J_n(x)`. The coefficients are also the matrix elements of
Miller's multiplier representation of the complex group `T₃` (W. Miller, Jr., *Lie Theory and
Special Functions*, Academic Press, 1968, §3-1, (3.9)–(3.11)).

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
  Mathlib's regularized `₀F₁(; c; w) / Γ(c) = regularizedHGFun 0 {c} w`;
  `TauCeti.expLaurentCoeff_eq_mul_regularizedHGFun` is the common form for `n : ℤ`.
* `TauCeti.expLaurentCoeff_div_two_neg_div_two`: the Laurent coefficients of
  `exp ((x / 2) (z - 1 / z))` are the Bessel functions `J_n(x)` of integer order.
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

/-- The term `(u z) ^ p / p! * (v / z) ^ q / q!` at `(p, q) = (s + n⁺, s + n⁻)` is the
`s`-th summand of `expLaurentCoeff u v n` times `z ^ n`. -/
private lemma pow_div_factorial_mul_pow_div_factorial (u v : ℂ) {z : ℂ} (hz : z ≠ 0) (n : ℤ)
    (s : ℕ) :
    (u * z) ^ (s + n.toNat) / ((s + n.toNat)! : ℂ) *
        ((v / z) ^ (s + (-n).toNat) / ((s + (-n).toNat)! : ℂ)) =
      u ^ (s + n.toNat) * v ^ (s + (-n).toNat) /
        (((s + n.toNat)! : ℂ) * ((s + (-n).toNat)! : ℂ)) * z ^ n := by
  rw [zpow_eq_pow_toNat_div hz n s, mul_pow, div_pow]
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
      (((x.2 + x.1.toNat)! : ℂ) * ((x.2 + (-x.1).toNat)! : ℂ)) * z ^ x.1 := fun x => by
    rw [diffMinEquiv_apply]
    exact pow_div_factorial_mul_pow_div_factorial u v hz x.1 x.2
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
    HasLaurentSeriesOnAnnulus (fun z => exp (u * z + v / z)) (expLaurentCoeff u v) 0 0 ⊤ :=
  hasLaurentSeriesOnAnnulus_of_hasSum fun w hw => by
    simp only [sub_zero, smul_eq_mul]
    exact (hasSum_expLaurentCoeff_mul_zpow u v hw).congr_fun fun n => mul_comm _ _

/-- The Laurent expansion of `exp (u z + v / z)` converges absolutely on `ℂ \ {0}`. -/
theorem summable_norm_expLaurentCoeff_mul_zpow (u v : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Summable (fun n : ℤ => ‖expLaurentCoeff u v n * z ^ n‖) := by
  simpa only [norm_mul, norm_zpow] using
    (hasLaurentSeriesOnAnnulus_expLaurentCoeff u v).summable_norm_mul_zpow (norm_pos_iff.2 hz)
      ENNReal.ofReal_lt_top

/-- The Laurent coefficients of `exp (u z + v / z)` are absolutely summable over `ℤ`. -/
theorem summable_norm_expLaurentCoeff (u v : ℂ) :
    Summable (fun n : ℤ => ‖expLaurentCoeff u v n‖) := by
  simpa using summable_norm_expLaurentCoeff_mul_zpow u v one_ne_zero

/-- Rescaling `z` by `t ≠ 0` multiplies the `n`-th Laurent coefficient of `exp (u z + v / z)` by
`t ^ n`. -/
theorem expLaurentCoeff_mul_mul_inv (u v : ℂ) {t : ℂ} (ht : t ≠ 0) (n : ℤ) :
    expLaurentCoeff (t * u) (t⁻¹ * v) n = t ^ n * expLaurentCoeff u v n := by
  rw [expLaurentCoeff_def, expLaurentCoeff_def, ← tsum_mul_left]
  congr 1
  ext s
  rw [zpow_eq_pow_toNat_div ht n s, mul_pow, mul_pow, inv_pow]
  field_simp

/-- **Addition formula for the Laurent coefficients.** The coefficients of
`exp ((u + u') z + (v + v') / z)` are the convolution over `ℤ` of those of `exp (u z + v / z)`
and `exp (u' z + v' / z)`. -/
theorem hasSum_expLaurentCoeff_mul_expLaurentCoeff (u v u' v' : ℂ) (n : ℤ) :
    HasSum (fun m : ℤ => expLaurentCoeff u v (n - m) * expLaurentCoeff u' v' m)
      (expLaurentCoeff (u + u') (v + v') n) := by
  have hconv : ∀ k : ℤ, Summable fun m : ℤ =>
      expLaurentCoeff u v (k - m) * expLaurentCoeff u' v' m := fun k =>
    ((summable_norm_expLaurentCoeff u' v').mul_sub_of_summable_norm
      (summable_norm_expLaurentCoeff u v) k).congr fun m => mul_comm _ _
  suffices hc : (fun k => ∑' m : ℤ, expLaurentCoeff u v (k - m) * expLaurentCoeff u' v' m) =
      expLaurentCoeff (u + u') (v + v') by
    rw [← hc]
    exact (hconv n).hasSum
  refine HasLaurentSeriesOnAnnulus.coeff_unique
    (hasLaurentSeriesOnAnnulus_of_hasSum fun w hw => ?_)
    (hasLaurentSeriesOnAnnulus_expLaurentCoeff (u + u') (v + v'))
  have h := hasSum_laurent_mul_of_summable_norm hw
    (summable_norm_expLaurentCoeff_mul_zpow u' v' hw)
    (summable_norm_expLaurentCoeff_mul_zpow u v hw)
  rw [(hasSum_expLaurentCoeff_mul_zpow u' v' hw).tsum_eq,
    (hasSum_expLaurentCoeff_mul_zpow u v hw).tsum_eq, ← exp_add,
    show u' * w + v' / w + (u * w + v / w) = (u + u') * w + (v + v') / w by ring] at h
  simp only [sub_zero, smul_eq_mul]
  simp only [mul_comm (expLaurentCoeff u' v' _)] at h
  exact h.congr_fun fun n => mul_comm _ _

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

/-- For every integer `n`, the `n`-th Laurent coefficient of `exp (u z + v / z)` is
`u ^ n⁺ v ^ n⁻ ₀F₁(; |n| + 1; u v) / |n|!`, with `n⁺ = max n 0`, `n⁻ = max (-n) 0` and the
regularized `₀F₁(; c; w) / Γ(c) = regularizedHGFun 0 {c} w` of Mathlib. -/
theorem expLaurentCoeff_eq_mul_regularizedHGFun (u v : ℂ) (n : ℤ) :
    expLaurentCoeff u v n = u ^ n.toNat * v ^ (-n).toNat *
      regularizedHGFun 0 {(n.natAbs : ℂ) + 1} (u * v) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp [expLaurentCoeff_natCast]
  · simp [expLaurentCoeff_neg_natCast]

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

/-- The Laurent coefficients of `z ↦ exp ((x / 2) (z - 1 / z))` are the Bessel functions of integer
order: `expLaurentCoeff (x / 2) (-(x / 2)) n = J_n(x)` for every `x ∈ ℂ` and `n ∈ ℤ`. -/
theorem expLaurentCoeff_div_two_neg_div_two (x : ℂ) (n : ℤ) :
    expLaurentCoeff (x / 2) (-(x / 2)) n = besselJ n x := by
  have hJ (m : ℕ) : (x / 2) ^ m * regularizedHGFun 0 {(m : ℂ) + 1} (x / 2 * -(x / 2)) =
      besselJ m x := by
    simp only [besselJ_def, cpow_natCast, mul_neg, ← sq]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [expLaurentCoeff_natCast, hJ, Int.cast_natCast]
  · rw [expLaurentCoeff_neg_natCast, Int.cast_neg, besselJ_neg_int, Int.cast_natCast, ← hJ]
    simp [neg_pow (x / 2), mul_assoc]

end TauCeti
