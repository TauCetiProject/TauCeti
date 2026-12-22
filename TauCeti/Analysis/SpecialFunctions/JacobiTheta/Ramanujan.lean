/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTripleProduct
import TauCeti.Data.Int.MulPred

/-!
# Ramanujan's general theta function

Ramanujan's general theta function is the bilateral series
`f(a, b) = ∑_{n ∈ ℤ} a^{n(n+1)/2} b^{n(n-1)/2}`,
whose exponents `n(n+1)/2` and `n(n-1)/2` are natural numbers. In a normed division ring it
converges absolutely for `‖a b‖ < 1`. It is symmetric in a commutative semiring,
`f(a, b) = f(b, a)`, and `f(a, 0) = 1 + a`, `f(0, b) = 1 + b`.

With the nome `q = e^{iπτ}`, Jacobi's `θ₃(z|τ)` is `f(q e^{2iz}, q e^{-2iz})`, and in a complete
normed field Jacobi's triple product identity takes Ramanujan's form
`f(a, b) = (-a; ab)_∞ (-b; ab)_∞ (ab; ab)_∞` for `‖a b‖ < 1`, where
`(x; q)_∞ = ∏_{n ≥ 0} (1 - x qⁿ)`.

## Main definitions

* `TauCeti.ramanujanGeneralTheta`: Ramanujan's general theta function `f(a, b)`, in any
  topological semiring; outside the region of convergence it is the junk value of `tsum`.

## Main results

* `TauCeti.ramanujanGeneralTheta_comm`: `f(a, b) = f(b, a)`.
* `TauCeti.ramanujanGeneralTheta_zero_right`, `TauCeti.ramanujanGeneralTheta_zero_left`:
  `f(a, 0) = 1 + a` and `f(0, b) = 1 + b`.
* `TauCeti.summable_norm_ramanujanGeneralTheta`, `TauCeti.hasSum_ramanujanGeneralTheta`: absolute
  convergence of the series for `‖a b‖ < 1`.
* `TauCeti.jacobiThetaThree_eq_ramanujanGeneralTheta`,
  `TauCeti.jacobiTheta_eq_ramanujanGeneralTheta`:
  `θ₃(z|τ) = f(q e^{2iz}, q e^{-2iz})` and `θ₃(0|τ) = f(q, q)` with `q = e^{iπτ}`, for every `τ`
  (off the upper half-plane both sides are junk values `0`).
* `TauCeti.ramanujanGeneralTheta_eq_tprod`: Jacobi's triple product identity
  `f(a, b) = (-a; ab)_∞ (-b; ab)_∞ (ab; ab)_∞` for `‖a b‖ < 1`.

## References

* G. E. Andrews and B. C. Berndt, *Ramanujan's Lost Notebook, Part I*, Springer, 2005, Ch. 1,
  (1.1.5)–(1.1.8), p. 11, and Lemma 1.2.2, p. 13.
* D. Mumford, *Tata Lectures on Theta I*, Progress in Mathematics 28, Birkhäuser, 1983,
  Ch. I (P₁), p. 70.
* NIST *Digital Library of Mathematical Functions*, §20.11(ii), 20.11.3–20.11.4.

The definition and the identity with `θ₃` are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `DLMF/Theta/Generalizations.lean`
(`ramanujanThetaF`, `ramanujanThetaF_eq_jacobiThetaThreeTau`).
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- **Ramanujan's general theta function** `f(a, b) = ∑_{n ∈ ℤ} a^{n(n+1)/2} b^{n(n-1)/2}`, with the
natural-number exponents `n(n+1)/2` and `n(n-1)/2`. In a normed field the series converges
absolutely for `‖a b‖ < 1` (`TauCeti.summable_norm_ramanujanGeneralTheta`); otherwise the value
is the junk value of `tsum`. -/
noncomputable def ramanujanGeneralTheta {R : Type*} [Semiring R] [TopologicalSpace R] (a b : R) :
    R :=
  ∑' n : ℤ, a ^ (n * (n + 1) / 2).toNat * b ^ (n * (n - 1) / 2).toNat

/-- The defining series of Ramanujan's general theta function. -/
theorem ramanujanGeneralTheta_def {R : Type*} [Semiring R] [TopologicalSpace R] (a b : R) :
    ramanujanGeneralTheta a b =
      ∑' n : ℤ, a ^ (n * (n + 1) / 2).toNat * b ^ (n * (n - 1) / 2).toNat :=
  (rfl)

/-- The reflection `n ↦ -n` exchanges the two exponents of Ramanujan's series. -/
private theorem ramanujanGeneralTheta_term_neg {R : Type*} [CommSemiring R] (a b : R) (n : ℤ) :
    a ^ (-n * (-n + 1) / 2).toNat * b ^ (-n * (-n - 1) / 2).toNat =
      b ^ (n * (n + 1) / 2).toNat * a ^ (n * (n - 1) / 2).toNat := by
  -- `-n * (-n - 1) = n * (n + 1)` and `-n * (-n + 1) = n * (n - 1)`
  rw [mul_comm, ← neg_add', neg_add_eq_sub, ← neg_sub n 1, neg_mul_neg, neg_mul_neg]

/-- Ramanujan's general theta function is symmetric: `f(a, b) = f(b, a)`. -/
theorem ramanujanGeneralTheta_comm {R : Type*} [CommSemiring R] [TopologicalSpace R] (a b : R) :
    ramanujanGeneralTheta a b = ramanujanGeneralTheta b a := by
  rw [ramanujanGeneralTheta_def, ramanujanGeneralTheta_def, ← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun n ↦ ramanujanGeneralTheta_term_neg a b n

/-- For `b = 0` only the terms `n = 0` and `n = 1` of Ramanujan's series survive. -/
private theorem ramanujanGeneralTheta_term_zero_right {R : Type*} [Semiring R] (a : R) {n : ℤ}
    (h₀ : n ≠ 0) (h₁ : n ≠ 1) :
    a ^ (n * (n + 1) / 2).toNat * (0 : R) ^ (n * (n - 1) / 2).toNat = 0 := by
  rw [zero_pow, mul_zero]
  exact Int.toNat_eq_zero.not.2 <| not_le.2 <| lt_of_le_of_ne
    (Int.ediv_nonneg (Int.zero_le_mul_sub_one n) zero_le_two)
    (Int.mul_sub_one_ediv_two_ne_zero h₀ h₁).symm

/-- `f(a, 0) = 1 + a`: only the terms `n = 0` and `n = 1` survive. -/
@[simp]
theorem ramanujanGeneralTheta_zero_right {R : Type*} [Semiring R] [TopologicalSpace R] (a : R) :
    ramanujanGeneralTheta a 0 = 1 + a := by
  rw [ramanujanGeneralTheta_def, tsum_eq_sum (s := {0, 1}) fun n hn ↦ ?_]
  · simp
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact ramanujanGeneralTheta_term_zero_right a hn.1 hn.2

/-- For `a = 0` only the terms `n = 0` and `n = -1` of Ramanujan's series survive. -/
private theorem ramanujanGeneralTheta_term_zero_left {R : Type*} [Semiring R] (b : R) {n : ℤ}
    (h₀ : n ≠ 0) (h₁ : n ≠ -1) :
    (0 : R) ^ (n * (n + 1) / 2).toNat * b ^ (n * (n - 1) / 2).toNat = 0 := by
  have h := ramanujanGeneralTheta_term_zero_right (1 : R) (neg_ne_zero.2 h₀) (n := -n) (by omega)
  -- `-n * (-n - 1) = n * (n + 1)`
  rw [one_pow, one_mul, ← neg_add', neg_mul_neg] at h
  rw [h, zero_mul]

/-- `f(0, b) = 1 + b`: only the terms `n = 0` and `n = -1` survive. -/
@[simp]
theorem ramanujanGeneralTheta_zero_left {R : Type*} [Semiring R] [TopologicalSpace R] (b : R) :
    ramanujanGeneralTheta 0 b = 1 + b := by
  rw [ramanujanGeneralTheta_def, tsum_eq_sum (s := {0, -1}) fun n hn ↦ ?_]
  · simp
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact ramanujanGeneralTheta_term_zero_left b hn.1 hn.2

/-- For `a ≠ 0` the term `a^{n(n+1)/2} b^{n(n-1)/2}` of Ramanujan's series is
`(ab)^{n(n-1)/2} aⁿ`, with integer powers. -/
private theorem ramanujanGeneralTheta_term_eq {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (b : K)
    (n : ℤ) :
    a ^ (n * (n + 1) / 2).toNat * b ^ (n * (n - 1) / 2).toNat =
      (a * b) ^ (n * (n - 1) / 2) * a ^ n := by
  have hm : 0 ≤ n * (n - 1) / 2 := Int.ediv_nonneg (Int.zero_le_mul_sub_one n) zero_le_two
  have hp : 0 ≤ n * (n + 1) / 2 := Int.ediv_nonneg
    (by simpa using Int.zero_le_mul_sub_of_abs_le_one (δ := -1) (by norm_num) n) zero_le_two
  rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hm,
    Int.mul_add_one_ediv_two_eq, zpow_add₀ ha, mul_zpow]
  ring

/-- In a complete normed field, Jacobi's triple product identity for Ramanujan's series at
`a ≠ 0`, with the theta product `θ_{ab}(-a)` and the Euler function `∏_{n ≥ 1} (1 - (ab)ⁿ)`. -/
private theorem hasSum_ramanujanGeneralTheta_qTheta {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {a b : 𝕜} (hab : ‖a * b‖ < 1) (ha : a ≠ 0) :
    HasSum (fun n : ℤ ↦ a ^ (n * (n + 1) / 2).toNat * b ^ (n * (n - 1) / 2).toNat)
      (qTheta (a * b) (-a) * ∏' n : ℕ, (1 - (a * b) ^ (n + 1))) :=
  (hasSum_qTheta_mul_tprod_one_sub_pow hab (neg_ne_zero.2 ha)).congr_fun fun n ↦ by
    rw [ramanujanGeneralTheta_term_eq ha, mul_right_comm, ← mul_zpow, neg_one_mul, neg_neg,
      mul_comm]

section NormedDivisionRing

variable {𝕜 : Type*} [NormedDivisionRing 𝕜]

/-- **Absolute convergence of Ramanujan's series**: in a normed division ring, for `‖a b‖ < 1`,
`∑_{n ∈ ℤ} ‖a^{n(n+1)/2} b^{n(n-1)/2}‖` converges. -/
theorem summable_norm_ramanujanGeneralTheta {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    Summable fun n : ℤ ↦ ‖a ^ (n * (n + 1) / 2).toNat * b ^ (n * (n - 1) / 2).toNat‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · refine summable_of_ne_finset_zero (s := {0, -1}) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [ramanujanGeneralTheta_term_zero_left b hn.1 hn.2, norm_zero]
  · have hab' : ‖‖a‖ * ‖b‖‖ < 1 := by
      rwa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg b)), ← norm_mul]
    simpa only [norm_mul, norm_pow] using
      (hasSum_ramanujanGeneralTheta_qTheta hab' (norm_ne_zero_iff.2 ha)).summable

/-- **Ramanujan's series converges** to `f(a, b)` in a complete normed division ring for
`‖a b‖ < 1`, absolutely by `TauCeti.summable_norm_ramanujanGeneralTheta`. -/
theorem hasSum_ramanujanGeneralTheta [CompleteSpace 𝕜] {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    HasSum (fun n : ℤ ↦ a ^ (n * (n + 1) / 2).toNat * b ^ (n * (n - 1) / 2).toNat)
      (ramanujanGeneralTheta a b) :=
  (summable_norm_ramanujanGeneralTheta hab).of_norm.hasSum

end NormedDivisionRing

/-- **Jacobi's triple product identity in Ramanujan's form**: in a complete normed field, for
`‖a b‖ < 1`, `f(a, b) = (-a; ab)_∞ (-b; ab)_∞ (ab; ab)_∞`, that is,
`f(a, b) = ∏_{n ≥ 0} (1 + a (ab)ⁿ) ∏_{n ≥ 0} (1 + b (ab)ⁿ) ∏_{n ≥ 0} (1 - (ab)^{n+1})`. -/
theorem ramanujanGeneralTheta_eq_tprod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {a b : 𝕜}
    (hab : ‖a * b‖ < 1) :
    ramanujanGeneralTheta a b =
      (∏' n : ℕ, (1 + a * (a * b) ^ n)) * (∏' n : ℕ, (1 + b * (a * b) ^ n)) *
        ∏' n : ℕ, (1 - (a * b) ^ (n + 1)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [ramanujanGeneralTheta_zero_left,
      tprod_eq_mulSingle 0 (f := fun n ↦ 1 + b * (0 * b) ^ n) fun n hn ↦ by simp [hn]]
    simp
  rw [ramanujanGeneralTheta_def, (hasSum_ramanujanGeneralTheta_qTheta hab ha).tsum_eq,
    qTheta_eq_mul_tprod_mul_tprod hab, tprod_eq_zero_mul' (f := fun n ↦ 1 + a * (a * b) ^ n)
      ((multipliable_one_add_mul_pow hab (a * (a * b))).congr fun n ↦ by ring), ← mul_assoc]
  congr 2
  · rw [pow_zero, mul_one, sub_neg_eq_add]
    exact congrArg _ (tprod_congr fun n ↦ by ring)
  · exact tprod_congr fun n ↦ by field_simp; ring

/-- **`θ₃` as Ramanujan's general theta function**: `θ₃(z|τ) = f(q e^{2iz}, q e^{-2iz})` with the
nome `q = e^{iπτ}`, for every `z` and `τ` (both sides are the junk value `0` unless `0 < τ.im`). -/
theorem jacobiThetaThree_eq_ramanujanGeneralTheta (z τ : ℂ) :
    jacobiThetaThree z τ =
      ramanujanGeneralTheta (cexp (π * I * τ) * cexp (2 * I * z))
        (cexp (π * I * τ) * cexp (-(2 * I * z))) := by
  rw [ramanujanGeneralTheta_def, jacobiThetaThree_def, jacobiTheta₂]
  refine tsum_congr fun n ↦ ?_
  have hn : (2 : ℂ) * ((n * (n - 1) / 2 : ℤ) : ℂ) = n * (n - 1) := by
    exact_mod_cast Int.two_mul_mul_sub_one_ediv_two n
  have hz : 2 * π * I * n * (z / π) = 2 * I * n * z := by
    field_simp [ofReal_ne_zero.2 Real.pi_ne_zero]
  rw [ramanujanGeneralTheta_term_eq (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)), ← exp_add,
    ← exp_add, ← exp_add, ← exp_intCast_mul, ← exp_intCast_mul, ← exp_add, jacobiTheta₂_term, hz]
  congr 1
  linear_combination (-(π * I * τ)) * hn

/-- **The theta constant as Ramanujan's general theta function**: `θ₃(0|τ) = f(q, q)` with the nome
`q = e^{iπτ}`, for every `τ`. -/
theorem jacobiTheta_eq_ramanujanGeneralTheta (τ : ℂ) :
    jacobiTheta τ = ramanujanGeneralTheta (cexp (π * I * τ)) (cexp (π * I * τ)) := by
  simpa [jacobiThetaThree_zero] using jacobiThetaThree_eq_ramanujanGeneralTheta 0 τ

end TauCeti
