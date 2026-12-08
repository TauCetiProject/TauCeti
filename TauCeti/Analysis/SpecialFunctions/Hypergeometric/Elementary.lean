/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Complex.LogAddSqrt
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# Elementary closed forms of the Gauss hypergeometric function on the unit disk

This file evaluates `₂F₁` in elementary terms on the open unit disk (DLMF 15.4.1–15.4.6):

* `z F(1, 1; 2; z) = -log (1 - z)` (15.4.1);
* `2 z F(1/2, 1; 3/2; z²) = log ((1 + z) / (1 - z))` (15.4.2);
* `z F(1/2, 1; 3/2; -z²) = arctan z` (15.4.3);
* `z F(1/2, 1/2; 3/2; z²) = -i log (i z + √(1 - z²))`, the principal `arcsin z` (15.4.4);
* `z F(1/2, 1/2; 3/2; -z²) = log (z + √(1 + z²))` (15.4.5);
* `F(a, b; b; z) = (1 - z) ^ (-a)` (15.4.6),

with the principal logarithm, square root and power, and Mathlib's `Complex.arctan`. The first
five are stated multiplied by the denominator of the elementary side, so that they hold at `z = 0`
too, and then as quotients for `z ≠ 0`; at `z = 0` the hypergeometric function is `1`
(`ordinaryHypergeometric_zero`). The last is first proved for the regularized function
`𝐅 = F / Γ(b)`, for which it holds for all `b`: `𝐅(a, b; b; z) = (1 - z) ^ (-a) / Γ(b)`. For
`₂F₁` it needs `b` off the nonpositive integers: Mathlib's `₂F₁ (-m) b (-m) z` is the sum of the
first `m + 1` terms of the binomial series of `(1 - z) ^ (-b)`.

The first three come from the series `F(a, 1; a + 1; z) = ∑ a / (a + n) zⁿ`, compared with the
Taylor series of the logarithm and of the arctangent. The fifth is proved by differentiation:
both sides vanish at `0` and have derivative `(√(1 + z²))⁻¹`, by the contiguous relation
`z 𝐅'(a, b; c + 1; z) + c 𝐅(a, b; c + 1; z) = 𝐅(a, b; c; z)` and the binomial series. The second
and the fourth are the third and the fifth at `-i z` and `i z`.

## Main results

* `TauCeti.ordinaryHypergeometricCoefficient_one_add_one`,
  `TauCeti.hasSum_ordinaryHypergeometric_one_add_one`: the series of `F(a, 1; a + 1; z)`.
* `TauCeti.ordinaryHypergeometric_neg_natCast_neg_natCast`: `₂F₁ (-m) b (-m) z` as a finite sum.
* `Complex.mul_ordinaryHypergeometric_one_one_two`: DLMF 15.4.1.
* `Complex.two_mul_mul_ordinaryHypergeometric_one_half_one_three_halves_sq`: DLMF 15.4.2.
* `Complex.mul_ordinaryHypergeometric_one_half_one_three_halves_neg_sq`: DLMF 15.4.3.
* `Complex.mul_ordinaryHypergeometric_one_half_one_half_three_halves_sq`: DLMF 15.4.4.
* `Complex.mul_ordinaryHypergeometric_one_half_one_half_three_halves_neg_sq`: DLMF 15.4.5.
* `Complex.regularizedGaussHGFun_eq_one_sub_cpow_neg_div_Gamma`,
  `Complex.ordinaryHypergeometric_eq_one_sub_cpow_neg`: DLMF 15.4.6.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, 15.4.1–15.4.6.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  §2.1, p. 64.

The proofs of 15.4.1, 15.4.3 and 15.4.5 are adapted from B. Braams, `lean-DLMF`, files
`DLMF/Hypergeometric/Basic/SpecialValues.lean` and
`DLMF/Hypergeometric/Elementary/ElementaryValueTools.lean`
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open scoped Nat

namespace TauCeti

/-- The `n`-th coefficient of `₂F₁(a, 1; a + 1; ·)` is `a / (a + n)`, when `a` is none of
`0, -1, …, -n`. -/
theorem ordinaryHypergeometricCoefficient_one_add_one {K : Type*} [Field K] [CharZero K] {a : K}
    {n : ℕ} (ha : ∀ k ≤ n, a ≠ -(k : K)) :
    ordinaryHypergeometricCoefficient a 1 (a + 1) n = a / (a + n) := by
  induction n with
  | zero =>
    have h₀ : a ≠ 0 := by simpa using ha 0 le_rfl
    simp [ordinaryHypergeometricCoefficient, h₀]
  | succ n ih =>
    have han (k : ℕ) (hk : k ≤ n + 1) : a + k ≠ 0 := fun h =>
      ha k hk (eq_neg_of_add_eq_zero_left h)
    have h₁ := han n n.le_succ
    have h₂ : a + ((n : K) + 1) ≠ 0 := mod_cast han (n + 1) le_rfl
    have h₂' : a + 1 + (n : K) ≠ 0 := by rwa [add_assoc, add_comm 1]
    have h₃ : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [ordinaryHypergeometricCoefficient_add_one, ih fun k hk => ha k (hk.trans n.le_succ)]
    push_cast
    field_simp
    ring

/-- Inside the open unit ball, `₂F₁(a, 1; a + 1; x) = ∑ a / (a + n) xⁿ`, for `a` not a
nonpositive integer. -/
theorem hasSum_ordinaryHypergeometric_one_add_one {𝕂 𝔸 : Type*} [RCLike 𝕂]
    [NormedDivisionRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸] {a : 𝕂} (ha : ∀ k : ℕ, a ≠ -k)
    {x : 𝔸} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (a / (a + n)) • x ^ n) (₂F₁ a 1 (a + 1) x) := by
  simpa only [ordinaryHypergeometricCoefficient_one_add_one fun k _ => ha k] using
    hasSum_ordinaryHypergeometric a 1 (a + 1) hx

/-- With equal nonpositive integer first and third parameters, Mathlib's `₂F₁ (-m) b (-m) z` is
the sum of the first `m + 1` terms `(b)ₖ / k! zᵏ` of the binomial series of `(1 - z) ^ (-b)`. -/
theorem ordinaryHypergeometric_neg_natCast_neg_natCast {𝕂 𝔸 : Type*} [Field 𝕂] [CharZero 𝕂]
    [Ring 𝔸] [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] (m : ℕ) (b : 𝕂) (z : 𝔸) :
    ₂F₁ (-m : 𝕂) b (-m : 𝕂) z =
      ∑ k ∈ Finset.range (m + 1), ((k ! : 𝕂)⁻¹ * (ascPochhammer 𝕂 k).eval b) • z ^ k := by
  rw [ordinaryHypergeometric_neg_nat_eq_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hne : (ascPochhammer 𝕂 k).eval (-(m : 𝕂)) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨l, hl, h⟩
    have hlm : l = m := by exact_mod_cast h.trans (neg_neg (m : 𝕂))
    have := Finset.mem_range.1 hk
    omega
  congr 1
  field_simp

end TauCeti

namespace Complex

open TauCeti

/-- **DLMF 15.4.1** on the open unit disk, multiplied out: `z F(1, 1; 2; z) = -log (1 - z)`. -/
theorem mul_ordinaryHypergeometric_one_one_two {z : ℂ} (hz : ‖z‖ < 1) :
    z * ₂F₁ (1 : ℂ) 1 2 z = -log (1 - z) := by
  have h := (hasSum_ordinaryHypergeometric_one_add_one (a := (1 : ℂ))
    (ne_neg_natCast_of_re_pos (by simp)) hz).mul_left z
  rw [one_add_one_eq_two] at h
  refine h.unique ?_
  convert hasSum_taylorSeries_neg_log' hz using 1
  funext n
  rw [smul_eq_mul, pow_succ]
  ring

/-- **DLMF 15.4.1** on the open unit disk: `F(1, 1; 2; z) = -log (1 - z) / z` for `z ≠ 0`. -/
theorem ordinaryHypergeometric_one_one_two {z : ℂ} (hz : ‖z‖ < 1) (hz₀ : z ≠ 0) :
    ₂F₁ (1 : ℂ) 1 2 z = -log (1 - z) / z := by
  rw [eq_div_iff hz₀, mul_comm, mul_ordinaryHypergeometric_one_one_two hz]

/-- **DLMF 15.4.3** on the open unit disk, multiplied out:
`z F(1/2, 1; 3/2; -z²) = arctan z`. -/
theorem mul_ordinaryHypergeometric_one_half_one_three_halves_neg_sq {z : ℂ} (hz : ‖z‖ < 1) :
    z * ₂F₁ (1 / 2 : ℂ) 1 (3 / 2) (-z ^ 2) = arctan z := by
  have hz2 : ‖-z ^ 2‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
  have h := (hasSum_ordinaryHypergeometric_one_add_one (a := (1 / 2 : ℂ))
    (ne_neg_natCast_of_re_pos (by norm_num)) hz2).mul_left z
  rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num] at h
  refine h.unique ?_
  convert hasSum_arctan hz using 1
  funext n
  have hn : (2 * (n : ℂ) + 1) ≠ 0 := mod_cast (2 * n).succ_ne_zero
  have hn' : (1 + 2 * (n : ℂ)) ≠ 0 := by rwa [add_comm]
  rw [smul_eq_mul, neg_pow, ← pow_mul, pow_succ]
  push_cast
  field_simp
  ring

/-- **DLMF 15.4.3** on the open unit disk: `F(1/2, 1; 3/2; -z²) = arctan z / z` for `z ≠ 0`. -/
theorem ordinaryHypergeometric_one_half_one_three_halves_neg_sq {z : ℂ} (hz : ‖z‖ < 1)
    (hz₀ : z ≠ 0) : ₂F₁ (1 / 2 : ℂ) 1 (3 / 2) (-z ^ 2) = arctan z / z := by
  rw [eq_div_iff hz₀, mul_comm, mul_ordinaryHypergeometric_one_half_one_three_halves_neg_sq hz]

/-- **DLMF 15.4.2** on the open unit disk, multiplied out:
`2 z F(1/2, 1; 3/2; z²) = log ((1 + z) / (1 - z))`. -/
theorem two_mul_mul_ordinaryHypergeometric_one_half_one_three_halves_sq {z : ℂ} (hz : ‖z‖ < 1) :
    2 * z * ₂F₁ (1 / 2 : ℂ) 1 (3 / 2) (z ^ 2) = log ((1 + z) / (1 - z)) := by
  have h := mul_ordinaryHypergeometric_one_half_one_three_halves_neg_sq (z := -I * z)
    (by simpa using hz)
  have hI : -I * z * I = z := by linear_combination (-z) * I_sq
  have hsq : -(-I * z) ^ 2 = z ^ 2 := by linear_combination (-z ^ 2) * I_sq
  rw [arctan, hI, hsq] at h
  linear_combination (2 * I) * h +
    (2 * z * ₂F₁ (1 / 2 : ℂ) 1 (3 / 2) (z ^ 2) - log ((1 + z) / (1 - z))) * I_sq

/-- **DLMF 15.4.2** on the open unit disk:
`F(1/2, 1; 3/2; z²) = log ((1 + z) / (1 - z)) / (2 z)` for `z ≠ 0`. -/
theorem ordinaryHypergeometric_one_half_one_three_halves_sq {z : ℂ} (hz : ‖z‖ < 1)
    (hz₀ : z ≠ 0) :
    ₂F₁ (1 / 2 : ℂ) 1 (3 / 2) (z ^ 2) = log ((1 + z) / (1 - z)) / (2 * z) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hz₀), mul_comm,
    two_mul_mul_ordinaryHypergeometric_one_half_one_three_halves_sq hz]

/-- **DLMF 15.4.6** on the open unit disk, in regularized form, for all parameters:
`𝐅(a, b; b; z) = (1 - z) ^ (-a) / Γ(b)`. At a nonpositive integer `b` both sides vanish. -/
theorem regularizedGaussHGFun_eq_one_sub_cpow_neg_div_Gamma (a b : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedGaussHGFun a b b z = (1 - z) ^ (-a) / Gamma b := by
  refine (hasSum_regularizedGaussHGFun a b b hz).unique ?_
  have h := (hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := a) hz).div_const
    (Gamma b)
  rw [one_div, ← cpow_neg] at h
  convert h using 1
  funext n
  rw [coeff_regularizedGaussHGFunSeries, Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
    div_eq_mul_inv _ (Gamma b), inv_Gamma_eq_ascPochhammer_eval_mul_inv_Gamma_add_natCast b n]
  ring

/-- **DLMF 15.4.6** on the open unit disk: `F(a, b; b; z) = (1 - z) ^ (-a)` for `b` not a
nonpositive integer. -/
theorem ordinaryHypergeometric_eq_one_sub_cpow_neg (a : ℂ) {b z : ℂ} (hb : ∀ k : ℕ, b ≠ -k)
    (hz : ‖z‖ < 1) : ₂F₁ a b b z = (1 - z) ^ (-a) := by
  rw [← Gamma_mul_regularizedGaussHGFun hb,
    regularizedGaussHGFun_eq_one_sub_cpow_neg_div_Gamma a b hz,
    mul_div_cancel₀ _ (Gamma_ne_zero hb)]

/-- On the open unit disk, `w ↦ w F(1/2, 1/2; 3/2; -w²)` has derivative `(√(1 + w²))⁻¹`. -/
private theorem hasDerivAt_mul_ordinaryHypergeometric_neg_sq {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt (fun w : ℂ => w * ₂F₁ (1 / 2 : ℂ) (1 / 2) (3 / 2) (-w ^ 2))
      (sqrt (1 + w ^ 2))⁻¹ w := by
  have hu : ‖-w ^ 2‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg w) hw two_ne_zero
  have hc : ∀ k : ℕ, (3 / 2 : ℂ) ≠ -k := ne_neg_natCast_of_re_pos (by norm_num)
  have hΓ : Gamma (1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hR :=
    (analyticAt_regularizedGaussHGFun (1 / 2) (1 / 2) (3 / 2) hu).differentiableAt.hasDerivAt
  have hsq : HasDerivAt (fun w : ℂ => -w ^ 2) (-(2 * w)) w := by
    simpa using (hasDerivAt_pow 2 w).fun_neg
  have hs : (1 + w ^ 2) ^ (1 / 2 : ℂ) = sqrt (1 + w ^ 2) := by rw [sqrt, one_div]
  have h := (hasDerivAt_id' w).mul ((hR.comp w hsq).const_mul (Gamma (3 / 2)))
  -- the contiguous relation, with `𝐅(1/2, 1/2; 1/2; u) = (1 - u) ^ (-1/2) / Γ(1/2)`
  have h₁ := mul_deriv_regularizedGaussHGFun_add_mul_eq (1 / 2) (1 / 2) (1 / 2) hu
  rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num,
    regularizedGaussHGFun_eq_one_sub_cpow_neg_div_Gamma _ _ hu, sub_neg_eq_add, cpow_neg, hs,
    eq_div_iff hΓ] at h₁
  simp only [← Gamma_mul_regularizedGaussHGFun hc]
  -- `h` is for the pointwise product with a composition, which unfolds to the function here
  refine h.congr_deriv ?_
  rw [Function.comp_apply, Gamma_three_halves_eq_Gamma_one_half_div_two]
  linear_combination h₁

/-- **DLMF 15.4.5** on the open unit disk, multiplied out:
`z F(1/2, 1/2; 3/2; -z²) = log (z + √(1 + z²))`, with the principal square root and logarithm. -/
theorem mul_ordinaryHypergeometric_one_half_one_half_three_halves_neg_sq {z : ℂ} (hz : ‖z‖ < 1) :
    z * ₂F₁ (1 / 2 : ℂ) (1 / 2) (3 / 2) (-z ^ 2) = log (z + sqrt (1 + z ^ 2)) := by
  have hslit {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : 1 + w ^ 2 ∈ slitPlane :=
    mem_slitPlane_of_norm_lt_one <| by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg w) (mem_ball_zero_iff.1 hw) two_ne_zero
  have hf {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :=
    hasDerivAt_mul_ordinaryHypergeometric_neg_sq (mem_ball_zero_iff.1 hw)
  have hg {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :=
    hasDerivAt_log_add_sqrt_one_add_sq (hslit hw)
  exact Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw => (hf hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hg hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hf hw).deriv.trans (hg hw).deriv.symm) (Metric.mem_ball_self one_pos)
    (by simp) (mem_ball_zero_iff.2 hz)

/-- **DLMF 15.4.5** on the open unit disk:
`F(1/2, 1/2; 3/2; -z²) = log (z + √(1 + z²)) / z` for `z ≠ 0`. -/
theorem ordinaryHypergeometric_one_half_one_half_three_halves_neg_sq {z : ℂ} (hz : ‖z‖ < 1)
    (hz₀ : z ≠ 0) :
    ₂F₁ (1 / 2 : ℂ) (1 / 2) (3 / 2) (-z ^ 2) = log (z + sqrt (1 + z ^ 2)) / z := by
  rw [eq_div_iff hz₀, mul_comm,
    mul_ordinaryHypergeometric_one_half_one_half_three_halves_neg_sq hz]

/-- **DLMF 15.4.4** on the open unit disk, multiplied out:
`z F(1/2, 1/2; 3/2; z²) = -i log (i z + √(1 - z²))`, the principal value of `arcsin z`. -/
theorem mul_ordinaryHypergeometric_one_half_one_half_three_halves_sq {z : ℂ} (hz : ‖z‖ < 1) :
    z * ₂F₁ (1 / 2 : ℂ) (1 / 2) (3 / 2) (z ^ 2) = -I * log (I * z + sqrt (1 - z ^ 2)) := by
  have h := mul_ordinaryHypergeometric_one_half_one_half_three_halves_neg_sq (z := I * z)
    (by simpa using hz)
  have hneg : -(I * z) ^ 2 = z ^ 2 := by linear_combination (-z ^ 2) * I_sq
  have hadd : 1 + (I * z) ^ 2 = 1 - z ^ 2 := by linear_combination z ^ 2 * I_sq
  rw [hneg, hadd] at h
  linear_combination (-I) * h + z * ₂F₁ (1 / 2 : ℂ) (1 / 2) (3 / 2) (z ^ 2) * I_sq

/-- **DLMF 15.4.4** on the open unit disk:
`F(1/2, 1/2; 3/2; z²) = -i log (i z + √(1 - z²)) / z` for `z ≠ 0`. -/
theorem ordinaryHypergeometric_one_half_one_half_three_halves_sq {z : ℂ} (hz : ‖z‖ < 1)
    (hz₀ : z ≠ 0) :
    ₂F₁ (1 / 2 : ℂ) (1 / 2) (3 / 2) (z ^ 2) = -I * log (I * z + sqrt (1 - z ^ 2)) / z := by
  rw [eq_div_iff hz₀, mul_comm, mul_ordinaryHypergeometric_one_half_one_half_three_halves_sq hz]

end Complex
