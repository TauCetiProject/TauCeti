/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.ArithmeticFunction.HeckeEigensequence
public import TauCeti.NumberTheory.EulerProduct.SymPower
public import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.Analysis.SpecialFunctions.Pow.EulerFactor
import TauCeti.NumberTheory.LSeries.Convergence
import TauCeti.NumberTheory.LSeries.EulerProduct
import TauCeti.NumberTheory.LSeries.Moebius
import TauCeti.NumberTheory.LucasSequence.Specializations

/-!
# The Rankin–Selberg Euler product of a Hecke eigensequence

Let `u : ℕ → R` obey the `GL₂` Hecke recurrence `u (n + 2) = P u (n + 1) - Q u n` with
`u 0 = 1` and `u 1 = P`, so that `u n = lucasU P Q (n + 1)`. For the Hecke eigenvalues
`u n = a(pⁿ)` of a cusp form at a prime `p`, the parameters are `P = a(p)` and the second Euler
coefficient `Q`. The generating function of the squares `u n ^ 2` is rational
(`TauCeti.mk_lucasU_succ_sq_mul_eq`):

`(1 - (P² - Q) X + Q (P² - Q) X² - Q³ X³) ∑ₙ u n ² Xⁿ = 1 + Q X`.

If `P = α + β` and `Q = α β`, the cubic factor is the symmetric square Euler factor
`(1 - α² X)(1 - α β X)(1 - β² X)` (`TauCeti.symPowerEulerFactor_two`). This is the local
Rankin–Selberg identity behind `∑ a(n)² n^(-s) = ζ(s) L(s, Sym² f) / ζ(2 s)` in the unitary
normalization `Q = 1`, where the right side is `1 + X = (1 - X²) / (1 - X)`.

For two Lucas sequences `u n = lucasU (α + β) (α β) (n + 1)` and
`v n = lucasU (γ + δ) (γ δ) (n + 1)`, the generating function of the termwise product `u n * v n`
obeys the degree-four local Rankin–Selberg identity
(`TauCeti.mk_lucasU_succ_mul_lucasU_succ_mul_eq`):

`(1 - α γ X)(1 - α δ X)(1 - β γ X)(1 - β δ X) ∑ₙ u n v n Xⁿ = 1 - α β γ δ X²`.

Over a normed field, absolute convergence of `∑ₙ u n ² xⁿ` forces `‖α‖² ‖x‖ < 1` and
`‖β‖² ‖x‖ < 1` (`TauCeti.norm_sq_mul_norm_lt_one_of_summable_lucasU_succ_sq`). Taking
`(γ, δ) = (conj α, conj β)` over `ℂ` at real `x ≥ 0` with `‖α‖² x < 1` and `‖β‖² x < 1`, the
quartic factor is a positive real number whose reciprocal has logarithm
`∑_{r ≥ 1} ‖αʳ + βʳ‖² xʳ / r`
(`TauCeti.hasSum_norm_sq_pow_add_pow_div_mul_pow_log_inv_rankinSelbergEulerFactor`),
bounding `‖α + β‖² x` directly from above.

The identity holds over every commutative ring. Evaluated at a point `x` of a complete normed
commutative ring at which `∑ₙ u n ² xⁿ` converges absolutely, it gives
`symPowerEulerFactor 2 α β x * ∑' n, u n ^ 2 * x ^ n = 1 + α β x`. Over a normed field the
convergence forces `‖α β x‖ < 1`, so neither side vanishes.

For a normalized Hecke eigensequence `a` with second Euler coefficients `e`
(`TauCeti.IsHeckeEigensequence`) and `α p + β p = a p`, `α p * β p = e p`, the local identities
assemble to the Euler product
`∑ a(n)² n^(-s) = ∏ₚ (1 + e p * p^(-s)) / symPowerEulerFactor 2 (α p) (β p) (p^(-s))`
wherever the left side converges absolutely. When `e = 1`, dividing by the Euler product
`∏ₚ (1 + p^(-s))` of `∑ μ(n)² n^(-s) = ζ(s) / ζ(2 s)` gives, for `Re s > 1`,
`∑ a(n)² n^(-s) = ζ(s) A(s) / ζ(2 s)`, where
`A(s) = ∏ₚ (symPowerEulerFactor 2 (α p) (β p) (p^(-s)))⁻¹`.
The two-sequence identity applied to `a` and `conj a` similarly yields the self-pair Euler product
`∑ ‖a(n)‖² n^(-s) = ∏ₚ (1 - ‖e p‖² p^(-2 s)) / R_p(p^(-s))`, where
`R_p(x) = rankinSelbergEulerFactor (α p) (β p) (conj (α p)) (conj (β p)) x`.

## Main definitions

* `TauCeti.rankinSelbergEulerFactor`: the quartic Rankin–Selberg Euler factor
  `(1 - α γ x)(1 - α δ x)(1 - β γ x)(1 - β δ x)`.
* `TauCeti.rankinSelbergEulerPolynomial`: the same factor as a polynomial in `x`.

## Main results

* `TauCeti.mk_lucasU_succ_sq_mul_symPowerEulerPolynomial_two`: the generating function identity
  with the symmetric square Euler polynomial of `α` and `β`.
* `TauCeti.symPowerEulerFactor_two_mul_tsum_lucasU_succ_sq`: its evaluation at a point of
  absolute convergence.
* `TauCeti.norm_mul_lt_one_of_summable_lucasU_succ_sq`: convergence at `x` forces `‖Q x‖ < 1`.
* `TauCeti.norm_sq_mul_norm_lt_one_of_summable_lucasU_succ_sq`: convergence at `x` forces
  `‖α‖² ‖x‖ < 1` and `‖β‖² ‖x‖ < 1`.
* `TauCeti.mk_lucasU_succ_mul_lucasU_succ_mul_eq`,
  `TauCeti.mk_lucasU_succ_mul_lucasU_succ_mul_rankinSelbergEulerPolynomial`, and
  `TauCeti.rankinSelbergEulerFactor_mul_tsum_lucasU_succ_mul`: the two-sequence local
  Rankin–Selberg identity, formally and at a point of absolute convergence.
* `TauCeti.hasSum_norm_sq_pow_add_pow_div_mul_pow_log_inv_rankinSelbergEulerFactor` and
  `TauCeti.norm_sq_add_mul_le_log_inv_rankinSelbergEulerFactor`: the real logarithm expansion of
  the self-pair Euler factor and its first-term lower bound `‖α + β‖² x`.
* `TauCeti.IsHeckeEigensequence.mk_apply_prime_pow_sq_mul_symPowerEulerPolynomial_two` and
  `TauCeti.IsHeckeEigensequence.symPowerEulerFactor_two_mul_tsum_apply_prime_pow_sq`: the local
  identities along the powers of a prime.
* `TauCeti.IsHeckeEigensequence.LSeries_sq_eulerProduct_hasProd`: the Euler product of
  `∑ a(n)² n^(-s)`.
* `TauCeti.IsHeckeEigensequence.LSeries_norm_sq_eulerProduct_hasProd`: the self-pair Euler
  product of `∑ ‖a(n)‖² n^(-s)`.
* `TauCeti.IsHeckeEigensequence.hasProd_inv_symPowerEulerFactor_two` and
  `TauCeti.IsHeckeEigensequence.LSeries_sq_eq_riemannZeta_mul_tprod_div`: for `e = 1`, convergence
  of the symmetric square Euler product and `∑ a(n)² n^(-s) = ζ(s) A(s) / ζ(2 s)`.

## References

* R. A. Rankin, *Contributions to the theory of Ramanujan's function τ(n) and similar arithmetical
  functions. I.*, Proc. Cambridge Philos. Soc. **35** (1939), 351–356.
* R. Holowinsky and K. Soundararajan, *Mass equidistribution for Hecke eigenforms*, Ann. of Math.
  **172** (2010), §2, p. 1523, the display before (2.1), for the Euler product of `L(s, sym² f)`.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. ÉNS (4) **7** (1974),
  507–530, §5.2, for the self-pair Euler product and its logarithm.
-/

public section

open Filter PowerSeries Topology
open scoped ComplexConjugate

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- **The local Rankin–Selberg identity for the symmetric square.** For `P = α + β` and
`Q = α β`, the cubic factor of `TauCeti.mk_lucasU_succ_sq_mul_eq` is the symmetric square Euler
polynomial `(1 - α² X)(1 - α β X)(1 - β² X)`:
`(∑ₙ lucasU P Q (n + 1) ² Xⁿ) (1 - α² X)(1 - α β X)(1 - β² X) = 1 + α β X`. -/
theorem mk_lucasU_succ_sq_mul_symPowerEulerPolynomial_two (α β : R) :
    mk (fun n ↦ lucasU (α + β) (α * β) (n + 1) ^ 2) * (symPowerEulerPolynomial 2 α β : R⟦X⟧) =
      1 + C (α * β) * X := by
  rw [← mk_lucasU_succ_sq_mul_eq, symPowerEulerPolynomial_eq_symPowerEulerFactor,
    symPowerEulerFactor_two]
  congr 1
  simp only [← Polynomial.C_add, ← Polynomial.C_mul, ← Polynomial.C_pow, ← Polynomial.C_sub,
    Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]

/-- **The local Rankin–Selberg identity at a point.** Let `x` be a point of a complete normed
commutative ring at which the series `∑ₙ lucasU (α + β) (α β) (n + 1) ² xⁿ` converges absolutely.
Then its sum times the symmetric square Euler factor `(1 - α² x)(1 - α β x)(1 - β² x)` is
`1 + α β x`. -/
theorem symPowerEulerFactor_two_mul_tsum_lucasU_succ_sq {A : Type*} [NormedCommRing A]
    [CompleteSpace A] {α β x : A}
    (h : Summable fun n ↦ ‖lucasU (α + β) (α * β) (n + 1) ^ 2 * x ^ n‖) :
    symPowerEulerFactor 2 α β x * ∑' n, lucasU (α + β) (α * β) (n + 1) ^ 2 * x ^ n =
      1 + α * β * x := by
  have hF : Summable fun n ↦
      ‖coeff n (mk fun n ↦ lucasU (α + β) (α * β) (n + 1) ^ 2) • x ^ n‖ := by
    simpa only [coeff_mk, smul_eq_mul] using h
  have key := congrArg (evalAt · x) (mk_lucasU_succ_sq_mul_symPowerEulerPolynomial_two α β)
  have hrhs : (1 + C (α * β) * X : A⟦X⟧) =
      ((1 + Polynomial.C (α * β) * Polynomial.X : Polynomial A) : A⟦X⟧) := by
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_C,
      Polynomial.coe_X]
  rw [evalAt_mul_of_summable_norm hF (summable_norm_coeff_coe_smul_pow _ x), evalAt_coe,
    hrhs, evalAt_coe, Polynomial.coe_aeval_eq_eval,
    eval_symPowerEulerPolynomial, evalAt_def] at key
  simpa [mul_comm, smul_eq_mul] using key

/-- If the series `∑ₙ lucasU P Q (n + 1) ² xⁿ` converges absolutely at a point `x` of a normed
field, then `‖Q x‖ < 1`. -/
theorem norm_mul_lt_one_of_summable_lucasU_succ_sq {K : Type*} [NormedField K] {P Q x : K}
    (h : Summable fun n ↦ ‖lucasU P Q (n + 1) ^ 2 * x ^ n‖) : ‖Q * x‖ < 1 := by
  set v : ℕ → ℝ := fun n ↦ ‖lucasU P Q (n + 1) ^ 2 * x ^ n‖ with hv
  have h₀ := h.tendsto_atTop_zero
  -- By Cassini's identity `(Q x) ^ (n + 1)` is a combination of three consecutive terms.
  have hle (n : ℕ) : ‖(Q * x) ^ (n + 1)‖ ≤ v (n + 1) + (v (n + 2) + v n) := by
    have hsplit : (Q * x) ^ (n + 1) = lucasU P Q (n + 2) ^ 2 * x ^ (n + 1) -
        lucasU P Q (n + 3) * lucasU P Q (n + 1) * x ^ (n + 1) := by
      rw [mul_pow, ← lucasU_succ_sq_sub_mul P Q (n + 1)]
      ring
    have hsq : ‖lucasU P Q (n + 3) * lucasU P Q (n + 1) * x ^ (n + 1)‖ ^ 2 = v (n + 2) * v n := by
      simp only [hv, ← norm_pow, ← norm_mul]
      congr 1
      ring
    rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add_right (abs_le_of_sq_le_sq' ?_ ?_).2 _)
    · rw [hsq]
      nlinarith [norm_nonneg (lucasU P Q (n + 3) ^ 2 * x ^ (n + 2)),
        norm_nonneg (lucasU P Q (n + 1) ^ 2 * x ^ n)]
    · positivity
  have hlim : Tendsto (fun n ↦ v (n + 1) + (v (n + 2) + v n)) atTop (𝓝 0) := by
    simpa using ((tendsto_add_atTop_iff_nat 1).2 h₀).add
      (((tendsto_add_atTop_iff_nat 2).2 h₀).add h₀)
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1
    ((tendsto_add_atTop_iff_nat 1).1 (squeeze_zero_norm hle hlim))

/-- When `‖b‖ < ‖a‖`, absolute convergence of `∑ₙ lucasU (a + b) (a b) (n + 1)² xⁿ` forces
`‖a‖² ‖x‖ < 1`. -/
private theorem norm_sq_mul_norm_lt_one_of_norm_lt {K : Type*} [NormedField K]
    {a b x : K} (hba : ‖b‖ < ‖a‖)
    (hsum : Summable fun n ↦ ‖lucasU (a + b) (a * b) (n + 1) ^ 2 * x ^ n‖) :
    ‖a‖ ^ 2 * ‖x‖ < 1 := by
  have ha0 : 0 < ‖a‖ := (norm_nonneg b).trans_lt hba
  have hab : a - b ≠ 0 := sub_ne_zero.mpr fun heq ↦ by simp [heq] at hba
  set c : ℝ := ‖a‖ * (1 - ‖b‖ / ‖a‖) / ‖a - b‖ with hc_def
  have hc : 0 < c :=
    div_pos (mul_pos ha0 (sub_pos.mpr ((div_lt_one ha0).mpr hba))) (norm_pos_iff.mpr hab)
  have hlow (n : ℕ) : c ^ 2 * (‖a‖ ^ 2 * ‖x‖) ^ n ≤
      ‖lucasU (a + b) (a * b) (n + 1) ^ 2 * x ^ n‖ := by
    have hbin := congrArg norm (lucasU_add_mul_mul_sub a b (n + 1))
    rw [norm_mul] at hbin
    have hpow : (‖b‖ / ‖a‖) ^ (n + 1) ≤ ‖b‖ / ‖a‖ :=
      pow_le_of_le_one (by positivity) ((div_le_one ha0).mpr hba.le) (Nat.succ_ne_zero n)
    have hdiff : ‖a‖ ^ (n + 1) * (1 - ‖b‖ / ‖a‖) ≤ ‖a ^ (n + 1) - b ^ (n + 1)‖ := by
      have h1 : ‖a‖ ^ (n + 1) - ‖b‖ ^ (n + 1) ≤ ‖a ^ (n + 1) - b ^ (n + 1)‖ := by
        simpa [norm_pow] using norm_sub_norm_le (a ^ (n + 1)) (b ^ (n + 1))
      have h2 : ‖b‖ ^ (n + 1) ≤ ‖a‖ ^ (n + 1) * (‖b‖ / ‖a‖) := by
        calc ‖b‖ ^ (n + 1) = (‖b‖ / ‖a‖) ^ (n + 1) * ‖a‖ ^ (n + 1) := by
              rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ ha0.ne')]
          _ ≤ (‖b‖ / ‖a‖) * ‖a‖ ^ (n + 1) :=
              mul_le_mul_of_nonneg_right hpow (pow_nonneg ha0.le _)
          _ = ‖a‖ ^ (n + 1) * (‖b‖ / ‖a‖) := mul_comm _ _
      linarith
    have hlu : c * ‖a‖ ^ n ≤ ‖lucasU (a + b) (a * b) (n + 1)‖ := by
      rw [hc_def, div_mul_eq_mul_div, div_le_iff₀ (norm_pos_iff.mpr hab), hbin]
      calc ‖a‖ * (1 - ‖b‖ / ‖a‖) * ‖a‖ ^ n = ‖a‖ ^ (n + 1) * (1 - ‖b‖ / ‖a‖) := by
            rw [pow_succ']; ring
        _ ≤ ‖a ^ (n + 1) - b ^ (n + 1)‖ := hdiff
    rw [norm_mul, norm_pow, norm_pow, mul_pow, ← mul_assoc, pow_right_comm, ← mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hlu 2) (pow_nonneg (norm_nonneg x) n)
  have h0 : Tendsto (fun n ↦ c ^ 2 * (‖a‖ ^ 2 * ‖x‖) ^ n) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ by positivity) hlow hsum.tendsto_atTop_zero
  have hlim : Tendsto (fun n ↦ (‖a‖ ^ 2 * ‖x‖) ^ n) atTop (𝓝 0) := by
    convert h0.const_mul (c ^ 2)⁻¹ using 1
    · funext n; rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hc.ne')]
    · simp
  have hnorm := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hlim
  rwa [Real.norm_of_nonneg (by positivity)] at hnorm

/-- **Spectral radius bound for a Lucas sequence.** Over a normed field, if
`∑ₙ lucasU (α + β) (α β) (n + 1)² xⁿ` converges absolutely, then `‖α‖² ‖x‖ < 1` and
`‖β‖² ‖x‖ < 1`. -/
theorem norm_sq_mul_norm_lt_one_of_summable_lucasU_succ_sq {K : Type*} [NormedField K]
    {α β x : K}
    (h : Summable fun n ↦ ‖lucasU (α + β) (α * β) (n + 1) ^ 2 * x ^ n‖) :
    ‖α‖ ^ 2 * ‖x‖ < 1 ∧ ‖β‖ ^ 2 * ‖x‖ < 1 := by
  rcases lt_trichotomy ‖α‖ ‖β‖ with hlt | heq | hgt
  · have hβ : ‖β‖ ^ 2 * ‖x‖ < 1 :=
      norm_sq_mul_norm_lt_one_of_norm_lt hlt (by simpa [add_comm, mul_comm] using h)
    exact ⟨(mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg α, norm_nonneg β])
      hlt.le) (norm_nonneg x)).trans_lt hβ, hβ⟩
  · have hprod := norm_mul_lt_one_of_summable_lucasU_succ_sq h
    rw [norm_mul, norm_mul, heq, ← sq] at hprod
    exact ⟨by simpa [heq] using hprod, hprod⟩
  · have hα : ‖α‖ ^ 2 * ‖x‖ < 1 := norm_sq_mul_norm_lt_one_of_norm_lt hgt h
    exact ⟨hα, (mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg α, norm_nonneg β])
      hgt.le) (norm_nonneg x)).trans_lt hα⟩

/-! ### Two-sequence Rankin–Selberg identity and self-pair Euler factor -/

/-- The **quartic Rankin–Selberg Euler factor** for two pairs of `GL₂` Satake parameters
`(α, β)` and `(γ, δ)`: `(1 - α γ x)(1 - α δ x)(1 - β γ x)(1 - β δ x)`. -/
def rankinSelbergEulerFactor (α β γ δ x : R) : R :=
  (1 - α * γ * x) * (1 - α * δ * x) * (1 - β * γ * x) * (1 - β * δ * x)

/-- The defining product of `rankinSelbergEulerFactor`. -/
theorem rankinSelbergEulerFactor_def (α β γ δ x : R) :
    rankinSelbergEulerFactor α β γ δ x =
      (1 - α * γ * x) * (1 - α * δ * x) * (1 - β * γ * x) * (1 - β * δ * x) := (rfl)

/-- At `x = 0` the Rankin–Selberg Euler factor is `1`. -/
@[simp]
theorem rankinSelbergEulerFactor_zero_right (α β γ δ : R) :
    rankinSelbergEulerFactor α β γ δ 0 = 1 := by
  simp [rankinSelbergEulerFactor_def]

/-- Symmetry in the first pair of Satake parameters. -/
theorem rankinSelbergEulerFactor_comm_left (α β γ δ x : R) :
    rankinSelbergEulerFactor α β γ δ x = rankinSelbergEulerFactor β α γ δ x := by
  simp only [rankinSelbergEulerFactor_def]; ring

/-- Symmetry in the second pair of Satake parameters. -/
theorem rankinSelbergEulerFactor_comm_right (α β γ δ x : R) :
    rankinSelbergEulerFactor α β γ δ x = rankinSelbergEulerFactor α β δ γ x := by
  simp only [rankinSelbergEulerFactor_def]; ring

/-- When `β = 0` and `δ = 0` (the bad-prime case), the quartic factor reduces to `1 - α γ x`. -/
@[simp]
theorem rankinSelbergEulerFactor_zero_zero (α γ x : R) :
    rankinSelbergEulerFactor α 0 γ 0 x = 1 - α * γ * x := by
  simp [rankinSelbergEulerFactor_def]

/-- Expansion of the quartic Rankin–Selberg Euler factor in terms of the sums and products of the
two pairs of Satake parameters. -/
theorem rankinSelbergEulerFactor_eq_expanded (α β γ δ x : R) :
    rankinSelbergEulerFactor α β γ δ x =
      1 - (α + β) * (γ + δ) * x +
        (α * β * (γ + δ) ^ 2 + γ * δ * (α + β) ^ 2 - 2 * α * β * γ * δ) * x ^ 2 -
        α * β * γ * δ * (α + β) * (γ + δ) * x ^ 3 +
        (α * β * γ * δ) ^ 2 * x ^ 4 := by
  simp only [rankinSelbergEulerFactor_def]; ring

/-- The quartic Rankin–Selberg Euler factor depends only on the sums and products of the two
pairs of Satake parameters. -/
theorem rankinSelbergEulerFactor_eq_of_add_eq_of_mul_eq {α β α' β' γ δ γ' δ' : R}
    (hs₁ : α + β = α' + β') (hp₁ : α * β = α' * β')
    (hs₂ : γ + δ = γ' + δ') (hp₂ : γ * δ = γ' * δ') (x : R) :
    rankinSelbergEulerFactor α β γ δ x = rankinSelbergEulerFactor α' β' γ' δ' x := by
  rw [rankinSelbergEulerFactor_eq_expanded, rankinSelbergEulerFactor_eq_expanded]
  have h1 : 2 * α * β * γ * δ = 2 * (α * β) * (γ * δ) := by ring
  have h2 : 2 * α' * β' * γ' * δ' = 2 * (α' * β') * (γ' * δ') := by ring
  have h3 : α * β * γ * δ = (α * β) * (γ * δ) := by ring
  have h4 : α' * β' * γ' * δ' = (α' * β') * (γ' * δ') := by ring
  rw [h1, h2, h3, h4, hs₁, hp₁, hs₂, hp₂]

/-- The quartic Rankin–Selberg Euler factor as a polynomial in `X`. -/
noncomputable def rankinSelbergEulerPolynomial (α β γ δ : R) : Polynomial R :=
  (1 - Polynomial.C (α * γ) * Polynomial.X) * (1 - Polynomial.C (α * δ) * Polynomial.X) *
    (1 - Polynomial.C (β * γ) * Polynomial.X) * (1 - Polynomial.C (β * δ) * Polynomial.X)

/-- Evaluating `rankinSelbergEulerPolynomial` gives `rankinSelbergEulerFactor`. -/
@[simp]
theorem eval_rankinSelbergEulerPolynomial (α β γ δ x : R) :
    (rankinSelbergEulerPolynomial α β γ δ).eval x = rankinSelbergEulerFactor α β γ δ x := by
  simp [rankinSelbergEulerPolynomial, rankinSelbergEulerFactor_def]

/-- **Generating function of the termwise product of two Lucas sequences.** For
`u n = lucasU P₁ Q₁ (n + 1)` and `v n = lucasU P₂ Q₂ (n + 1)`,
`(∑ₙ u n v n Xⁿ)(1 - P₁ P₂ X + (Q₁ P₂² + Q₂ P₁² - 2 Q₁ Q₂) X² - Q₁ Q₂ P₁ P₂ X³ + (Q₁ Q₂)² X⁴)
  = 1 - Q₁ Q₂ X²` in `R⟦X⟧`. -/
theorem mk_lucasU_succ_mul_lucasU_succ_mul_eq (P₁ Q₁ P₂ Q₂ : R) :
    mk (fun n ↦ lucasU P₁ Q₁ (n + 1) * lucasU P₂ Q₂ (n + 1)) *
        (1 - C (P₁ * P₂) * X + C (Q₁ * P₂ ^ 2 + Q₂ * P₁ ^ 2 - 2 * Q₁ * Q₂) * X ^ 2 -
          C (Q₁ * Q₂ * P₁ * P₂) * X ^ 3 + C ((Q₁ * Q₂) ^ 2) * X ^ 4) =
      1 - C (Q₁ * Q₂) * X ^ 2 := by
  set F := mk fun n ↦ lucasU P₁ Q₁ (n + 1) * lucasU P₂ Q₂ (n + 1)
  set c₁ := P₁ * P₂
  set c₂ := Q₁ * P₂ ^ 2 + Q₂ * P₁ ^ 2 - 2 * Q₁ * Q₂
  set c₃ := Q₁ * Q₂ * P₁ * P₂
  set c₄ := (Q₁ * Q₂) ^ 2
  have hF : F * (1 - C c₁ * X + C c₂ * X ^ 2 - C c₃ * X ^ 3 + C c₄ * X ^ 4) =
      F - C c₁ * (F * X ^ 1) + C c₂ * (F * X ^ 2) - C c₃ * (F * X ^ 3) + C c₄ * (F * X ^ 4) := by
    ring
  rw [hF]
  ext n
  simp only [F, map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_one]
  rcases n with _ | _ | _ | _ | m <;>
    simp [c₁, c₂, c₃, c₄, lucasU_add_two] <;> ring

/-- **The two-sequence local Rankin–Selberg identity, formally.** In `R⟦X⟧`,
`(∑ₙ lucasU (α + β) (α β) (n + 1) * lucasU (γ + δ) (γ δ) (n + 1) Xⁿ) *
  rankinSelbergEulerPolynomial α β γ δ = 1 - α β γ δ X²`. -/
theorem mk_lucasU_succ_mul_lucasU_succ_mul_rankinSelbergEulerPolynomial (α β γ δ : R) :
    mk (fun n ↦ lucasU (α + β) (α * β) (n + 1) * lucasU (γ + δ) (γ * δ) (n + 1)) *
        (rankinSelbergEulerPolynomial α β γ δ : R⟦X⟧) =
      1 - C (α * β * γ * δ) * X ^ 2 := by
  have hpoly : (rankinSelbergEulerPolynomial α β γ δ : R⟦X⟧) =
      1 - C ((α + β) * (γ + δ)) * X +
        C (α * β * (γ + δ) ^ 2 + γ * δ * (α + β) ^ 2 - 2 * (α * β) * (γ * δ)) * X ^ 2 -
        C (α * β * (γ * δ) * (α + β) * (γ + δ)) * X ^ 3 + C ((α * β * (γ * δ)) ^ 2) * X ^ 4 := by
    simp only [rankinSelbergEulerPolynomial, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X, map_add, map_mul, map_sub, map_pow,
      map_ofNat]
    ring
  rw [hpoly]
  simpa only [mul_assoc] using mk_lucasU_succ_mul_lucasU_succ_mul_eq (α + β) (α * β) (γ + δ) (γ * δ)

/-- **The two-sequence local Rankin–Selberg identity at a point.** In a complete normed
commutative ring `A`, if `∑ₙ u n v n xⁿ` converges absolutely, then multiplying its sum by
`rankinSelbergEulerFactor α β γ δ x` yields `1 - α β γ δ x²`. -/
theorem rankinSelbergEulerFactor_mul_tsum_lucasU_succ_mul {A : Type*} [NormedCommRing A]
    [CompleteSpace A] {α β γ δ x : A}
    (h : Summable fun n ↦
      ‖lucasU (α + β) (α * β) (n + 1) * lucasU (γ + δ) (γ * δ) (n + 1) * x ^ n‖) :
    rankinSelbergEulerFactor α β γ δ x *
        ∑' n, lucasU (α + β) (α * β) (n + 1) * lucasU (γ + δ) (γ * δ) (n + 1) * x ^ n =
      1 - α * β * γ * δ * x ^ 2 := by
  have hF : Summable fun n ↦
      ‖coeff n (mk fun n ↦ lucasU (α + β) (α * β) (n + 1) * lucasU (γ + δ) (γ * δ) (n + 1)) •
        x ^ n‖ := by
    simpa only [coeff_mk, smul_eq_mul] using h
  have key := congrArg (evalAt · x)
    (mk_lucasU_succ_mul_lucasU_succ_mul_rankinSelbergEulerPolynomial α β γ δ)
  have hrhs : (1 - C (α * β * γ * δ) * X ^ 2 : A⟦X⟧) =
      ((1 - Polynomial.C (α * β * γ * δ) * Polynomial.X ^ 2 : Polynomial A) : A⟦X⟧) := by
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_one,
      Polynomial.coe_C, Polynomial.coe_X]
  rw [evalAt_mul_of_summable_norm hF (summable_norm_coeff_coe_smul_pow _ x), evalAt_coe,
    hrhs, evalAt_coe, Polynomial.coe_aeval_eq_eval, eval_rankinSelbergEulerPolynomial,
    evalAt_def] at key
  simpa [mul_comm, smul_eq_mul] using key

/-- At a real point `x`, the self-pair Rankin–Selberg Euler factor with conjugate parameters
`(conj α, conj β)` is the real number `(1 - ‖α‖² x)(1 - ‖β‖² x) ‖1 - α conj β x‖²`. -/
theorem rankinSelbergEulerFactor_conj_ofReal (α β : ℂ) (x : ℝ) :
    rankinSelbergEulerFactor α β (conj α) (conj β) (x : ℂ) =
      (((1 - ‖α‖ ^ 2 * x) * (1 - ‖β‖ ^ 2 * x) * ‖1 - α * conj β * (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : 1 - α * conj α * (x : ℂ) = ((1 - ‖α‖ ^ 2 * x : ℝ) : ℂ) := by
    rw [Complex.mul_conj', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_pow]
  have h2 : 1 - β * conj β * (x : ℂ) = ((1 - ‖β‖ ^ 2 * x : ℝ) : ℂ) := by
    rw [Complex.mul_conj', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_pow]
  have h3 : (1 - α * conj β * (x : ℂ)) * (1 - β * conj α * (x : ℂ)) =
      ((‖1 - α * conj β * (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    have hconj : 1 - β * conj α * (x : ℂ) = conj (1 - α * conj β * (x : ℂ)) := by
      simp [mul_comm]
    rw [hconj, Complex.mul_conj', Complex.ofReal_pow]
  rw [rankinSelbergEulerFactor_def]
  calc (1 - α * conj α * (x : ℂ)) * (1 - α * conj β * (x : ℂ)) *
          (1 - β * conj α * (x : ℂ)) * (1 - β * conj β * (x : ℂ))
      = (1 - α * conj α * (x : ℂ)) * (1 - β * conj β * (x : ℂ)) *
          ((1 - α * conj β * (x : ℂ)) * (1 - β * conj α * (x : ℂ))) := by ring
    _ = (((1 - ‖α‖ ^ 2 * x) * (1 - ‖β‖ ^ 2 * x) *
          ‖1 - α * conj β * (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [h1, h2, h3]
        push_cast
        rfl

/-- If `‖α‖² ‖z‖ < 1` and `‖β‖² ‖z‖ < 1`, then the cross term `α * conj β * z` also has norm
strictly less than `1`. -/
private theorem norm_mul_conj_mul_lt_one {α β z : ℂ}
    (hα : ‖α‖ ^ 2 * ‖z‖ < 1) (hβ : ‖β‖ ^ 2 * ‖z‖ < 1) :
    ‖α * conj β * z‖ < 1 := by
  rw [norm_mul, norm_mul, Complex.norm_conj]
  have ham : ‖α‖ * ‖β‖ ≤ max (‖α‖ ^ 2) (‖β‖ ^ 2) := by
    rcases le_total ‖α‖ ‖β‖ with h | h
    · exact (mul_le_mul_of_nonneg_right h (norm_nonneg β)).trans
        (by rw [← sq]; exact le_max_right (‖α‖ ^ 2) (‖β‖ ^ 2))
    · exact (mul_le_mul_of_nonneg_left h (norm_nonneg α)).trans
        (by rw [← sq]; exact le_max_left (‖α‖ ^ 2) (‖β‖ ^ 2))
  calc ‖α‖ * ‖β‖ * ‖z‖ ≤ max (‖α‖ ^ 2) (‖β‖ ^ 2) * ‖z‖ :=
        mul_le_mul_of_nonneg_right ham (norm_nonneg z)
    _ = max (‖α‖ ^ 2 * ‖z‖) (‖β‖ ^ 2 * ‖z‖) := max_mul_of_nonneg (‖α‖ ^ 2) (‖β‖ ^ 2) (norm_nonneg z)
    _ < 1 := max_lt hα hβ

/-- Whenever `‖α‖² ‖z‖ < 1` and `‖β‖² ‖z‖ < 1`, the self-pair Rankin–Selberg Euler factor at `z`
does not vanish. -/
theorem rankinSelbergEulerFactor_conj_ne_zero {α β z : ℂ}
    (hα : ‖α‖ ^ 2 * ‖z‖ < 1) (hβ : ‖β‖ ^ 2 * ‖z‖ < 1) :
    rankinSelbergEulerFactor α β (conj α) (conj β) z ≠ 0 := by
  have hne : ∀ w : ℂ, ‖w‖ < 1 → 1 - w ≠ 0 := fun w hw h0 ↦ by
    have : ‖w‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    linarith
  rw [rankinSelbergEulerFactor_def]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (hne _ (norm_mul_conj_mul_lt_one hα hα))
    (hne _ (norm_mul_conj_mul_lt_one hα hβ)))
    (hne _ (norm_mul_conj_mul_lt_one hβ hα)))
    (hne _ (norm_mul_conj_mul_lt_one hβ hβ))

/-- At a real point `x ≥ 0` with `‖α‖² x < 1` and `‖β‖² x < 1`, the self-pair Rankin–Selberg
Euler factor has strictly positive real part (and zero imaginary part). -/
theorem rankinSelbergEulerFactor_conj_re_pos {α β : ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hα : ‖α‖ ^ 2 * x < 1) (hβ : ‖β‖ ^ 2 * x < 1) :
    0 < (rankinSelbergEulerFactor α β (conj α) (conj β) (x : ℂ)).re := by
  rw [rankinSelbergEulerFactor_conj_ofReal, Complex.ofReal_re]
  have hnormx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx]
  have hcross : ‖α * conj β * (x : ℂ)‖ < 1 :=
    norm_mul_conj_mul_lt_one (by rwa [hnormx]) (by rwa [hnormx])
  have hne : 1 - α * conj β * (x : ℂ) ≠ 0 := fun h0 ↦ by
    have : ‖α * conj β * (x : ℂ)‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    linarith
  exact mul_pos (mul_pos (sub_pos.mpr hα) (sub_pos.mpr hβ)) (pow_pos (norm_pos_iff.mpr hne) 2)

/-- **Real logarithm expansion of the self-pair Rankin–Selberg Euler factor.** For `α, β : ℂ` and
real `x ≥ 0` with `‖α‖² x < 1` and `‖β‖² x < 1`,
`∑_{r ≥ 1} ‖αʳ + βʳ‖² / r · xʳ = log ((rankinSelbergEulerFactor α β (conj α) (conj β) x).re)⁻¹`. -/
theorem hasSum_norm_sq_pow_add_pow_div_mul_pow_log_inv_rankinSelbergEulerFactor
    {α β : ℂ} {x : ℝ} (hx : 0 ≤ x) (hα : ‖α‖ ^ 2 * x < 1) (hβ : ‖β‖ ^ 2 * x < 1) :
    HasSum (fun r : ℕ ↦ ‖α ^ (r + 1) + β ^ (r + 1)‖ ^ 2 / (r + 1 : ℝ) * x ^ (r + 1))
      (Real.log ((rankinSelbergEulerFactor α β (conj α) (conj β) (x : ℂ)).re)⁻¹) := by
  have hnormx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx]
  have hα' : ‖α‖ ^ 2 * ‖(x : ℂ)‖ < 1 := by rwa [hnormx]
  have hβ' : ‖β‖ ^ 2 * ‖(x : ℂ)‖ < 1 := by rwa [hnormx]
  have hz1 : ‖α * conj α * x‖ < 1 := norm_mul_conj_mul_lt_one hα' hα'
  have hz2 : ‖α * conj β * x‖ < 1 := norm_mul_conj_mul_lt_one hα' hβ'
  have hz3 : ‖β * conj α * x‖ < 1 := norm_mul_conj_mul_lt_one hβ' hα'
  have hz4 : ‖β * conj β * x‖ < 1 := norm_mul_conj_mul_lt_one hβ' hβ'
  have hlog (z : ℂ) (hz : ‖z‖ < 1) :
      HasSum (fun r : ℕ ↦ z ^ (r + 1) / ((r + 1 : ℕ) : ℂ)) (-Complex.log (1 - z)) := by
    simpa [Nat.cast_add, Nat.cast_one] using Complex.hasSum_taylorSeries_neg_log' hz
  set L := -Complex.log (1 - α * conj α * x) + -Complex.log (1 - α * conj β * x) +
    -Complex.log (1 - β * conj α * x) + -Complex.log (1 - β * conj β * x)
  have hsumC : HasSum
      (fun r : ℕ ↦ ((‖α ^ (r + 1) + β ^ (r + 1)‖ ^ 2 / (r + 1 : ℝ) * x ^ (r + 1) : ℝ) : ℂ)) L := by
    convert (((hlog _ hz1).add (hlog _ hz2)).add (hlog _ hz3)).add (hlog _ hz4) using 1
    funext r
    have htr : ((‖α ^ (r + 1) + β ^ (r + 1)‖ : ℂ) ^ 2) =
        (α * conj α) ^ (r + 1) + (α * conj β) ^ (r + 1) +
          (β * conj α) ^ (r + 1) + (β * conj β) ^ (r + 1) := by
      rw [← Complex.mul_conj', map_add, map_pow, map_pow]
      simp only [mul_pow]; ring
    push_cast; rw [htr]; simp only [mul_pow]; ring
  have hsumR : HasSum (fun r : ℕ ↦ ‖α ^ (r + 1) + β ^ (r + 1)‖ ^ 2 / (r + 1 : ℝ) * x ^ (r + 1))
      L.re := by simpa only [Complex.ofReal_re] using Complex.hasSum_re hsumC
  have hLreal : (L.re : ℂ) = L := (Complex.hasSum_ofReal.mpr hsumR).unique hsumC
  have hne : ∀ z : ℂ, ‖z‖ < 1 → 1 - z ≠ 0 := fun z hz h0 ↦ by
    have : ‖z‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    linarith
  have hexp : Complex.exp L = (rankinSelbergEulerFactor α β (conj α) (conj β) (x : ℂ))⁻¹ := by
    simp only [L, Complex.exp_add, Complex.exp_neg, Complex.exp_log (hne _ hz1),
      Complex.exp_log (hne _ hz2), Complex.exp_log (hne _ hz3), Complex.exp_log (hne _ hz4),
      rankinSelbergEulerFactor_def, mul_inv]
  have hLeq : L.re = Real.log ((rankinSelbergEulerFactor α β (conj α) (conj β) (x : ℂ)).re)⁻¹ := by
    rw [← Real.log_exp L.re]
    congr 1
    apply Complex.ofReal_injective
    rw [Complex.ofReal_exp, hLreal, hexp, Complex.ofReal_inv, rankinSelbergEulerFactor_conj_ofReal,
      Complex.ofReal_re]
  rwa [← hLeq]

/-- **First-term lower bound on the logarithm of the self-pair Euler factor.** For `α, β : ℂ` and
real `x ≥ 0` with `‖α‖² x < 1` and `‖β‖² x < 1`,
`‖α + β‖² x ≤ log ((rankinSelbergEulerFactor α β (conj α) (conj β) x).re)⁻¹`. -/
theorem norm_sq_add_mul_le_log_inv_rankinSelbergEulerFactor
    {α β : ℂ} {x : ℝ} (hx : 0 ≤ x) (hα : ‖α‖ ^ 2 * x < 1) (hβ : ‖β‖ ^ 2 * x < 1) :
    ‖α + β‖ ^ 2 * x ≤
      Real.log ((rankinSelbergEulerFactor α β (conj α) (conj β) (x : ℂ)).re)⁻¹ := by
  have h := hasSum_norm_sq_pow_add_pow_div_mul_pow_log_inv_rankinSelbergEulerFactor hx hα hβ
  simpa using le_hasSum h 0 fun r _ ↦ by positivity

namespace IsHeckeEigensequence

/-- **The local Rankin–Selberg identity of a Hecke eigensequence, formally.** Let `a` be a
normalized Hecke eigensequence with second Euler coefficients `e`, and let `α + β = a p` and
`α β = e p` at the prime `p`. Then
`(∑ₙ a(pⁿ)² Xⁿ) (1 - α² X)(1 - α β X)(1 - β² X) = 1 + e(p) X`. -/
theorem mk_apply_prime_pow_sq_mul_symPowerEulerPolynomial_two {e a : ℕ → R}
    (ha : IsHeckeEigensequence e a) {p : ℕ} (hp : p.Prime) {α β : R} (hsum : α + β = a p)
    (hprod : α * β = e p) :
    PowerSeries.mk (fun n ↦ a (p ^ n) ^ 2) * (symPowerEulerPolynomial 2 α β : R⟦X⟧) =
      1 + C (e p) * X := by
  simpa only [hsum, hprod, ← ha.apply_prime_pow hp] using
    mk_lucasU_succ_sq_mul_symPowerEulerPolynomial_two α β

/-- **The local Rankin–Selberg identity of a Hecke eigensequence at a point.** Let `a` be a
normalized Hecke eigensequence in a complete normed commutative ring with second Euler
coefficients `e`, and let `α + β = a p` and `α β = e p` at the prime `p`. If `∑ₙ a(pⁿ)² xⁿ`
converges absolutely, then its product with `(1 - α² x)(1 - α β x)(1 - β² x)` is `1 + e(p) x`. -/
theorem symPowerEulerFactor_two_mul_tsum_apply_prime_pow_sq {A : Type*} [NormedCommRing A]
    [CompleteSpace A] {e a : ℕ → A} (ha : IsHeckeEigensequence e a) {p : ℕ} (hp : p.Prime)
    {α β x : A} (hsum : α + β = a p) (hprod : α * β = e p)
    (h : Summable fun n ↦ ‖a (p ^ n) ^ 2 * x ^ n‖) :
    symPowerEulerFactor 2 α β x * ∑' n, a (p ^ n) ^ 2 * x ^ n = 1 + e p * x := by
  have key := symPowerEulerFactor_two_mul_tsum_lucasU_succ_sq (α := α) (β := β) (x := x)
  simp only [hsum, hprod, ← ha.apply_prime_pow hp] at key
  exact key h

/-- **The Rankin–Selberg Euler product of a Hecke eigensequence.** Let `a : ℕ → ℂ` be a normalized
Hecke eigensequence with second Euler coefficients `e`, and for every prime `p` let
`α p + β p = a p` and `α p * β p = e p`. Wherever `∑ₙ a(n)² n^(-s)` converges absolutely,
`∑ₙ a(n)² n^(-s) =
  ∏ₚ (1 + e(p) p^(-s)) / ((1 - α_p² p^(-s))(1 - α_p β_p p^(-s))(1 - β_p² p^(-s)))`. -/
theorem LSeries_sq_eulerProduct_hasProd {e a : ℕ → ℂ} (ha : IsHeckeEigensequence e a)
    {α β : ℕ → ℂ} (hαβ : ∀ p : ℕ, p.Prime → α p + β p = a p ∧ α p * β p = e p) {s : ℂ}
    (hs : LSeriesSummable (fun n ↦ a n ^ 2) s) :
    HasProd (fun p : Nat.Primes ↦
        (1 + e p * (p : ℂ) ^ (-s)) / symPowerEulerFactor 2 (α p) (β p) ((p : ℂ) ^ (-s)))
      (LSeries (fun n ↦ a n ^ 2) s) := by
  have hlocal (p : Nat.Primes) : ∑' n : ℕ, LSeries.term (fun n ↦ a n ^ 2) s (p ^ n) =
      (1 + e p * (p : ℂ) ^ (-s)) / symPowerEulerFactor 2 (α p) (β p) ((p : ℂ) ^ (-s)) := by
    have h := hs.norm.comp_injective (Nat.pow_right_injective p.prop.two_le)
    simp only [Function.comp_def, LSeries.term_pow _ p.prop.ne_zero] at h
    have key := ha.symPowerEulerFactor_two_mul_tsum_apply_prime_pow_sq p.prop
      (hαβ p p.prop).1 (hαβ p p.prop).2 h
    have hlt : ‖e p * (p : ℂ) ^ (-s)‖ < 1 :=
      norm_mul_lt_one_of_summable_lucasU_succ_sq (P := a p) <| by
        simpa only [← ha.apply_prime_pow p.prop] using h
    have hne : 1 + e p * (p : ℂ) ^ (-s) ≠ 0 := fun h₀ ↦ by
      simp [eq_neg_of_add_eq_zero_right h₀] at hlt
    rw [eq_div_iff_mul_eq (left_ne_zero_of_mul (key ▸ hne)), mul_comm, ← key]
    simp only [LSeries.term_pow _ p.prop.ne_zero]
  have H := EulerProduct.eulerProduct_hasProd (f := _root_.LSeries.term (fun n ↦ a n ^ 2) s)
    (by simp [ha.apply_one])
    (LSeries.term_mul_of_coprime fun _ _ hmn ↦ by rw [ha.apply_mul_of_coprime hmn, mul_pow])
    hs.norm (_root_.LSeries.term_zero _ s)
  rwa [funext hlocal] at H

/-- **The symmetric square Euler product of a Hecke eigensequence.** Let `a : ℕ → ℂ` be a
normalized Hecke eigensequence with second Euler coefficient one, and for every prime `p` let
`α p + β p = a p` and `α p * β p = 1`. If `Re s > 1` and `∑ₙ a(n)² n^(-s)` converges absolutely,
the Euler product `∏ₚ ((1 - α_p² p^(-s))(1 - p^(-s))(1 - β_p² p^(-s)))⁻¹` converges to
`ζ(2 s) / ζ(s) · ∑ₙ a(n)² n^(-s)`. -/
theorem hasProd_inv_symPowerEulerFactor_two {a : ℕ → ℂ} (ha : IsHeckeEigensequence 1 a)
    {α β : ℕ → ℂ} (hαβ : ∀ p : ℕ, p.Prime → α p + β p = a p ∧ α p * β p = 1) {s : ℂ}
    (hs : 1 < s.re) (hsum : LSeriesSummable (fun n ↦ a n ^ 2) s) :
    HasProd (fun p : Nat.Primes ↦ (symPowerEulerFactor 2 (α p) (β p) ((p : ℂ) ^ (-s)))⁻¹)
      (riemannZeta (2 * s) / riemannZeta s * LSeries (fun n ↦ a n ^ 2) s) := by
  -- Divide by the Euler product `∏ₚ (1 + p^(-s))` of `∑ μ(n)² n^(-s) = ζ(s) / ζ(2 s)`.
  have hζ := riemannZeta_eq_mul_LSeries_moebius_sq hs
  have hζ₀ := riemannZeta_ne_zero_of_one_lt_re hs
  have hμ := right_ne_zero_of_mul (hζ ▸ hζ₀)
  have hζ₂ := left_ne_zero_of_mul (hζ ▸ hζ₀)
  convert (ha.LSeries_sq_eulerProduct_hasProd hαβ hsum).div₀
    (LSeries_moebius_sq_eulerProduct_hasProd hs) hμ using 1
  · funext p
    rw [Pi.one_apply, one_mul, div_right_comm,
      div_self (Complex.one_add_natCast_cpow_neg_ne_zero p (zero_lt_one.trans hs).ne'), one_div]
  · rw [hζ]
    field_simp

/-- **The Rankin–Selberg identity of a Hecke eigensequence, for `Re s > 1`.** Under the hypotheses
of `TauCeti.IsHeckeEigensequence.hasProd_inv_symPowerEulerFactor_two`,
`∑ₙ a(n)² n^(-s) = ζ(s) A(s) / ζ(2 s)`, where
`A(s) = ∏ₚ ((1 - α_p² p^(-s))(1 - p^(-s))(1 - β_p² p^(-s)))⁻¹`. -/
theorem LSeries_sq_eq_riemannZeta_mul_tprod_div {a : ℕ → ℂ} (ha : IsHeckeEigensequence 1 a)
    {α β : ℕ → ℂ} (hαβ : ∀ p : ℕ, p.Prime → α p + β p = a p ∧ α p * β p = 1) {s : ℂ}
    (hs : 1 < s.re) (hsum : LSeriesSummable (fun n ↦ a n ^ 2) s) :
    LSeries (fun n ↦ a n ^ 2) s =
      riemannZeta s *
          (∏' p : Nat.Primes, (symPowerEulerFactor 2 (α p) (β p) ((p : ℂ) ^ (-s)))⁻¹) /
        riemannZeta (2 * s) := by
  have hs₂ := one_lt_re_two_mul hs
  rw [(ha.hasProd_inv_symPowerEulerFactor_two hαβ hs hsum).tprod_eq]
  field_simp [riemannZeta_ne_zero_of_one_lt_re hs, riemannZeta_ne_zero_of_one_lt_re hs₂]

/-- **The two-sequence local Rankin–Selberg identity along the powers of a prime.** For two
normalized Hecke eigensequences `a₁, a₂` with second Euler coefficients `e₁, e₂`, and roots
`α + β = a₁ p`, `α β = e₁ p`, `γ + δ = a₂ p`, `γ δ = e₂ p`, absolute convergence of
`∑ₙ a₁(pⁿ) a₂(pⁿ) xⁿ` gives
`rankinSelbergEulerFactor α β γ δ x * ∑' n, a₁(pⁿ) a₂(pⁿ) xⁿ = 1 - e₁(p) e₂(p) x²`. -/
theorem rankinSelbergEulerFactor_mul_tsum_apply_prime_pow_mul {A : Type*} [NormedCommRing A]
    [CompleteSpace A] {e₁ a₁ e₂ a₂ : ℕ → A}
    (ha₁ : IsHeckeEigensequence e₁ a₁) (ha₂ : IsHeckeEigensequence e₂ a₂)
    {p : ℕ} (hp : p.Prime) {α β γ δ x : A}
    (hsum₁ : α + β = a₁ p) (hprod₁ : α * β = e₁ p)
    (hsum₂ : γ + δ = a₂ p) (hprod₂ : γ * δ = e₂ p)
    (h : Summable fun n ↦ ‖a₁ (p ^ n) * a₂ (p ^ n) * x ^ n‖) :
    rankinSelbergEulerFactor α β γ δ x * ∑' n, a₁ (p ^ n) * a₂ (p ^ n) * x ^ n =
      1 - e₁ p * e₂ p * x ^ 2 := by
  have key := rankinSelbergEulerFactor_mul_tsum_lucasU_succ_mul
    (α := α) (β := β) (γ := γ) (δ := δ) (x := x)
  rw [show α * β * γ * δ = e₁ p * e₂ p by rw [hprod₁, mul_assoc, hprod₂]] at key
  simp only [hsum₁, hprod₁, hsum₂, hprod₂, ← ha₁.apply_prime_pow hp,
    ← ha₂.apply_prime_pow hp] at key
  exact key h

/-- **The self-pair local Rankin–Selberg identity along the powers of a prime.** For a complex
normalized Hecke eigensequence `a` with second Euler coefficients `e`, and roots `α + β = a p`,
`α β = e p`, absolute convergence of `∑ₙ ‖a(pⁿ)‖² xⁿ` gives
`rankinSelbergEulerFactor α β (conj α) (conj β) x * ∑' n, ‖a(pⁿ)‖² xⁿ = 1 - ‖e(p)‖² x²`. -/
theorem rankinSelbergEulerFactor_conj_mul_tsum_norm_sq_prime_pow {e a : ℕ → ℂ}
    (ha : IsHeckeEigensequence e a) {p : ℕ} (hp : p.Prime) {α β x : ℂ}
    (hsum : α + β = a p) (hprod : α * β = e p)
    (h : Summable fun n ↦ ‖((‖a (p ^ n)‖ ^ 2 : ℝ) : ℂ) * x ^ n‖) :
    rankinSelbergEulerFactor α β (conj α) (conj β) x *
        ∑' n, ((‖a (p ^ n)‖ ^ 2 : ℝ) : ℂ) * x ^ n =
      1 - ((‖e p‖ ^ 2 : ℝ) : ℂ) * x ^ 2 := by
  have hconj : IsHeckeEigensequence (fun n ↦ conj (e n)) (fun n ↦ conj (a n)) :=
    ha.map (starRingEnd ℂ)
  have hsum' : Summable fun n ↦ ‖a (p ^ n) * conj (a (p ^ n)) * x ^ n‖ := by
    simpa only [Complex.mul_conj', Complex.ofReal_pow] using h
  have key := ha.rankinSelbergEulerFactor_mul_tsum_apply_prime_pow_mul hconj hp hsum hprod
    (by rw [← map_add (starRingEnd ℂ), hsum]) (by rw [← map_mul (starRingEnd ℂ), hprod]) hsum'
  simpa only [Complex.mul_conj', Complex.ofReal_pow] using key

/-- **Spectral radius bound along a prime for a Hecke eigensequence.** If `∑ₙ ‖a(pⁿ)‖² xⁿ`
converges absolutely, then `‖α‖² ‖x‖ < 1` and `‖β‖² ‖x‖ < 1` for the local roots `α + β = a p`,
`α β = e p`. -/
theorem norm_sq_mul_norm_lt_one_of_summable_norm_sq_prime_pow {e a : ℕ → ℂ}
    (ha : IsHeckeEigensequence e a) {p : ℕ} (hp : p.Prime) {α β x : ℂ}
    (hsum : α + β = a p) (hprod : α * β = e p)
    (h : Summable fun n ↦ ‖((‖a (p ^ n)‖ ^ 2 : ℝ) : ℂ) * x ^ n‖) :
    ‖α‖ ^ 2 * ‖x‖ < 1 ∧ ‖β‖ ^ 2 * ‖x‖ < 1 := by
  refine norm_sq_mul_norm_lt_one_of_summable_lucasU_succ_sq ?_
  simpa only [hsum, hprod, ← ha.apply_prime_pow hp, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)] using h

/-- **The self-pair Rankin–Selberg Euler product of a Hecke eigensequence.** For a complex
normalized Hecke eigensequence `a` with second Euler coefficients `e`, and local roots
`α p + β p = a p`, `α p * β p = e p` at every prime `p`, wherever `∑ₙ ‖a(n)‖² n^(-s)` converges
absolutely,
`∑ₙ ‖a(n)‖² n^(-s) =
  ∏ₚ (1 - ‖e(p)‖² p^(-2 s)) / R_p(p^(-s))`, where
`R_p(x) = rankinSelbergEulerFactor (α p) (β p) (conj (α p)) (conj (β p)) x`. -/
theorem LSeries_norm_sq_eulerProduct_hasProd {e a : ℕ → ℂ} (ha : IsHeckeEigensequence e a)
    {α β : ℕ → ℂ} (hαβ : ∀ p : ℕ, p.Prime → α p + β p = a p ∧ α p * β p = e p) {s : ℂ}
    (hs : LSeriesSummable (fun n ↦ ((‖a n‖ ^ 2 : ℝ) : ℂ)) s) :
    HasProd (fun p : Nat.Primes ↦
        (1 - ((‖e p‖ ^ 2 : ℝ) : ℂ) * (p : ℂ) ^ (-2 * s)) /
          rankinSelbergEulerFactor (α p) (β p) (conj (α p)) (conj (β p)) ((p : ℂ) ^ (-s)))
      (LSeries (fun n ↦ ((‖a n‖ ^ 2 : ℝ) : ℂ)) s) := by
  have hlocal (p : Nat.Primes) :
      ∑' n : ℕ, LSeries.term (fun n ↦ ((‖a n‖ ^ 2 : ℝ) : ℂ)) s (p ^ n) =
        (1 - ((‖e p‖ ^ 2 : ℝ) : ℂ) * (p : ℂ) ^ (-2 * s)) /
          rankinSelbergEulerFactor (α p) (β p) (conj (α p)) (conj (β p)) ((p : ℂ) ^ (-s)) := by
    have h := hs.norm.comp_injective (Nat.pow_right_injective p.prop.two_le)
    simp only [Function.comp_def, LSeries.term_pow _ p.prop.ne_zero] at h
    have key := ha.rankinSelbergEulerFactor_conj_mul_tsum_norm_sq_prime_pow p.prop
      (hαβ p p.prop).1 (hαβ p p.prop).2 h
    have hrad := ha.norm_sq_mul_norm_lt_one_of_summable_norm_sq_prime_pow p.prop
      (hαβ p p.prop).1 (hαβ p p.prop).2 h
    have hne := rankinSelbergEulerFactor_conj_ne_zero hrad.1 hrad.2
    rw [eq_div_iff_mul_eq hne, mul_comm, show (-2 * s : ℂ) = 2 * (-s) by ring,
      Complex.cpow_ofNat_mul, ← key]
    simp only [LSeries.term_pow _ p.prop.ne_zero]
  have H := EulerProduct.eulerProduct_hasProd
    (f := _root_.LSeries.term (fun n ↦ ((‖a n‖ ^ 2 : ℝ) : ℂ)) s)
    (by simp [ha.apply_one])
    (LSeries.term_mul_of_coprime fun _ _ hmn ↦ by
      rw [ha.apply_mul_of_coprime hmn, norm_mul, mul_pow, Complex.ofReal_mul])
    hs.norm (_root_.LSeries.term_zero _ s)
  rwa [funext hlocal] at H

end IsHeckeEigensequence

end TauCeti
