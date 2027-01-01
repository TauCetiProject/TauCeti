/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

## Main results

* `TauCeti.mk_lucasU_succ_sq_mul_symPowerEulerPolynomial_two`: the generating function identity
  with the symmetric square Euler polynomial of `α` and `β`.
* `TauCeti.symPowerEulerFactor_two_mul_tsum_lucasU_succ_sq`: its evaluation at a point of
  absolute convergence.
* `TauCeti.norm_mul_lt_one_of_summable_lucasU_succ_sq`: convergence at `x` forces `‖Q x‖ < 1`.
* `TauCeti.IsHeckeEigensequence.mk_apply_prime_pow_sq_mul_symPowerEulerPolynomial_two` and
  `TauCeti.IsHeckeEigensequence.symPowerEulerFactor_two_mul_tsum_apply_prime_pow_sq`: the local
  identities along the powers of a prime.
* `TauCeti.IsHeckeEigensequence.LSeries_sq_eulerProduct_hasProd`: the Euler product of
  `∑ a(n)² n^(-s)`.
* `TauCeti.IsHeckeEigensequence.hasProd_inv_symPowerEulerFactor_two` and
  `TauCeti.IsHeckeEigensequence.LSeries_sq_eq_riemannZeta_mul_tprod_div`: for `e = 1`, convergence
  of the symmetric square Euler product and `∑ a(n)² n^(-s) = ζ(s) A(s) / ζ(2 s)`.

## References

* R. A. Rankin, *Contributions to the theory of Ramanujan's function τ(n) and similar arithmetical
  functions. I.*, Proc. Cambridge Philos. Soc. **35** (1939), 351–356.
* R. Holowinsky and K. Soundararajan, *Mass equidistribution for Hecke eigenforms*, Ann. of Math.
  **172** (2010), §2, p. 1523, the display before (2.1), for the Euler product of `L(s, sym² f)`.
-/

public section

open Filter PowerSeries Topology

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

end IsHeckeEigensequence

end TauCeti
