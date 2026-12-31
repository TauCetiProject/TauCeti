/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.Analysis.Fourier.Stieltjes
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Hermite.FourierStieltjes
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.Polynomial.Hermite.Derivative
import TauCeti.RingTheory.PowerSeries.DifferentialEquation

/-!
# Edgeworth polynomials

Let `κ` be a sequence, thought of as the cumulants of a standardized probability law. The
characteristic function of the normalized sum of `n` independent observations is formally
`exp (-t²/2) (1 + ∑_{r ≥ 1} n^(-r/2) r_r(i t))`, where the polynomials
`r_r = edgeworthCharPoly κ r` are characterized in characteristic zero by the expansion

`exp (∑_{k ≥ 1} κ_{k+2} X^{k+2} u^k / (k+2)!) = ∑_r r_r(X) u^r`.

The *Edgeworth polynomial* `p_r = edgeworthPoly κ r` is the corresponding correction to the
distribution function. With the standard normal distribution function `Φ`, its density `φ` and the
probabilists' Hermite polynomials `Heₖ`, one has `(-d/dx)ᵏ Φ = -Heₖ₋₁ φ` for `k ≥ 1`, and `p_r` is
obtained from `-r_r` by replacing each `Xᵏ` with `Heₖ₋₁`, so that `p_r φ = r_r(-d/dx) Φ` for
`r ≥ 1`. The *Edgeworth approximation* of order `j` is `Φ + φ ∑_{r=1}^j n^(-r/2) p_r`.

This file develops the algebra of these polynomials, over a field, and the properties of the
approximation that a smoothing inequality needs: its limits at `±∞`, its derivative, and the
uniform bound, integrability, total mass and Fourier–Stieltjes transform of the derivative.
The sequence `κ` is arbitrary. For a law `P` on `ℝ` we take `κ = P.cumulant` from
`TauCeti.Probability.Moments.Cumulant`.

## Main definitions

* `TauCeti.edgeworthCharPoly κ r`: the polynomial `r_r`, by its recursion.
* `TauCeti.edgeworthPoly κ r`: the Edgeworth polynomial `p_r`.
* `TauCeti.edgeworthApproximation p j n`: the function `Φ + φ ∑_{r=1}^j n^(-r/2) p_r` for any
  family of polynomials `p`.
* `TauCeti.edgeworthDensity p j n`: its derivative `(1 + ∑_{r=1}^j n^(-r/2) (p_r' - x p_r)) φ`.

## Main results

* `TauCeti.mk_edgeworthCharPoly`: in characteristic zero, the generating function of the
  `r_r` is the exponential above.
* `TauCeti.exists_eq_add_two_mul_of_coeff_edgeworthCharPoly_ne_zero`: `r_r` involves only the powers
  `X^(r + 2m)` with `m ≤ r`. So it has degree at most `3r`
  (`TauCeti.natDegree_edgeworthCharPoly_le`), the parity of `r`
  (`TauCeti.eval_neg_edgeworthCharPoly`), and no constant term if `r ≠ 0`
  (`TauCeti.coeff_zero_edgeworthCharPoly`).
* `TauCeti.natDegree_edgeworthPoly_le`, `TauCeti.eval_neg_edgeworthPoly`: `p_r` has degree at most
  `3r - 1`, and for `r ≠ 0` it is even for odd `r` and odd for even `r`.
* `TauCeti.edgeworthCharPoly_congr`, `TauCeti.edgeworthPoly_congr`: `r_r` and `p_r` depend only on
  `κ₃, …, κ_{r+2}`.
* `TauCeti.edgeworthCharPoly_one`, `TauCeti.edgeworthCharPoly_two`, `TauCeti.edgeworthPoly_one`,
  `TauCeti.edgeworthPoly_two`: the first two polynomials of each family.
* `TauCeti.derivative_edgeworthPoly_sub_X_mul`: `p_r' - X p_r = ∑ₖ cₖ Heₖ` for `r_r = ∑ₖ cₖ Xᵏ`
  and `r ≠ 0`. This is the polynomial factor of `(p_r φ)'`.
* `TauCeti.fourierStieltjes_edgeworthPoly`: for `r ≠ 0`, the transform of `(p_r φ)'` is
  `r_r(i t) exp (-t²/2)`.
* `TauCeti.hasDerivAt_edgeworthApproximation`, `TauCeti.tendsto_edgeworthApproximation_atBot`,
  `TauCeti.tendsto_edgeworthApproximation_atTop`: the derivative of the approximation, and its
  limits `0` and `1`.
* `TauCeti.integrable_pow_mul_edgeworthDensity`, `TauCeti.integral_edgeworthDensity`,
  `TauCeti.fourierStieltjes_edgeworthDensity`: the density has all moments and total mass `1`, and
  for the Edgeworth polynomials its transform is `(1 + ∑_{r=1}^j n^(-r/2) r_r(i t)) exp (-t²/2)`.

The Edgeworth approximation need not be a distribution function, as its density can be negative.

## References

* P. Hall, *The Bootstrap and Edgeworth Expansion*, Springer, 1992, §2.2, (2.7)–(2.9), pp. 42–43,
  and (2.13)–(2.16), pp. 44–45.
* R. N. Bhattacharya and R. Ranga Rao, *Normal Approximation and Asymptotic Expansions*,
  Wiley, 1976, §7.
* [lean-CKSD](https://github.com/bjbraams/lean-CKSD), `CKSD/Asymptotics/Statistics.lean`,
  previously formalized the definition of `edgeworthApproximation`. The proofs here are independent.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory
open scoped Nat Topology

namespace TauCeti

section Field

variable {K : Type*} [Field K]

/-! ### The polynomials of the characteristic function -/

/-- Over any field, define `r₀ = 1` and
`r_{r+1} = (r + 1)⁻¹ S_r`, where
`S_r = ∑_{k ≤ r} (k + 1) (κ_{k+3} / (k+3)!) X^{k+3} r_{r-k}`.

In characteristic zero this gives `(r + 1) r_{r+1} = S_r`, the recurrence obtained by
differentiating the formal Edgeworth expansion in `u`. In this case `r_r` is the coefficient of
`u ^ r` in `exp (∑_{k ≥ 1} κ_{k+2} X^{k+2} u^k / (k+2)!)` (see `TauCeti.mk_edgeworthCharPoly`). -/
def edgeworthCharPoly (κ : ℕ → K) : ℕ → K[X]
  | 0 => 1
  | r + 1 => C ((r + 1 : K)⁻¹) * ∑ k : Fin (r + 1),
      C (((k : ℕ) + 1 : K) * κ ((k : ℕ) + 3) / ((k : ℕ) + 3)!) * X ^ ((k : ℕ) + 3) *
        edgeworthCharPoly κ (r - k)
decreasing_by omega

/-- The expansion begins with `r₀ = 1`. -/
@[simp]
theorem edgeworthCharPoly_zero (κ : ℕ → K) : edgeworthCharPoly κ 0 = 1 := by
  rw [edgeworthCharPoly]

/-- The recursion that defines the polynomials `r_r`. -/
theorem edgeworthCharPoly_succ (κ : ℕ → K) (r : ℕ) :
    edgeworthCharPoly κ (r + 1) = C ((r + 1 : K)⁻¹) * ∑ k ∈ range (r + 1),
      C ((k + 1 : K) * κ (k + 3) / (k + 3)!) * X ^ (k + 3) * edgeworthCharPoly κ (r - k) := by
  rw [edgeworthCharPoly, Finset.sum_range]

/-- **The formal Edgeworth expansion**: over a field of characteristic zero, the generating
function `∑_r r_r(X) u^r` is `exp (∑_{k ≥ 1} κ_{k+2} X^{k+2} u^k / (k+2)!)`. -/
theorem mk_edgeworthCharPoly [CharZero K] (κ : ℕ → K) :
    PowerSeries.mk (edgeworthCharPoly κ) = (PowerSeries.exp K[X]).subst
      (PowerSeries.mk fun k ↦ if k = 0 then 0 else C (κ (k + 2) / (k + 2)!) * X ^ (k + 2)) := by
  set a : PowerSeries K[X] :=
    PowerSeries.mk fun k ↦ C ((k + 1 : K) * κ (k + 3) / (k + 3)!) * X ^ (k + 3) with ha
  -- The recursion is the differential equation `y' = a y`.
  have hode : PowerSeries.derivative (PowerSeries.mk (edgeworthCharPoly κ)) =
      a * PowerSeries.mk (edgeworthCharPoly κ) := by
    ext1 n
    have cancel : C ((n + 1 : K)⁻¹) * (n + 1 : K[X]) = 1 := by
      simpa using congrArg (C : K →+* K[X]) (inv_mul_cancel₀ (n.cast_add_one_ne_zero (R := K)))
    simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ha, PowerSeries.coeff_mk,
      edgeworthCharPoly_succ κ n]
    rw [mul_right_comm, cancel, one_mul]
  have h := (PowerSeries.derivative_eq_mul_iff (c := 1)).1 ⟨hode, by simp⟩
  rw [map_one, one_mul] at h
  rw [h]
  congr 1
  symm
  apply PowerSeries.eq_primitive_iff.mpr
  refine ⟨?_, by simp⟩
  ext1 k
  simp only [PowerSeries.coeff_derivative, ha, PowerSeries.coeff_mk,
    Nat.succ_ne_zero, ↓reduceIte, mul_div_assoc, C_mul, C_add, map_natCast, C_1]
  ac_rfl

/-- Only the powers `X^(r + 2m)` with `m ≤ r` occur in `r_r`. -/
theorem exists_eq_add_two_mul_of_coeff_edgeworthCharPoly_ne_zero {κ : ℕ → K} {r k : ℕ}
    (h : (edgeworthCharPoly κ r).coeff k ≠ 0) : ∃ m ≤ r, k = r + 2 * m := by
  induction r using Nat.strong_induction_on generalizing k with
  | _ r ih =>
    rcases r with _ | r
    · rw [edgeworthCharPoly_zero, coeff_one, ne_eq, ite_eq_right_iff, not_forall] at h
      exact ⟨0, le_rfl, by simpa using h.1⟩
    rw [edgeworthCharPoly_succ, coeff_C_mul, finsetSum_coeff] at h
    obtain ⟨j, hj, hjk⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul'] at hjk
    obtain ⟨hle, hne⟩ := ite_ne_right_iff.1 (right_ne_zero_of_mul hjk)
    have hjr := mem_range.1 hj
    obtain ⟨m, hm, hkm⟩ := ih (r - j) (by omega) hne
    exact ⟨m + 1, by omega, by omega⟩

/-- For `r ≠ 0` the polynomial `r_r` has no constant term. -/
@[simp]
theorem coeff_zero_edgeworthCharPoly (κ : ℕ → K) {r : ℕ} (hr : r ≠ 0) :
    (edgeworthCharPoly κ r).coeff 0 = 0 := by
  by_contra h
  obtain ⟨m, -, hm⟩ := exists_eq_add_two_mul_of_coeff_edgeworthCharPoly_ne_zero h
  omega

/-- The polynomial `r_r` has degree at most `3r`. Equality can fail: if `κ_k = 0` for every
`k ≥ 3`, as for the normal law, then `r_r = 0` for `r ≥ 1`. -/
theorem natDegree_edgeworthCharPoly_le (κ : ℕ → K) (r : ℕ) :
    (edgeworthCharPoly κ r).natDegree ≤ 3 * r := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ by_contra fun h ↦ ?_
  obtain ⟨m, hm, hkm⟩ := exists_eq_add_two_mul_of_coeff_edgeworthCharPoly_ne_zero h
  omega

/-- The polynomial `r_r` is even for even `r` and odd for odd `r`. -/
theorem eval_neg_edgeworthCharPoly (κ : ℕ → K) (r : ℕ) (x : K) :
    (edgeworthCharPoly κ r).eval (-x) = (-1) ^ r * (edgeworthCharPoly κ r).eval x := by
  rw [eval_eq_sum_range, eval_eq_sum_range, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases h : (edgeworthCharPoly κ r).coeff k = 0
  · simp [h]
  obtain ⟨m, -, rfl⟩ := exists_eq_add_two_mul_of_coeff_edgeworthCharPoly_ne_zero h
  rw [neg_pow, pow_add, pow_mul, neg_one_sq, one_pow, mul_one, mul_left_comm]

/-- The polynomial `r_r` depends only on `κ₃, …, κ_{r+2}`. -/
theorem edgeworthCharPoly_congr {κ κ' : ℕ → K} {r : ℕ}
    (h : ∀ k, 3 ≤ k → k ≤ r + 2 → κ k = κ' k) :
    edgeworthCharPoly κ r = edgeworthCharPoly κ' r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases r with _ | r
    · simp
    rw [edgeworthCharPoly_succ, edgeworthCharPoly_succ]
    refine congrArg _ (sum_congr rfl fun k hk ↦ ?_)
    have hk := mem_range.1 hk
    rw [h (k + 3) (by omega) (by omega), ih (r - k) (by omega) fun j hj hjr ↦ h j hj (by omega)]

/-- The first polynomial, `r₁ = κ₃ X³ / 6` (Hall, (2.8), p. 43). -/
theorem edgeworthCharPoly_one (κ : ℕ → K) : edgeworthCharPoly κ 1 = C (κ 3 / 6) * X ^ 3 := by
  have h3 : (3)! = 6 := by decide
  simp [edgeworthCharPoly_succ, h3]

/-- The second polynomial, `r₂ = κ₄ X⁴ / 24 + κ₃² X⁶ / 72` (Hall, (2.9), p. 43). -/
theorem edgeworthCharPoly_two (κ : ℕ → K) :
    edgeworthCharPoly κ 2 = C (κ 4 / 24) * X ^ 4 + C (κ 3 ^ 2 / 72) * X ^ 6 := by
  have h3 : (3)! = 6 := by decide
  have h4 : (4)! = 24 := by decide
  have h72 : (2 : K)⁻¹ * (κ 3 / 6) * (κ 3 / 6) = κ 3 ^ 2 / 72 := by
    rw [show (72 : K) = 2 * 6 * 6 by norm_num]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have h24 : (2 : K)⁻¹ * (2 * κ 4 / 24) = κ 4 / 24 := by
    by_cases h2 : (2 : K) = 0
    · rw [show (24 : K) = 2 * 12 by norm_num, h2]
      simp
    · rw [mul_div_assoc, inv_mul_cancel_left₀ h2]
  rw [edgeworthCharPoly_succ, sum_range_succ, sum_range_one, edgeworthCharPoly_one,
    edgeworthCharPoly_zero, ← h72, ← h24]
  simp only [Nat.cast_zero, Nat.cast_one, zero_add, one_mul, Nat.reduceAdd, one_add_one_eq_two, h3,
    h4, Nat.cast_ofNat, C_mul]
  ring

/-! ### The Edgeworth polynomials -/

/-- The **Edgeworth polynomial** `p_r = -∑ₖ cₖ Heₖ₋₁`, for `r_r = ∑ₖ cₖ Xᵏ` the polynomial
`edgeworthCharPoly κ r` and the probabilists' Hermite polynomials `Heₖ`. It is used for `r ≥ 1`,
where `r_r` has no constant term. At `r = 0` the value is `-1`. -/
def edgeworthPoly (κ : ℕ → K) (r : ℕ) : K[X] :=
  -∑ k ∈ range ((edgeworthCharPoly κ r).natDegree + 1),
    C ((edgeworthCharPoly κ r).coeff k) * (hermite (k - 1)).map (Int.castRingHom K)

/-- The defining formula of the Edgeworth polynomials. -/
theorem edgeworthPoly_def (κ : ℕ → K) (r : ℕ) :
    edgeworthPoly κ r = -∑ k ∈ range ((edgeworthCharPoly κ r).natDegree + 1),
      C ((edgeworthCharPoly κ r).coeff k) * (hermite (k - 1)).map (Int.castRingHom K) :=
  (rfl)

/-- The value at `r = 0`, which no expansion uses. -/
@[simp]
theorem edgeworthPoly_zero (κ : ℕ → K) : edgeworthPoly κ 0 = -1 := by
  simp [edgeworthPoly_def]

/-- The sum defining `p_r` may run over any range beyond the degree of `r_r`. -/
theorem edgeworthPoly_eq_neg_sum_range (κ : ℕ → K) {r N : ℕ}
    (hN : (edgeworthCharPoly κ r).natDegree < N) :
    edgeworthPoly κ r = -∑ k ∈ range N,
      C ((edgeworthCharPoly κ r).coeff k) * (hermite (k - 1)).map (Int.castRingHom K) := by
  rw [edgeworthPoly_def]
  refine congrArg _ (sum_subset (range_subset_range.2 hN) fun k _ hk ↦ ?_)
  rw [coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hk), C_0, zero_mul]

/-- The Edgeworth polynomial `p_r` has degree at most `3r - 1`. -/
theorem natDegree_edgeworthPoly_le (κ : ℕ → K) (r : ℕ) :
    (edgeworthPoly κ r).natDegree ≤ 3 * r - 1 := by
  rw [edgeworthPoly_def, natDegree_neg]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ (natDegree_C_mul_le _ _).trans <|
    natDegree_map_le.trans ?_
  have := natDegree_edgeworthCharPoly_le κ r
  have := mem_range.1 hk
  rw [natDegree_hermite]
  omega

/-- For `r ≠ 0` the Edgeworth polynomial `p_r` is even if `r` is odd, and odd if `r` is even. -/
theorem eval_neg_edgeworthPoly (κ : ℕ → K) {r : ℕ} (hr : r ≠ 0) (x : K) :
    (edgeworthPoly κ r).eval (-x) = (-1) ^ (r + 1) * (edgeworthPoly κ r).eval x := by
  simp only [edgeworthPoly_def, eval_neg, eval_finsetSum, eval_mul, eval_C, mul_neg, mul_sum]
  refine congrArg _ (sum_congr rfl fun k _ ↦ ?_)
  by_cases h : (edgeworthCharPoly κ r).coeff k = 0
  · simp [h]
  obtain ⟨m, -, rfl⟩ := exists_eq_add_two_mul_of_coeff_edgeworthCharPoly_ne_zero h
  have hsign : (-1 : K) ^ (r + 2 * m - 1) = (-1) ^ (r + 1) :=
    neg_one_pow_congr (by grind)
  have hH := hermite_aeval_neg (r + 2 * m - 1) x
  simp only [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq] at hH
  rw [hH, hsign, mul_left_comm]

/-- The Edgeworth polynomial `p_r` depends only on `κ₃, …, κ_{r+2}`. -/
theorem edgeworthPoly_congr {κ κ' : ℕ → K} {r : ℕ} (h : ∀ k, 3 ≤ k → k ≤ r + 2 → κ k = κ' k) :
    edgeworthPoly κ r = edgeworthPoly κ' r := by
  simp only [edgeworthPoly_def, edgeworthCharPoly_congr h]

/-- The first Edgeworth polynomial, `p₁ = -(κ₃/6) (X² - 1)` (Hall, (2.15), p. 45). -/
theorem edgeworthPoly_one (κ : ℕ → K) :
    edgeworthPoly κ 1 = -(C (κ 3 / 6) * (X ^ 2 - 1)) := by
  rw [edgeworthPoly_eq_neg_sum_range κ (N := 4)
    ((natDegree_edgeworthCharPoly_le κ 1).trans_lt (by simp)),
    edgeworthCharPoly_one]
  simp only [sum_range_succ, sum_range_zero, coeff_C_mul, coeff_X_pow, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, reduceIte, mul_zero, mul_one, C_0, zero_mul, zero_add,
    Nat.reduceSub, hermite_two, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]

/-- The second Edgeworth polynomial,
`p₂ = -X ((κ₄/24) (X² - 3) + (κ₃²/72) (X⁴ - 10 X² + 15))` (Hall, (2.16), p. 45). -/
theorem edgeworthPoly_two (κ : ℕ → K) :
    edgeworthPoly κ 2 = -(X * (C (κ 4 / 24) * (X ^ 2 - 3) +
      C (κ 3 ^ 2 / 72) * (X ^ 4 - 10 * X ^ 2 + 15))) := by
  have h3 : hermite 3 = X ^ 3 - 3 * X := by
    rw [hermite_add_two, hermite_two, hermite_one]
    push_cast
    ring
  have h5 : hermite 5 = X ^ 5 - 10 * X ^ 3 + 15 * X := by
    rw [hermite_add_two, hermite_add_two, h3, hermite_two]
    push_cast
    ring
  rw [edgeworthPoly_eq_neg_sum_range κ (N := 7)
    ((natDegree_edgeworthCharPoly_le κ 2).trans_lt (by simp)),
    edgeworthCharPoly_two]
  simp only [sum_range_succ, sum_range_zero, coeff_add, coeff_C_mul, coeff_X_pow,
    OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, reduceIte, mul_zero, mul_one, C_0,
    zero_mul, zero_add, add_zero, Nat.reduceSub, h3, h5, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_ofNat]
  ring

/-- For `r ≠ 0`, the Edgeworth polynomial `p_r` satisfies `p_r' - X p_r = ∑ₖ cₖ Heₖ`, for
`r_r = ∑ₖ cₖ Xᵏ`. Since the standard normal density `φ` has `φ' = -x φ`, this is the polynomial
factor of `(p_r φ)'`. -/
theorem derivative_edgeworthPoly_sub_X_mul (κ : ℕ → K) {r : ℕ} (hr : r ≠ 0) :
    derivative (edgeworthPoly κ r) - X * edgeworthPoly κ r =
      ∑ k ∈ range ((edgeworthCharPoly κ r).natDegree + 1),
        C ((edgeworthCharPoly κ r).coeff k) * (hermite k).map (Int.castRingHom K) := by
  rw [edgeworthPoly_def, derivative_neg, derivative_sum, mul_neg, mul_sum, neg_sub_neg,
    ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rcases k with _ | k
  · simp [coeff_zero_edgeworthCharPoly κ hr]
  rw [Nat.add_sub_cancel, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, map_X,
    derivative_C_mul, derivative_map]
  ring

end Field

/-! ### The transform of the density correction -/

/-- For `r ≠ 0`, the Fourier–Stieltjes transform of the density correction `(p_r φ)'`, that is
`(p_r' - x p_r) φ` for the standard normal density `φ`, is `r_r(i t) exp (-t²/2)`. -/
theorem fourierStieltjes_edgeworthPoly (κ : ℕ → ℝ) {r : ℕ} (hr : r ≠ 0) (t : ℝ) :
    fourierStieltjes (fun x ↦ (derivative (edgeworthPoly κ r) - X * edgeworthPoly κ r).eval x *
      gaussianPDFReal 0 1 x) t =
        aeval (t * Complex.I) (edgeworthCharPoly κ r) * Complex.exp (-(t : ℂ) ^ 2 / 2) := by
  have h := fourierStieltjes_sum_hermite_mul_gaussianPDFReal
    (range ((edgeworthCharPoly κ r).natDegree + 1)) (edgeworthCharPoly κ r).coeff t
  simp only [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq] at h
  simp only [derivative_edgeworthPoly_sub_X_mul κ hr, eval_finsetSum, eval_mul, eval_C]
  rw [h, aeval_eq_sum_range]
  simp only [Complex.real_smul]

/-! ### The Edgeworth approximation -/

/-- The **Edgeworth approximation** of order `j` with polynomials `p`: the function
`Φ(x) + φ(x) ∑_{r=1}^j n^(-r/2) p_r(x)`, for the standard normal distribution function `Φ` and
density `φ`. It is used for `n ≥ 1`; at `n = 0` the powers vanish and it is `Φ`. -/
def edgeworthApproximation (p : ℕ → ℝ[X]) (j n : ℕ) (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x + gaussianPDFReal 0 1 x *
    ∑ r ∈ Icc 1 j, (n : ℝ) ^ (-(r : ℝ) / 2) * (p r).eval x

/-- The defining formula of the Edgeworth approximation. -/
theorem edgeworthApproximation_def (p : ℕ → ℝ[X]) (j n : ℕ) (x : ℝ) :
    edgeworthApproximation p j n x = cdf (gaussianReal 0 1) x + gaussianPDFReal 0 1 x *
      ∑ r ∈ Icc 1 j, (n : ℝ) ^ (-(r : ℝ) / 2) * (p r).eval x :=
  (rfl)

/-- The Edgeworth approximation of order `0` is the normal distribution function. -/
@[simp]
theorem edgeworthApproximation_zero (p : ℕ → ℝ[X]) (n : ℕ) :
    edgeworthApproximation p 0 n = cdf (gaussianReal 0 1) := by
  ext x
  simp [edgeworthApproximation_def]

/-- The signed density `(1 + ∑_{r=1}^j n^(-r/2) (p_r' - x p_r)) φ`, for the standard normal
density `φ`: the derivative of the Edgeworth approximation of order `j` with polynomials `p`, by
`TauCeti.hasDerivAt_edgeworthApproximation`. It can take negative values. -/
def edgeworthDensity (p : ℕ → ℝ[X]) (j n : ℕ) (x : ℝ) : ℝ :=
  (1 + ∑ r ∈ Icc 1 j, (n : ℝ) ^ (-(r : ℝ) / 2) * (derivative (p r) - X * p r).eval x) *
    gaussianPDFReal 0 1 x

/-- The defining formula of the Edgeworth density. -/
theorem edgeworthDensity_def (p : ℕ → ℝ[X]) (j n : ℕ) (x : ℝ) :
    edgeworthDensity p j n x = (1 + ∑ r ∈ Icc 1 j, (n : ℝ) ^ (-(r : ℝ) / 2) *
      (derivative (p r) - X * p r).eval x) * gaussianPDFReal 0 1 x :=
  (rfl)

/-- The Edgeworth density of order `0` is the standard normal density. -/
@[simp]
theorem edgeworthDensity_zero (p : ℕ → ℝ[X]) (n : ℕ) :
    edgeworthDensity p 0 n = gaussianPDFReal 0 1 := by
  ext x
  simp [edgeworthDensity_def]

/-- The Edgeworth approximation is `Φ + q φ` for one polynomial `q`. -/
private theorem edgeworthApproximation_eq (p : ℕ → ℝ[X]) (j n : ℕ) :
    edgeworthApproximation p j n = fun x ↦ cdf (gaussianReal 0 1) x +
      (∑ r ∈ Icc 1 j, C ((n : ℝ) ^ (-(r : ℝ) / 2)) * p r).eval x * gaussianPDFReal 0 1 x := by
  ext x
  simp only [edgeworthApproximation_def, eval_finsetSum, eval_mul, eval_C, mul_comm]

/-- The derivative of the Edgeworth approximation is the Edgeworth density. -/
theorem hasDerivAt_edgeworthApproximation (p : ℕ → ℝ[X]) (j n : ℕ) (x : ℝ) :
    HasDerivAt (edgeworthApproximation p j n) (edgeworthDensity p j n x) x := by
  rw [edgeworthApproximation_eq, edgeworthDensity_def]
  refine ((Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).add
    ((Polynomial.hasDerivAt _ x).mul (Probability.hasDerivAt_gaussianPDFReal 0 1 x))).congr_deriv ?_
  simp only [derivative_sum, derivative_C_mul, eval_finsetSum, eval_mul, eval_C, eval_sub, eval_X,
    mul_sub, sum_sub_distrib, NNReal.coe_one, sub_zero, div_one, mul_left_comm _ x, ← mul_sum]
  ring

/-- The Edgeworth approximation tends to `0` at `-∞`. -/
theorem tendsto_edgeworthApproximation_atBot (p : ℕ → ℝ[X]) (j n : ℕ) :
    Tendsto (edgeworthApproximation p j n) atBot (𝓝 0) := by
  rw [edgeworthApproximation_eq]
  simpa using (tendsto_cdf_atBot _).add
    ((tendsto_eval_mul_gaussianPDFReal_cocompact 0 1 _).mono_left atBot_le_cocompact)

/-- The Edgeworth approximation tends to `1` at `∞`. -/
theorem tendsto_edgeworthApproximation_atTop (p : ℕ → ℝ[X]) (j n : ℕ) :
    Tendsto (edgeworthApproximation p j n) atTop (𝓝 1) := by
  rw [edgeworthApproximation_eq]
  simpa using (tendsto_cdf_atTop _).add
    ((tendsto_eval_mul_gaussianPDFReal_cocompact 0 1 _).mono_left atTop_le_cocompact)

/-- For fixed polynomials and order, the density is uniformly bounded in both the sample size
and the evaluation point, as required by Esseen's smoothing inequality. -/
theorem exists_abs_edgeworthDensity_le (p : ℕ → ℝ[X]) (j : ℕ) :
    ∃ M : ℝ, ∀ n x, |edgeworthDensity p j n x| ≤ M := by
  have h (q : ℝ[X]) : ∃ B : ℝ, ∀ x, |q.eval x * gaussianPDFReal 0 1 x| ≤ B := by
    have hc : Continuous (gaussianPDFReal 0 1) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (Probability.hasDerivAt_gaussianPDFReal 0 1 x).continuousAt
    have ht := (tendsto_eval_mul_gaussianPDFReal_cocompact 0 1 q).abs
    obtain ⟨B, hB⟩ := (ht.isCompact_insert_range_of_cocompact (q.continuous.mul hc).abs).bddAbove
    exact ⟨B, fun x ↦ hB (Set.mem_insert_of_mem _ (Set.mem_range_self x))⟩
  choose B hB using h
  refine ⟨B 1 + ∑ r ∈ Icc 1 j, B (derivative (p r) - X * p r), fun n x ↦ ?_⟩
  rw [edgeworthDensity_def, add_mul, one_mul, sum_mul]
  refine (abs_add_le _ _).trans (add_le_add (by simpa using hB 1 x)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr ↦ ?_)))
  have hw : (n : ℝ) ^ (-(r : ℝ) / 2) ≤ 1 := by
    cases n with
    | zero =>
      have hr' : 0 < (r : ℝ) := by exact_mod_cast (mem_Icc.mp hr).1
      rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
      exact zero_le_one
    | succ n =>
      exact Real.rpow_le_one_of_one_le_of_nonpos (by simp)
        (by linarith [Nat.cast_nonneg (α := ℝ) r])
  rw [mul_assoc, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans (hB _ x)

/-- The Edgeworth density has finite moments of every order `m`; for `m = 0`, it is integrable. -/
theorem integrable_pow_mul_edgeworthDensity (p : ℕ → ℝ[X]) (j n m : ℕ) :
    Integrable fun x ↦ x ^ m * edgeworthDensity p j n x := by
  refine (integrable_eval_mul_gaussianPDFReal 0 1 (X ^ m * (1 + ∑ r ∈ Icc 1 j,
    C ((n : ℝ) ^ (-(r : ℝ) / 2)) * (derivative (p r) - X * p r)))).congr (.of_forall fun x ↦ ?_)
  simp only [edgeworthDensity_def, eval_mul, eval_pow, eval_X, eval_add, eval_one, eval_finsetSum,
    eval_C, mul_assoc]

/-- The Edgeworth density has total mass `1`. -/
@[simp]
theorem integral_edgeworthDensity (p : ℕ → ℝ[X]) (j n : ℕ) :
    ∫ x, edgeworthDensity p j n x = 1 := by
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_edgeworthApproximation p j n)
    (by simpa using integrable_pow_mul_edgeworthDensity p j n 0)
    (tendsto_edgeworthApproximation_atBot p j n) (tendsto_edgeworthApproximation_atTop p j n),
    sub_zero]

/-- For the Edgeworth polynomials of a sequence `κ`, the Fourier–Stieltjes transform of the
Edgeworth density is `(1 + ∑_{r=1}^j n^(-r/2) r_r(i t)) exp (-t²/2)`. -/
theorem fourierStieltjes_edgeworthDensity (κ : ℕ → ℝ) (j n : ℕ) (t : ℝ) :
    fourierStieltjes (edgeworthDensity (edgeworthPoly κ) j n) t =
      (1 + ∑ r ∈ Icc 1 j, ((n : ℝ) ^ (-(r : ℝ) / 2) : ℝ) *
        aeval (t * Complex.I) (edgeworthCharPoly κ r)) * Complex.exp (-(t : ℂ) ^ 2 / 2) := by
  set P : ℕ → ℝ → ℝ := fun r x ↦
    (derivative (edgeworthPoly κ r) - X * edgeworthPoly κ r).eval x * gaussianPDFReal 0 1 x with hP
  have hint (r : ℕ) : Integrable (((n : ℝ) ^ (-(r : ℝ) / 2)) • P r) :=
    (integrable_eval_mul_gaussianPDFReal 0 1 _).smul _
  have hfun : edgeworthDensity (edgeworthPoly κ) j n =
      gaussianPDFReal 0 1 + ∑ r ∈ Icc 1 j, ((n : ℝ) ^ (-(r : ℝ) / 2)) • P r := by
    ext x
    simp only [edgeworthDensity_def, hP, add_mul, one_mul, sum_mul, mul_assoc, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun, fourierStieltjes_add (integrable_gaussianPDFReal 0 1)
    (integrable_finsetSum' _ fun r _ ↦ hint r), fourierStieltjes_sum _ fun r _ ↦ hint r,
    fourierStieltjes_gaussianPDFReal 0 one_ne_zero, add_mul, one_mul, sum_mul]
  congr 1
  · simp [neg_div]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [fourierStieltjes_smul, hP, fourierStieltjes_edgeworthPoly κ
    (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hr).1), mul_assoc]

end TauCeti
