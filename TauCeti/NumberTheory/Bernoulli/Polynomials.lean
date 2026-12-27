/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.Primorial
public import TauCeti.NumberTheory.Bernoulli.Basic
public import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.NumberTheory.Chebyshev
import TauCeti.Algebra.Polynomial.Degree.Operations

/-!
# Identities and integrality for Bernoulli polynomials

Over a `ℚ`-algebra `A`, Mathlib's `Polynomial.bernoulli_generating_function` states that
`(∑ Bₙ(t) Xⁿ / n!) · (e^X - 1) = X e^{tX}`, while `bernoulliPowerSeries_mul_exp_sub_one` states
`B(X) · (e^X - 1) = X` for the Bernoulli series `B(X) = ∑ Bₙ Xⁿ / n!`. Eliminating `e^X - 1` by
cross-multiplying the two identities and cancelling `X` avoids dividing by `X` and gives the direct
factorization

`∑ Bₙ(t) Xⁿ / n! = B(X) · e^{tX}`.

Specializing `t` to `1 / 2 + u` replaces `B(X) · e^{X/2}` by the even characteristic series
`Â(X) = (X / 2) / sinh (X / 2)` (`TauCeti.aHatSeries`):

`∑ Bₙ(1/2 + u) Xⁿ / n! = Â(X) · e^{uX}`.

At `u = 0` this identifies the exponential generating series of the midpoint values `Bₙ(1/2)` with
`Â(X)`, yielding the closed rational formula `Bₙ(1/2) = (2 / 2ⁿ - 1) Bₙ`, vanishing at `1/2` in
odd degree, and the binomial sum `∑_{j ≤ n} C(n, j) 2ʲ Bⱼ = 2ⁿ Bₙ(1/2)`. Both the midpoint
identities and the shifted `1/2 + u` factorization feed the parity cancellations of single-valued
polylogarithms.

## Main results

* `TauCeti.mk_aeval_bernoulli_eq_bernoulliPowerSeries_mul_rescale_exp`:
  `∑ Bₙ(t) Xⁿ / n! = B(X) · e^{tX}`.
* `TauCeti.mk_aeval_inv_two_add_bernoulli_eq_aHatSeries_mul_rescale_exp`:
  `∑ Bₙ(1/2 + u) Xⁿ / n! = Â(X) · e^{uX}`.
* `TauCeti.mk_aeval_inv_two_bernoulli_eq_aHatSeries`: `∑ Bₙ(1/2) Xⁿ / n! = Â(X)`.
* `TauCeti.bernoulli_eval_inv_two`, `TauCeti.two_pow_mul_bernoulli_eval_inv_two`:
  `Bₙ(1/2) = (2 / 2ⁿ - 1) Bₙ` and `2ⁿ Bₙ(1/2) = (2 - 2ⁿ) Bₙ` in `ℚ`.
* `TauCeti.bernoulli_eval_inv_two_eq_zero_of_odd`: `Bₙ(1/2) = 0` for odd `n`.
* `TauCeti.sum_choose_mul_two_pow_mul_bernoulli`:
  `∑_{j ≤ n} C(n, j) 2ʲ Bⱼ = 2ⁿ Bₙ(1/2)`.
* `Polynomial.bernoulli_two`: `B₂ = X² - X + 1/6`.
* `Polynomial.natDegree_bernoulli`: `Bₙ` has degree `n`.
* `Polynomial.coeff_taylor_bernoulli`, `Polynomial.bernoulli_eval_add_eq_sum`: Taylor
  coefficients and the addition formula for Bernoulli polynomials.
* `Polynomial.bernoulli_comp_one_add`: `Bₙ(1 + p) = Bₙ(p) + n p^(n - 1)` for `p ∈ ℚ[X]`.
* `Polynomial.exists_comp_X_add_C_sub_eq_X_pow`: arbitrary nonzero-step polynomial
  antidifferences over characteristic-zero fields.
* `Polynomial.exists_eval_add_one_sub_eval_eq_pow`: `xᵐ` has a polynomial antidifference of
  degree at most `m + 1`.
* `TauCeti.succ_mul_sum_range_add_pow_eq_bernoulli_sub`: Faulhaber's identity for a shifted range.
* `TauCeti.pow_mul_bernoulli_eval_div`: `Mᵏ Bₖ(x / M) = ∑ᵢ (k choose i) Bᵢ xᵏ⁻ⁱ Mⁱ`.
  Both the primorial `Pₖ₊₁` and the factorial `(k + 1)!` clear its denominators at integer
  numerators and natural denominators (with `M ≠ 0` for the primorial result).
* `TauCeti.factorial_mul_sum_range_add_mul_pow_eq_bernoulli_sub`: the factorial-scaled power sum
  along an arithmetic progression as a difference of homogenized Bernoulli values.

## References

* F. Hirzebruch, *Topological Methods in Algebraic Geometry*, Springer (1966), §1.
* D. Zagier, *Polylogarithms, Dedekind zeta functions and the algebraic K-theory of fields*,
  in *Arithmetic Algebraic Geometry* (Texel, 1989), Progress in Mathematics 89,
  Birkhäuser (1991), pp. 391–430, §7, pp. 413–414.
-/

public section

open Nat Finset

namespace Polynomial

/-- The second Bernoulli polynomial is `B₂ = X² - X + 1/6`. -/
@[simp]
theorem bernoulli_two : bernoulli 2 = X ^ 2 - X + C 6⁻¹ := by
  norm_num [bernoulli, sum_range_succ, monomial_one_right_eq_X_pow, monomial_one_one_eq_X]
  ring

/-- The `n`th Bernoulli polynomial has degree `n`. -/
@[simp]
theorem natDegree_bernoulli (n : ℕ) : (bernoulli n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦ by simp [coeff_bernoulli, hi.not_ge])
    (by simp [coeff_bernoulli])

/-- The `k`th derivative of the `n`th Bernoulli polynomial is the `(n - k)`th Bernoulli
polynomial scaled by the descending factorial `n.descFactorial k`. -/
theorem iterate_derivative_bernoulli (n k : ℕ) :
    derivative^[k] (bernoulli n) = n.descFactorial k • bernoulli (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_smul, derivative_bernoulli,
      Nat.descFactorial_succ, ← Nat.sub_sub]
    simp only [nsmul_eq_mul, Nat.cast_mul]
    ring

/-- The coefficients of the Bernoulli polynomial translated by `x` are binomial multiples of
lower Bernoulli polynomials evaluated at `x`. -/
theorem coeff_taylor_bernoulli (x : ℚ) (n j : ℕ) :
    (taylor x (bernoulli n)).coeff j = (n.choose j : ℚ) * (bernoulli (n - j)).eval x := by
  have hz := congrFun (factorial_smul_hasseDeriv (R := ℚ) j) (bernoulli n)
  have hj : j.factorial • hasseDeriv j (bernoulli n) = _ :=
    hz.trans (iterate_derivative_bernoulli n j)
  have he := congrArg (eval x) hj
  simp only [nsmul_eq_mul, eval_mul, eval_natCast, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, mul_assoc] at he
  rw [taylor_coeff]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (factorial_ne_zero j)) he

/-- The translation identity for Bernoulli polynomials, with coefficients in the Bernoulli basis. -/
theorem bernoulli_eval_add_eq_sum (n : ℕ) (x y : ℚ) :
    (bernoulli n).eval (x + y) = ∑ j ∈ range (n + 1),
      (n.choose j : ℚ) * (bernoulli (n - j)).eval x * y ^ j := by
  have hd : (taylor x (bernoulli n)).natDegree ≤ n :=
    natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
      simp [coeff_taylor_bernoulli, Nat.choose_eq_zero_of_lt hj]
  rw [add_comm x, ← taylor_eval, eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  simp only [coeff_taylor_bernoulli]

/-- The difference equation of the Bernoulli polynomials at a polynomial argument:
`Bₙ(1 + p) = Bₙ(p) + n p^(n - 1)`. At `n = 0` the last term is `0`. -/
theorem bernoulli_comp_one_add (n : ℕ) (p : ℚ[X]) :
    (bernoulli n).comp (1 + p) = (bernoulli n).comp p + n • p ^ (n - 1) := by
  simpa only [comp_assoc, add_comp, one_comp, X_comp, smul_comp, pow_comp] using
    congrArg (·.comp p) (bernoulli_comp_one_add_X n)

/-- **An antidifference of a power.** For each `m` there is a rational polynomial `B` of degree at
most `m + 1` with `B(x + 1) - B(x) = xᵐ` for all rational `x`. -/
theorem exists_eval_add_one_sub_eval_eq_pow (m : ℕ) :
    ∃ B : ℚ[X], B.natDegree ≤ m + 1 ∧ ∀ x : ℚ, B.eval (x + 1) - B.eval x = x ^ m := by
  refine ⟨C ((m + 1 : ℚ)⁻¹) * bernoulli (m + 1), ?_, fun x ↦ ?_⟩
  · refine (natDegree_C_mul_le _ _).trans (natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_)
    rw [coeff_bernoulli, ite_eq_right (by omega)]
  · have h := bernoulli_eval_one_add (m + 1) x
    rw [add_comm x 1, eval_C_mul, eval_C_mul, h]
    have : (m + 1 : ℚ) ≠ 0 := by positivity
    field_simp
    push_cast
    simp

/-- For a nonzero step `w` in a field of characteristic zero, there is a polynomial `P`
of degree at most `m + 1` with `P.comp (X + C w) - P = X ^ m`. -/
theorem exists_comp_X_add_C_sub_eq_X_pow {K : Type*} [Field K] [CharZero K] {w : K}
    (hw : w ≠ 0) (m : ℕ) : ∃ P : K[X], P.natDegree ≤ m + 1 ∧
      P.comp (X + C w) - P = X ^ m := by
  obtain ⟨Q, hQ, hQt⟩ := exists_eval_add_one_sub_eval_eq_pow m
  have hQid : Q.comp (X + 1) - Q = X ^ m := by
    apply Polynomial.funext
    intro t
    simpa only [eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_pow] using hQt t
  let B : K[X] := Q.map (algebraMap ℚ K)
  let P : K[X] := C (w ^ m) * B.comp (C w⁻¹ * X)
  have hB : B.natDegree ≤ m + 1 := natDegree_map_le.trans hQ
  have hBt (t : K) : B.eval (1 + t) = B.eval t + t ^ m := by
    have h := congrArg (fun p : ℚ[X] ↦ (p.map (algebraMap ℚ K)).eval t) hQid
    have ht : B.eval (t + 1) - B.eval t = t ^ m := by
      simpa [B, map_comp, eval_comp] using h
    simpa only [add_comm] using eq_add_of_sub_eq ht
  refine ⟨P, ?_, Polynomial.funext fun z ↦ ?_⟩
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_comp_C_mul_X_le _ _).trans hB)
  · have hz : w⁻¹ * (z + w) = 1 + w⁻¹ * z := by field_simp; ring
    simp only [eval_sub, eval_comp, eval_add, eval_C, eval_X, eval_pow,
      P, eval_mul, hz, hBt, mul_pow, inv_pow]
    field_simp
    ring

end Polynomial

open PowerSeries

namespace TauCeti

/-- Faulhaber's identity for a shifted range of rational arguments. -/
theorem succ_mul_sum_range_add_pow_eq_bernoulli_sub (k m : ℕ) (x : ℚ) :
    ((k + 1 : ℕ) : ℚ) * (∑ j ∈ range m, (x + j) ^ k) =
      (Polynomial.bernoulli (k + 1)).eval (x + m) - (Polynomial.bernoulli (k + 1)).eval x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    have hadd : x + (↑(m + 1) : ℚ) = 1 + (x + ↑m) := by push_cast; ring
    rw [hadd, Polynomial.bernoulli_eval_one_add]
    simp only [Nat.add_sub_cancel]
    ring

section GeneratingSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- **Exponential generating series of Bernoulli polynomials**: over any `ℚ`-algebra `A`,
`∑ Bₙ(t) Xⁿ / n! = B(X) · e^{tX}`. -/
theorem mk_aeval_bernoulli_eq_bernoulliPowerSeries_mul_rescale_exp (t : A) :
    (PowerSeries.mk fun n => Polynomial.aeval t ((1 / n ! : ℚ) • Polynomial.bernoulli n)) =
      bernoulliPowerSeries A * PowerSeries.rescale t (PowerSeries.exp A) := by
  refine PowerSeries.mul_X_cancel ?_
  linear_combination
    bernoulliPowerSeries A * Polynomial.bernoulli_generating_function t -
      (PowerSeries.mk fun n => Polynomial.aeval t ((1 / n ! : ℚ) • Polynomial.bernoulli n)) *
        bernoulliPowerSeries_mul_exp_sub_one A

/-- **Shifted midpoint generating series of Bernoulli polynomials**: shifting around `1 / 2`
factors out the even series `Â(X) = (X / 2) / sinh (X / 2)`, giving
`∑ Bₙ(1/2 + u) Xⁿ / n! = Â(X) · e^{uX}`. -/
theorem mk_aeval_inv_two_add_bernoulli_eq_aHatSeries_mul_rescale_exp (u : A) :
    (PowerSeries.mk fun n =>
      Polynomial.aeval (algebraMap ℚ A 2⁻¹ + u) ((1 / n ! : ℚ) • Polynomial.bernoulli n)) =
      aHatSeries A * PowerSeries.rescale u (PowerSeries.exp A) := by
  rw [mk_aeval_bernoulli_eq_bernoulliPowerSeries_mul_rescale_exp,
    ← PowerSeries.exp_mul_exp_eq_exp_add, ← mul_assoc,
    bernoulliPowerSeries_mul_rescale_exp_eq_aHatSeries]

end GeneratingSeries

/-- **Midpoint generating series of Bernoulli polynomials**: the exponential generating series of
`Bₙ(1/2)` is the Â series `Â(X)`. -/
theorem mk_aeval_inv_two_bernoulli_eq_aHatSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    (PowerSeries.mk fun n =>
      Polynomial.aeval (algebraMap ℚ A 2⁻¹) ((1 / n ! : ℚ) • Polynomial.bernoulli n)) =
      aHatSeries A := by
  simpa using mk_aeval_inv_two_add_bernoulli_eq_aHatSeries_mul_rescale_exp (A := A) 0

section Midpoint

/-- **Midpoint evaluation of Bernoulli polynomials**: `Bₙ(1/2) = (2 / 2ⁿ - 1) Bₙ` in `ℚ`. -/
theorem bernoulli_eval_inv_two (n : ℕ) :
    (Polynomial.bernoulli n).eval 2⁻¹ = (2 / 2 ^ n - 1) * bernoulli n := by
  have h := congrArg (PowerSeries.coeff n) (mk_aeval_inv_two_bernoulli_eq_aHatSeries ℚ)
  simp only [PowerSeries.coeff_mk, coeff_aHatSeries, Algebra.algebraMap_self, RingHom.id_apply,
    Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_id,
    Polynomial.eval_smul, smul_eq_mul, one_div] at h
  have hne : (n ! : ℚ) ≠ 0 := mod_cast Nat.factorial_ne_zero n
  exact mul_left_cancel₀ (inv_ne_zero hne) (by linear_combination h)

/-- Odd-degree Bernoulli polynomials vanish at `1 / 2`. -/
@[simp]
theorem bernoulli_eval_inv_two_eq_zero_of_odd {n : ℕ} (hn : Odd n) :
    (Polynomial.bernoulli n).eval 2⁻¹ = 0 := by
  have h := Polynomial.bernoulli_eval_one_sub n 2⁻¹
  rw [hn.neg_one_pow] at h
  norm_num at h
  linarith

/-- Scaled midpoint evaluation of Bernoulli polynomials: `2ⁿ Bₙ(1/2) = (2 - 2ⁿ) Bₙ`. -/
theorem two_pow_mul_bernoulli_eval_inv_two (n : ℕ) :
    2 ^ n * (Polynomial.bernoulli n).eval 2⁻¹ = (2 - 2 ^ n) * bernoulli n := by
  rw [bernoulli_eval_inv_two]
  field_simp

/-- Binomial transform of `2ʲ Bⱼ`: `∑_{j ≤ n} C(n, j) 2ʲ Bⱼ = 2ⁿ Bₙ(1/2)`. -/
theorem sum_choose_mul_two_pow_mul_bernoulli (n : ℕ) :
    ∑ j ∈ range (n + 1), (n.choose j : ℚ) * 2 ^ j * bernoulli j =
      2 ^ n * (Polynomial.bernoulli n).eval 2⁻¹ := by
  rw [Polynomial.bernoulli, Polynomial.eval_finsetSum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hle : j ≤ n := mem_range_succ_iff.mp hj
  rw [Polynomial.eval_monomial]
  have hpow : (2 : ℚ) ^ n * (2⁻¹ : ℚ) ^ (n - j) = 2 ^ j := by
    have hsplit : (2 : ℚ) ^ n = 2 ^ j * 2 ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hsplit, mul_assoc, ← mul_pow]
    norm_num
  linear_combination bernoulli j * (n.choose j : ℚ) * hpow.symm

end Midpoint

section Homogenized

/-- **Homogenized Bernoulli polynomials.** For `M ≠ 0`,
`Mᵏ Bₖ(x / M) = ∑ᵢ (k choose i) Bᵢ xᵏ⁻ⁱ Mⁱ`. -/
theorem pow_mul_bernoulli_eval_div {M : ℚ} (hM : M ≠ 0) (k : ℕ) (x : ℚ) :
    M ^ k * (Polynomial.bernoulli k).eval (x / M) =
      ∑ i ∈ range (k + 1), (k.choose i : ℚ) * bernoulli i * x ^ (k - i) * M ^ i := by
  rw [Polynomial.bernoulli, Polynomial.eval_finsetSum, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hik : M ^ k = M ^ (k - i) * M ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (mem_range.1 hi))]
  rw [Polynomial.eval_monomial, div_pow, hik]
  field_simp

/-- For a rational arithmetic progression with nonzero step `N`, its factorial-scaled power
sum is a difference of homogenized Bernoulli values. -/
theorem factorial_mul_sum_range_add_mul_pow_eq_bernoulli_sub {N : ℚ} (hN : N ≠ 0)
    (k m : ℕ) (a : ℚ) :
    ((k + 1).factorial : ℚ) * (∑ j ∈ range m, (a + N * j) ^ k) =
      (k.factorial : ℚ) * N ^ k * ((Polynomial.bernoulli (k + 1)).eval (a / N + m) -
        (Polynomial.bernoulli (k + 1)).eval (a / N)) := by
  have hterm (j : ℕ) : (a + N * j) ^ k = N ^ k * (a / N + j) ^ k := by
    rw [← mul_pow, mul_add, mul_comm N (a / N), div_mul_cancel₀ _ hN]
  simp_rw [hterm, ← mul_sum]
  rw [← succ_mul_sum_range_add_pow_eq_bernoulli_sub, Nat.factorial_succ, Nat.cast_mul]
  ring

/-- For `M ≠ 0` and an integer `x`, `Pₖ₊₁ Mᵏ Bₖ(x / M)` is an integer, where
`Pₖ₊₁ = primorial (k + 1)`. -/
theorem exists_intCast_eq_primorial_mul_pow_mul_bernoulli_eval (k : ℕ) {M : ℕ} (hM : M ≠ 0)
    (x : ℤ) :
    ∃ z : ℤ, (z : ℚ) = primorial (k + 1) * M ^ k * (Polynomial.bernoulli k).eval ((x : ℚ) / M) := by
  choose! c hc using fun i (hi : i < k + 1) ↦
    exists_intCast_eq_primorial_mul_bernoulli (Nat.lt_succ_iff.1 hi)
  refine ⟨∑ i ∈ range (k + 1), (k.choose i : ℤ) * c i * x ^ (k - i) * M ^ i, ?_⟩
  rw [mul_assoc, pow_mul_bernoulli_eval_div (by exact_mod_cast hM), mul_sum]
  push_cast
  refine sum_congr rfl fun i hi ↦ ?_
  rw [hc i (mem_range.1 hi)]
  ring

/-- A factorial of index greater than `l` clears the denominators of the homogenized Bernoulli
polynomial of degree `l` at every integer numerator and natural denominator. -/
theorem exists_intCast_eq_factorial_mul_pow_mul_bernoulli_eval {l k : ℕ} (hl : l < k)
    (N : ℕ) (a : ℤ) :
    ∃ b : ℤ, (b : ℚ) = (k.factorial : ℚ) * (N : ℚ) ^ l *
      (Polynomial.bernoulli l).eval ((a : ℚ) / N) := by
  rcases eq_or_ne N 0 with rfl | hN
  · cases l with
    | zero => exact ⟨k.factorial, by simp⟩
    | succ l => exact ⟨0, by simp⟩
  obtain ⟨d, hd⟩ := (primorial_dvd_primorial hl).trans
    ((Nat.primorial_dvd_lcmUpto k).trans (Nat.lcmUpto_dvd_factorial k))
  obtain ⟨b, hb⟩ := exists_intCast_eq_primorial_mul_pow_mul_bernoulli_eval l hN a
  refine ⟨(d : ℤ) * b, ?_⟩
  push_cast
  rw [hb, hd, Nat.cast_mul]
  ring

/-- Some `P` prime to `N ≠ 0` makes every `P N Bᵢ` with `i ≤ k` an integer: the primorial
`Pₖ₊₁` clears the denominators of `B₀, …, Bₖ`, and it is squarefree, so dividing it by its common
divisor with `N` leaves a factor prime to `N`. -/
private theorem exists_coprime_forall_exists_intCast_eq_mul_bernoulli {N : ℕ} (hN : N ≠ 0)
    (k : ℕ) : ∃ P : ℕ, P.Coprime N ∧ ∀ i ≤ k, ∃ z : ℤ, (z : ℚ) = P * N * bernoulli i := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = primorial (k + 1) := ⟨_, rfl⟩
  have hg : Nat.gcd Q N ≠ 0 := Nat.gcd_ne_zero_right hN
  have hg' : (Nat.gcd Q N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg
  refine ⟨Q / Nat.gcd Q N, Nat.coprime_of_dvd fun p hp hpP hpN ↦ ?_, fun i hi ↦ ?_⟩
  · -- a common prime factor `p` would divide `Q` twice
    have hpg : p ∣ Nat.gcd Q N :=
      Nat.dvd_gcd (hpP.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left Q N))) hpN
    exact Nat.squarefree_iff_prime_squarefree.mp (hQ ▸ squarefree_primorial (k + 1)) p hp
      ((mul_dvd_mul hpP hpg).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left Q N)).dvd)
  · obtain ⟨z, hz⟩ := exists_intCast_eq_primorial_mul_bernoulli hi
    refine ⟨((N / Nat.gcd Q N : ℕ) : ℤ) * z, ?_⟩
    rw [Int.cast_mul, Int.cast_natCast, hz, ← hQ, Nat.cast_div (Nat.gcd_dvd_right Q N) hg',
      Nat.cast_div (Nat.gcd_dvd_left Q N) hg']
    field_simp

/-- **Homogenized Bernoulli polynomials at an odd denominator.** For odd `N` and `k : ℕ`, some `D`
prime to `N` makes `D Nᵏ Bₖ(x / N) - D xᵏ` an integer multiple of `N` at every integer `x`. Thus
`Nᵏ Bₖ(x / N)` is integral at the primes dividing `N` and congruent to `xᵏ` modulo `N`. For even
`N` this fails: `N B₁(x / N) = x - N / 2`. -/
theorem exists_coprime_forall_exists_natCast_mul_pow_mul_bernoulli_eval_eq {N : ℕ}
    (hN : Odd N) (k : ℕ) :
    ∃ D : ℕ, D.Coprime N ∧ ∀ x : ℤ, ∃ m : ℤ,
      (D : ℚ) * ((N : ℚ) ^ k * (Polynomial.bernoulli k).eval ((x : ℚ) / N)) =
        D * x ^ k + N * m := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  obtain ⟨P, hP, hz⟩ := exists_coprime_forall_exists_intCast_eq_mul_bernoulli hN0 k
  choose! z hz using hz
  refine ⟨2 * P, Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_two_left.mpr hN, hP⟩, fun x ↦ ?_⟩
  -- each `2 P Bᵢ Nⁱ` with `1 ≤ i ≤ k` is divisible by `N`, using `B₁ = -1 / 2` at `i = 1`
  have hterm (i : ℕ) (hi : i < k) :
      ∃ c : ℤ, 2 * (P : ℚ) * bernoulli (i + 1) * N ^ (i + 1) = N * c := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨-P, by rw [zero_add, bernoulli_one]; push_cast; ring⟩
    · refine ⟨2 * z (i + 1) * N ^ (i - 1), ?_⟩
      push_cast
      rw [hz (i + 1) (by omega), ← Nat.sub_add_cancel hi0, pow_succ]
      simp only [Nat.add_sub_cancel]
      ring
  choose! c hc using hterm
  refine ⟨∑ i ∈ range k, (k.choose (i + 1) : ℤ) * x ^ (k - (i + 1)) * c i, ?_⟩
  rw [pow_mul_bernoulli_eval_div (by exact_mod_cast hN0), sum_range_succ', mul_add,
    add_comm]
  push_cast [mul_sum]
  simp only [Nat.choose_zero_right, bernoulli_zero, Nat.sub_zero, pow_zero, Nat.cast_one,
    one_mul, mul_one]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  linear_combination (k.choose (i + 1) : ℚ) * (x : ℚ) ^ (k - (i + 1)) * hc i (mem_range.1 hi)

end Homogenized

end TauCeti
