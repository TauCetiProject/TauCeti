/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Zigzag
public import TauCeti.NumberTheory.EulerPolynomials.Basic
public import TauCeti.RingTheory.PowerSeries.AppellPolynomial
public import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.NumberTheory.EulerPolynomials.Difference
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Euler polynomials of higher order

Let `G = 2/(eᵗ + 1) = ∑ Eₙ(0) tⁿ/n!`, a power series with constant coefficient `1`, and let `K` be a
commutative `ℚ`-algebra with a binomial ring structure. For `a ∈ K` the formal power `G^a` is
`PowerSeries.binomialPow`. The Euler polynomials of order `a` (Nörlund) are the polynomials
`E_n^{(a)} ∈ K[X]` with `G^a e^{xt} = ∑ E_n^{(a)}(x) tⁿ/n!`, that is, the Appell polynomials of
`G^a`. The orders `0` and `1` give `Xⁿ` and the Euler polynomials.

The identities of the polynomials are read off from those of the powers of `G`: the product
`G^a (eᵗ + 1) = 2 G^{a-1}` is the difference equation, the reflection `G(-t)^a = e^{at} G(t)^a` is
the complementary argument theorem, and `G(2t) eᵗ = sech t` relates the values at `a/2` to the
powers of the hyperbolic secant. The corresponding statements for the powers of `t/(eᵗ - 1)` are in
`TauCeti.NumberTheory.Bernoulli.HigherOrder`.

## Main definitions

* `TauCeti.eulerZeroPowerSeries A`: the series `G = 2/(eᵗ + 1)` over a `ℚ`-algebra `A`.
* `TauCeti.higherOrderEuler K a n`: the polynomial `E_n^{(a)} ∈ K[X]`.

## Main statements

* `TauCeti.eulerZeroPowerSeries_mul_exp_add_one`: `G (eᵗ + 1) = 2`.
* `TauCeti.binomialPow_eulerZeroPowerSeries_mul_exp_add_one`,
  `TauCeti.two_mul_binomialPow_eulerZeroPowerSeries_neg_one`: `G^a (eᵗ + 1) = 2 G^{a-1}` and
  `2 G^{-1} = eᵗ + 1`.
* `TauCeti.rescale_neg_one_binomialPow_eulerZeroPowerSeries`: `G(-t)^a = e^{at} G(t)^a`.
* `TauCeti.map_higherOrderEuler`: compatibility with ring homomorphisms.
* `TauCeti.egf_aeval_higherOrderEuler`, `TauCeti.higherOrderEuler_generating_function`: the
  generating function, at a point of a commutative `K`-algebra and at a point of `K`.
* `Nat.higherOrderEuler_zero`, `Nat.higherOrderEuler_one`, `Nat.two_mul_higherOrderEuler_neg_one`:
  the orders `0`, `1` and `-1`.
* `TauCeti.derivative_higherOrderEuler`: `(E_n^{(a)})' = n E_{n-1}^{(a)}`.
* `TauCeti.aeval_add_higherOrderEuler_add`, `TauCeti.eval_add_higherOrderEuler_add`:
  `E_n^{(a+b)}(x + y) = ∑_k (n choose k) E_k^{(a)}(x) E_{n-k}^{(b)}(y)`.
* `TauCeti.higherOrderEuler_comp_X_add_one_add`:
  `E_n^{(a)}(x + 1) + E_n^{(a)}(x) = 2 E_n^{(a-1)}(x)`.
* `TauCeti.higherOrderEuler_comp_neg_X`: the complementary argument theorem
  `E_n^{(a)}(-x) = (-1)ⁿ E_n^{(a)}(x + a)`.
* `TauCeti.egf_two_pow_mul_higherOrderEuler_eval`: `∑ 2ⁿ E_n^{(a)}(a/2) tⁿ/n! = (sech t)^a`.

## References

* S. Roman, *The Umbral Calculus*, Academic Press, 1984, §4.2.3, pp. 101–106.
* [DLMF] K. Dilcher, Bernoulli and Euler Polynomials, Chapter 24 of F. W. J. Olver,
  D. W. Lozier, R. F. Boisvert and C. W. Clark (eds.), *NIST Handbook of Mathematical
  Functions*, Cambridge University Press, 2010, 24.16.2, p. 596.
-/

public section

open Finset
open PowerSeries hiding C
open scoped Nat

namespace TauCeti

section Series

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- The exponential generating series `2/(eᵗ + 1) = ∑ Eₙ(0) tⁿ/n!` of the values at `0` of the Euler
polynomials, over a `ℚ`-algebra `A`. -/
noncomputable def eulerZeroPowerSeries : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ A ((Polynomial.euler n).eval 0 / n !)

/-- The coefficients of `2/(eᵗ + 1)` are `Eₙ(0)/n!`. -/
theorem coeff_eulerZeroPowerSeries (n : ℕ) :
    coeff n (eulerZeroPowerSeries A) = algebraMap ℚ A ((Polynomial.euler n).eval 0 / n !) :=
  coeff_mk _ _

/-- The series `2/(eᵗ + 1)` has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_eulerZeroPowerSeries : constantCoeff (eulerZeroPowerSeries A) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_eulerZeroPowerSeries]
  simp

/-- The series `2/(eᵗ + 1)` commutes with ring homomorphisms between `ℚ`-algebras. -/
@[simp]
theorem map_eulerZeroPowerSeries {B : Type*} [CommRing B] [Algebra ℚ B] (f : A →+* B) :
    map f (eulerZeroPowerSeries A) = eulerZeroPowerSeries B := by
  ext n
  rw [coeff_map, coeff_eulerZeroPowerSeries, coeff_eulerZeroPowerSeries, RingHom.map_rat_algebraMap]

/-- The defining property of `G = 2/(eᵗ + 1)`: `G (eᵗ + 1) = 2`. -/
theorem eulerZeroPowerSeries_mul_exp_add_one : eulerZeroPowerSeries A * (exp A + 1) = 2 := by
  have h := Polynomial.euler_generating_function (0 : A)
  rw [rescale_zero_apply, constantCoeff_exp, map_one, mul_one] at h
  rw [← h]
  congr 1
  ext n
  rw [coeff_eulerZeroPowerSeries, coeff_mk, map_smul, ← Polynomial.coeff_zero_eq_aeval_zero',
    Polynomial.coeff_zero_eq_eval_zero, Algebra.smul_def, ← map_mul, one_div_mul_eq_div]

variable {A} in
/-- If `g = 2/u`, then a series `p` with `p u = 2 r` is `g r`. -/
private theorem eq_mul_of_mul_eq_two {g u p r : A⟦X⟧} (hg : g * u = 2) (hp : p * u = 2 * r) :
    p = g * r := by
  have h2 : IsUnit (2 : A⟦X⟧) := (two_ne_zero' ℚ).isUnit.ofNat_of_algebra
  refine h2.mul_left_cancel ?_
  linear_combination g * hp - p * hg

/-- The reflection of `G = 2/(eᵗ + 1)`: `G(-t) = G(t) eᵗ`. -/
theorem rescale_neg_one_eulerZeroPowerSeries :
    rescale (-1) (eulerZeroPowerSeries A) = eulerZeroPowerSeries A * exp A := by
  have hG := eulerZeroPowerSeries_mul_exp_add_one A
  have hneg := congrArg (rescale (-1 : A)) hG
  rw [map_mul, map_add, map_one, map_ofNat] at hneg
  have hexp : exp A * rescale (-1) (exp A) = 1 := exp_mul_exp_neg_eq_one
  rw [← mul_one (rescale (-1) (eulerZeroPowerSeries A))]
  refine (eq_mul_of_mul_eq_two hneg ?_).symm
  linear_combination eulerZeroPowerSeries A * hexp + hG

/-- `G(2t) eᵗ = sech t` for `G = 2/(eᵗ + 1)`, where `sech t = ∑ 𝐄ₙ tⁿ/n!` is the exponential
generating function of the signed Euler numbers `𝐄ₙ`. -/
theorem rescale_two_eulerZeroPowerSeries_mul_exp :
    rescale 2 (eulerZeroPowerSeries A) * exp A = egf fun n ↦ (eulerNumber n : A) := by
  have hG := congrArg (rescale (2 : A)) (eulerZeroPowerSeries_mul_exp_add_one A)
  rw [map_mul, map_add, map_one, map_ofNat] at hG
  exact (eq_mul_of_mul_eq_two hG egf_eulerNumber_mul_rescale_two_exp_add_one).symm

variable {R : Type*} [CommRing R] [BinomialRing R] [Algebra R A]

/-- `G^a (eᵗ + 1) = 2 G^{a-1}` for the powers of `G = 2/(eᵗ + 1)`. -/
theorem binomialPow_eulerZeroPowerSeries_mul_exp_add_one (a : R) :
    (eulerZeroPowerSeries A).binomialPow a * (exp A + 1) =
      2 * (eulerZeroPowerSeries A).binomialPow (a - 1) := by
  have hG := constantCoeff_eulerZeroPowerSeries A
  have h := binomialPow_add hG (a - 1) 1
  rw [sub_add_cancel, binomialPow_one hG] at h
  linear_combination (exp A + 1) * h +
    (eulerZeroPowerSeries A).binomialPow (a - 1) * eulerZeroPowerSeries_mul_exp_add_one A

variable (R) in
/-- The power of order `-1` of `G = 2/(eᵗ + 1)` is `(eᵗ + 1)/2`: `2 G^{-1} = eᵗ + 1`. -/
theorem two_mul_binomialPow_eulerZeroPowerSeries_neg_one :
    2 * (eulerZeroPowerSeries A).binomialPow (-1 : R) = exp A + 1 := by
  simpa using (binomialPow_eulerZeroPowerSeries_mul_exp_add_one A (0 : R)).symm

/-- The reflection of the powers of `G = 2/(eᵗ + 1)`: `G(-t)^a = e^{at} G(t)^a`. -/
theorem rescale_neg_one_binomialPow_eulerZeroPowerSeries (a : R) :
    rescale (-1) ((eulerZeroPowerSeries A).binomialPow a) =
      rescale (algebraMap R A a) (exp A) * (eulerZeroPowerSeries A).binomialPow a := by
  have hG := constantCoeff_eulerZeroPowerSeries A
  rw [rescale_binomialPow hG, rescale_neg_one_eulerZeroPowerSeries,
    binomialPow_mul hG constantCoeff_exp, binomialPow_exp, mul_comm]

end Series

section Polynomial

open Polynomial (C aeval)

variable (K : Type*) [CommRing K] [Algebra ℚ K] [BinomialRing K]

/-- The **Euler polynomials of order `a`**: the Appell polynomials
`E_n^{(a)} = ∑_{k ≤ n} (n choose k) e_k X^{n-k}`, `e_k = k! [tᵏ] G^a`, of the formal power `G^a` of
`G = 2/(eᵗ + 1)`. -/
noncomputable def higherOrderEuler (a : K) (n : ℕ) : Polynomial K :=
  ((eulerZeroPowerSeries K).binomialPow a).appellPolynomial n

/-- The Euler polynomials of order `a` are the Appell polynomials of `(2/(eᵗ + 1))^a`. -/
theorem higherOrderEuler_def (a : K) (n : ℕ) :
    higherOrderEuler K a n = ((eulerZeroPowerSeries K).binomialPow a).appellPolynomial n :=
  (rfl)

variable {K}

/-- Ring homomorphisms map the Euler polynomials of order `a` to those of the order that is the
image of `a`. -/
theorem map_higherOrderEuler {L : Type*} [CommRing L] [Algebra ℚ L] [BinomialRing L] (f : K →+* L)
    (a : K) (n : ℕ) : (higherOrderEuler K a n).map f = higherOrderEuler L (f a) n := by
  rw [higherOrderEuler_def, higherOrderEuler_def, ← appellPolynomial_map,
    map_binomialPow (constantCoeff_eulerZeroPowerSeries K), map_eulerZeroPowerSeries]

/-- The **generating function of the Euler polynomials of order `a`** at a point `x` of a
commutative `K`-algebra `A`: `∑ E_n^{(a)}(x) tⁿ/n! = (2/(eᵗ + 1))^a e^{xt}` in `A⟦t⟧`. -/
theorem egf_aeval_higherOrderEuler {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra K A]
    (a : K) (x : A) :
    egf (fun n ↦ aeval x (higherOrderEuler K a n)) =
      (eulerZeroPowerSeries A).binomialPow a * rescale x (exp A) := by
  simp only [higherOrderEuler_def, egf_aeval_appellPolynomial]
  rw [map_algebraMap_binomialPow (constantCoeff_eulerZeroPowerSeries K), map_eulerZeroPowerSeries]

/-- The generating function of the Euler polynomials of order `a` at a point `x` of `K`:
`∑ E_n^{(a)}(x) tⁿ/n! = (2/(eᵗ + 1))^a e^{xt}` (DLMF 24.16.2 for integer order). -/
theorem higherOrderEuler_generating_function (a x : K) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ K (1 / n !) * (higherOrderEuler K a n).eval x) =
      (eulerZeroPowerSeries K).binomialPow a * rescale x (exp K) := by
  rw [← egf_aeval_higherOrderEuler]
  ext n
  simp

/-- The numbers `E_n^{(a)}(0)` are the coefficients of `(2/(eᵗ + 1))^a`, multiplied by `n!`. -/
theorem higherOrderEuler_eval_zero (a : K) (n : ℕ) :
    (higherOrderEuler K a n).eval 0 =
      n ! * coeff n ((eulerZeroPowerSeries K).binomialPow a) := by
  rw [higherOrderEuler_def, eval_zero_appellPolynomial]

/-- The coefficients of the Euler polynomials of order `a`, in terms of the values at `0`. -/
theorem coeff_higherOrderEuler (a : K) (n i : ℕ) :
    (higherOrderEuler K a n).coeff i =
      if i ≤ n then (n.choose i : K) * (higherOrderEuler K a (n - i)).eval 0 else 0 := by
  rw [higherOrderEuler_eval_zero, higherOrderEuler_def, coeff_appellPolynomial, Nat.cast_mul,
    mul_assoc]

/-- The expansion of the Euler polynomials of order `a` at `0`:
`E_n^{(a)} = ∑_{k ≤ n} (n choose k) E_k^{(a)}(0) X^{n-k}`. -/
theorem higherOrderEuler_eq_sum_eval_zero (a : K) (n : ℕ) :
    higherOrderEuler K a n = ∑ k ∈ range (n + 1),
      C (n.choose k * (higherOrderEuler K a k).eval 0) * Polynomial.X ^ (n - k) := by
  simp only [higherOrderEuler_eval_zero, higherOrderEuler_def K a n, appellPolynomial_def,
    Nat.cast_mul, mul_assoc]

/-- The Euler polynomials of order `a` are monic. -/
theorem monic_higherOrderEuler (a : K) (n : ℕ) : (higherOrderEuler K a n).Monic :=
  monic_appellPolynomial (constantCoeff_binomialPow (constantCoeff_eulerZeroPowerSeries K) a) n

/-- The Euler polynomial of order `a` and index `n` has degree `n`. -/
@[simp]
theorem natDegree_higherOrderEuler [Nontrivial K] (a : K) (n : ℕ) :
    (higherOrderEuler K a n).natDegree = n :=
  natDegree_appellPolynomial
    (constantCoeff_binomialPow (constantCoeff_eulerZeroPowerSeries K) a) n

/-- The Euler polynomial of index `0` is `1` at every order. -/
@[simp]
theorem higherOrderEuler_index_zero (a : K) : higherOrderEuler K a 0 = 1 := by
  rw [higherOrderEuler_def, appellPolynomial_zero_right,
    constantCoeff_binomialPow (constantCoeff_eulerZeroPowerSeries K), map_one]

/-- The Euler polynomials of order `0` are the powers of `X`. -/
@[simp]
theorem _root_.Nat.higherOrderEuler_zero (n : ℕ) :
    higherOrderEuler K 0 n = Polynomial.X ^ n := by
  rw [higherOrderEuler_def, binomialPow_zero, appellPolynomial_one_left]

/-- The Euler polynomials of order `1` are the Euler polynomials. -/
@[simp]
theorem _root_.Nat.higherOrderEuler_one (n : ℕ) :
    higherOrderEuler K 1 n = (Polynomial.euler n).map (algebraMap ℚ K) := by
  rw [higherOrderEuler_def, binomialPow_one (constantCoeff_eulerZeroPowerSeries K),
    ← map_eulerZeroPowerSeries ℚ (algebraMap ℚ K), appellPolynomial_map]
  congr 1
  rw [Polynomial.euler_eq_sum_eval_zero, appellPolynomial_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [coeff_eulerZeroPowerSeries, Algebra.algebraMap_self_apply, Nat.cast_mul, mul_assoc,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]

/-- The derivative of the Euler polynomials of order `a`: `(E_n^{(a)})' = n E_{n-1}^{(a)}`. At
`n = 0` both sides are `0`. -/
theorem derivative_higherOrderEuler (a : K) (n : ℕ) :
    Polynomial.derivative (higherOrderEuler K a n) =
      (n : Polynomial K) * higherOrderEuler K a (n - 1) :=
  derivative_appellPolynomial _ n

/-- The **addition formula of the Euler polynomials of higher order** at points `x`, `y` of a
commutative `K`-algebra:
`E_n^{(a+b)}(x + y) = ∑_{k ≤ n} (n choose k) E_k^{(a)}(x) E_{n-k}^{(b)}(y)`. -/
theorem aeval_add_higherOrderEuler_add {A : Type*} [CommSemiring A] [Algebra K A]
    (a b : K) (x y : A) (n : ℕ) :
    aeval (x + y) (higherOrderEuler K (a + b) n) =
      ∑ k ∈ range (n + 1), (n.choose k : A) * aeval x (higherOrderEuler K a k) *
        aeval y (higherOrderEuler K b (n - k)) := by
  simp only [higherOrderEuler_def]
  rw [binomialPow_add (constantCoeff_eulerZeroPowerSeries K), aeval_add_appellPolynomial_mul]

/-- The addition formula of the Euler polynomials of higher order at points of `K`. -/
theorem eval_add_higherOrderEuler_add (a b x y : K) (n : ℕ) :
    (higherOrderEuler K (a + b) n).eval (x + y) =
      ∑ k ∈ range (n + 1), (n.choose k : K) * (higherOrderEuler K a k).eval x *
        (higherOrderEuler K b (n - k)).eval y := by
  simpa only [Polynomial.coe_aeval_eq_eval] using aeval_add_higherOrderEuler_add a b x y n

/-- The **difference equation of the Euler polynomials of order `a`**:
`E_n^{(a)}(X + 1) + E_n^{(a)}(X) = 2 E_n^{(a-1)}(X)`. -/
theorem higherOrderEuler_comp_X_add_one_add (a : K) (n : ℕ) :
    (higherOrderEuler K a n).comp (Polynomial.X + 1) + higherOrderEuler K a n =
      2 * higherOrderEuler K (a - 1) n := by
  have h := binomialPow_eulerZeroPowerSeries_mul_exp_add_one K a
  rw [mul_add, mul_one, mul_comm _ (exp K), two_mul] at h
  have h' := appellPolynomial_rescale_exp_mul ((eulerZeroPowerSeries K).binomialPow a) 1 n
  rw [rescale_one, RingHom.id_apply, map_one] at h'
  simp only [higherOrderEuler_def]
  rw [← h', ← appellPolynomial_add, h, appellPolynomial_add, two_mul]

/-- The Euler polynomials of order `-1`: `2 E_n^{(-1)} = Xⁿ + (X + 1)ⁿ`. -/
theorem _root_.Nat.two_mul_higherOrderEuler_neg_one (n : ℕ) :
    2 * higherOrderEuler K (-1) n = Polynomial.X ^ n + (Polynomial.X + 1) ^ n := by
  have h := higherOrderEuler_comp_X_add_one_add (0 : K) n
  rw [zero_sub, Nat.higherOrderEuler_zero, Polynomial.X_pow_comp] at h
  rw [← h, add_comm]

/-- The **complementary argument theorem**: `E_n^{(a)}(-X) = (-1)ⁿ E_n^{(a)}(X + a)`. -/
theorem higherOrderEuler_comp_neg_X (a : K) (n : ℕ) :
    (higherOrderEuler K a n).comp (-Polynomial.X) =
      (-1) ^ n * (higherOrderEuler K a n).comp (Polynomial.X + C a) := by
  have h := appellPolynomial_rescale_comp_C_mul_X
    (rescale (-1) ((eulerZeroPowerSeries K).binomialPow a)) (-1) n
  rw [rescale_rescale, neg_one_mul, neg_neg, rescale_one, RingHom.id_apply,
    rescale_neg_one_binomialPow_eulerZeroPowerSeries, Algebra.algebraMap_self_apply,
    appellPolynomial_rescale_exp_mul] at h
  simpa [higherOrderEuler_def] using h

/-- **Euler numbers of order `a`**: the numbers `2ⁿ E_n^{(a)}(a/2)` have the exponential generating
function `(sech t)^a`, where `sech t = ∑ 𝐄ₙ tⁿ/n!` for the signed Euler numbers `𝐄ₙ`. -/
theorem egf_two_pow_mul_higherOrderEuler_eval (a : K) :
    egf (fun n ↦ 2 ^ n * (higherOrderEuler K a n).eval ((2⁻¹ : ℚ) • a)) =
      (egf fun n ↦ (eulerNumber n : K)).binomialPow a := by
  have hG := constantCoeff_eulerZeroPowerSeries K
  have h2 : 2 * ((2⁻¹ : ℚ) • a) = a := by
    rw [two_mul, ← add_smul]
    norm_num
  have h := egf_aeval_higherOrderEuler a ((2⁻¹ : ℚ) • a)
  simp only [Polynomial.coe_aeval_eq_eval] at h
  rw [← rescale_egf, h, map_mul, rescale_rescale, mul_comm _ (2 : K), h2,
    ← rescale_two_eulerZeroPowerSeries_mul_exp,
    binomialPow_mul (by rw [constantCoeff_rescale, hG]) constantCoeff_exp, binomialPow_exp,
    rescale_binomialPow hG, Algebra.algebraMap_self_apply]

/-- The Euler numbers of order `2`: `∑ 2ⁿ E_n^{(2)}(1) tⁿ/n! = sech² t`, where
`sech t = ∑ 𝐄ₙ tⁿ/n!` for the signed Euler numbers `𝐄ₙ`. -/
theorem egf_two_pow_mul_higherOrderEuler_two_eval_one :
    egf (fun n ↦ 2 ^ n * (higherOrderEuler K 2 n).eval 1) =
      (egf fun n ↦ (eulerNumber n : K)) ^ 2 := by
  have h2 : (2⁻¹ : ℚ) • (2 : K) = 1 := by
    rw [Algebra.smul_def, ← map_ofNat (algebraMap ℚ K) 2, ← map_mul]
    norm_num
  rw [← h2, egf_two_pow_mul_higherOrderEuler_eval, binomialPow_ofNat (by simp)]

end Polynomial

end TauCeti
