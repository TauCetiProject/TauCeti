/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.RingTheory.Polynomial.Jacobi.Gegenbauer
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Polynomial solutions of Gauss's hypergeometric equation

For a polynomial `r`, the left side of Gauss's hypergeometric equation (DLMF 15.10.1)

`X (1 - X) r'' + (c - (a + b + 1) X) r' - a b r`

has the coefficient `(k + 1) (c + k) rₖ₊₁ - (a + k) (b + k) rₖ` at `Xᵏ`. So when `c` is not a
nonpositive integer, a polynomial solution is determined by its constant coefficient: it is
`r(0)` times the hypergeometric coefficients `(a)ₖ (b)ₖ / ((c)ₖ k!)`. The terminating series
`∑_{k ≤ N} (-N)ₖ (b)ₖ / ((c)ₖ k!) Xᵏ` is such a solution, and when `a + b + 1 = 2 c` the equation is
invariant under the reflection `X ↦ 1 - X`.

## Main results

* `TauCeti.coeff_gaussEquation`: the coefficients of the left side of Gauss's equation.
* `TauCeti.coeff_eq_coeff_zero_mul_of_gaussEquation`: a polynomial solution is its constant
  coefficient times the hypergeometric coefficients.
* `TauCeti.gaussEquation_of_coeff_eq`: a polynomial whose coefficients are the hypergeometric
  coefficients solves Gauss's equation.
* `TauCeti.gaussEquation_comp_one_sub_X`: the reflection symmetry for `a + b + 1 = 2 c`.
* `TauCeti.ordinaryHypergeometricPolynomial N b c`: the terminating series
  `₂F₁(-N, b; c; X) = ∑_{k ≤ N} (-N)ₖ (b)ₖ / ((c)ₖ k!) Xᵏ`, with its coefficients
  (`TauCeti.coeff_ordinaryHypergeometricPolynomial`), its values, which are the values of the
  terminating hypergeometric function
  (`TauCeti.ordinaryHypergeometricPolynomial_eval_eq_ordinaryHypergeometric`), its image under
  a ring homomorphism (`TauCeti.map_ordinaryHypergeometricPolynomial`), Gauss's equation
  (`TauCeti.gaussEquation_ordinaryHypergeometricPolynomial`), its degree
  (`TauCeti.natDegree_ordinaryHypergeometricPolynomial`), its derivative
  (`TauCeti.derivative_ordinaryHypergeometricPolynomial`) and the reflection
  `₂F₁(-N, b; c; 1 - X) = (-1) ^ N ₂F₁(-N, b; c; X)` for `-N + b + 1 = 2 c`
  (`TauCeti.ordinaryHypergeometricPolynomial_comp_one_sub_X`).
* `Polynomial.gegenbauer_eq_C_mul_ordinaryHypergeometricPolynomial_comp`: the hypergeometric form
  of the Gegenbauer polynomial (DLMF 18.5.9),
  `C_l^{(λ)}(X) = ((2λ)_l / l!) ₂F₁(-l, l + 2λ; λ + 1/2; (1 - X)/2)` when `(λ + 1/2)_l ≠ 0`.

## References

* NIST Digital Library of Mathematical Functions, equations 15.2.1, 15.5.1, 15.10.1 and 18.5.9.
-/

public section

open Polynomial

open scoped Nat

namespace TauCeti

section CommRing

variable {R : Type*} [CommRing R]

/-- The coefficient of `Xᵏ` in `X (1 - X) r'' + (c - (a + b + 1) X) r' - a b r`, the left side of
Gauss's hypergeometric equation, is `(k + 1) (c + k) rₖ₊₁ - (a + k) (b + k) rₖ`. -/
theorem coeff_gaussEquation (a b c : R) (r : R[X]) (k : ℕ) :
    (X * (1 - X) * derivative (derivative r) + (C c - C (a + b + 1) * X) * derivative r -
        C (a * b) * r).coeff k =
      (k + 1) * (c + k) * r.coeff (k + 1) - (a + k) * (b + k) * r.coeff k := by
  have h : X * (1 - X) * derivative (derivative r) + (C c - C (a + b + 1) * X) * derivative r -
      C (a * b) * r = X * derivative (derivative r) - X * (X * derivative (derivative r)) +
        C c * derivative r - C (a + b + 1) * (X * derivative r) - C (a * b) * r := by ring
  rw [h]
  rcases k with _ | _ | k <;>
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero,
      coeff_derivative] <;>
    push_cast <;> ring

/-- When `a + b + 1 = 2 c`, the left side of Gauss's hypergeometric equation commutes with the
reflection `X ↦ 1 - X`: the operator applied to `r (1 - X)` is the operator applied to `r`,
composed with `1 - X`. -/
theorem gaussEquation_comp_one_sub_X {a b c : R} (h : a + b + 1 = 2 * c) (r : R[X]) :
    X * (1 - X) * derivative (derivative (r.comp (1 - X))) +
        (C c - C (a + b + 1) * X) * derivative (r.comp (1 - X)) - C (a * b) * r.comp (1 - X) =
      (X * (1 - X) * derivative (derivative r) + (C c - C (a + b + 1) * X) * derivative r -
        C (a * b) * r).comp (1 - X) := by
  simp only [derivative_comp_one_sub_X, derivative_neg, neg_neg, h, map_mul, sub_comp, add_comp,
    mul_comp, X_comp, C_comp, one_comp]
  rw [C_ofNat]
  ring

end CommRing

section Field

variable {K : Type*} [Field K]

/-- The terminating hypergeometric polynomial
`₂F₁(-N, b; c; X) = ∑_{k ≤ N} (-N)ₖ (b)ₖ / ((c)ₖ k!) Xᵏ`. When `c` is a nonpositive integer
`-j` with `j < N`, a denominator vanishes and the coefficients from `j + 1` on are junk. -/
noncomputable def ordinaryHypergeometricPolynomial (N : ℕ) (b c : K) : K[X] :=
  ∑ k ∈ Finset.range (N + 1), C (ordinaryHypergeometricCoefficient (-N : K) b c k) * X ^ k

/-- The terminating hypergeometric polynomial as its sum
`∑_{k ≤ N} (-N)ₖ (b)ₖ / ((c)ₖ k!) Xᵏ`. -/
theorem ordinaryHypergeometricPolynomial_def (N : ℕ) (b c : K) :
    ordinaryHypergeometricPolynomial N b c =
      ∑ k ∈ Finset.range (N + 1), C (ordinaryHypergeometricCoefficient (-N : K) b c k) * X ^ k := by
  rw [ordinaryHypergeometricPolynomial]

/-- The coefficients of the terminating hypergeometric polynomial are the hypergeometric
coefficients `(-N)ₖ (b)ₖ / ((c)ₖ k!)`, for every `k`: past `N` both vanish. -/
@[simp]
theorem coeff_ordinaryHypergeometricPolynomial (N : ℕ) (b c : K) (k : ℕ) :
    (ordinaryHypergeometricPolynomial N b c).coeff k =
      ordinaryHypergeometricCoefficient (-N : K) b c k := by
  simp only [ordinaryHypergeometricPolynomial_def, finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · simp [ascPochhammer_eval_neg_natCast_of_lt (not_lt.mp hk |>.trans_lt' (Nat.lt_succ_self N))]

/-- Mapping the coefficients of the terminating hypergeometric polynomial along a ring
homomorphism `f` maps its parameters: `₂F₁(-N, b; c; X)` goes to `₂F₁(-N, f b; f c; X)`. -/
@[simp]
theorem map_ordinaryHypergeometricPolynomial {L : Type*} [Field L] (f : K →+* L) (N : ℕ)
    (b c : K) :
    (ordinaryHypergeometricPolynomial N b c).map f =
      ordinaryHypergeometricPolynomial N (f b) (f c) := by
  -- the rising factorials commute with `f`
  have hpoch (k : ℕ) (r : K) :
      f ((ascPochhammer K k).eval r) = (ascPochhammer L k).eval (f r) := by
    rw [← eval₂_at_apply, ← eval_map, ascPochhammer_map]
  ext k
  simp only [coeff_map, coeff_ordinaryHypergeometricPolynomial, ordinaryHypergeometricCoefficient,
    map_mul, map_inv₀, map_natCast, hpoch, map_neg]

/-- Evaluated at `z`, the terminating hypergeometric polynomial is the terminating hypergeometric
function: `₂F₁(-N, b; c; X)` at `X = z` is `₂F₁(-N, b; c; z)`. -/
theorem ordinaryHypergeometricPolynomial_eval_eq_ordinaryHypergeometric [TopologicalSpace K]
    [IsTopologicalRing K] (N : ℕ) (b c z : K) :
    (ordinaryHypergeometricPolynomial N b c).eval z = ₂F₁ (-N : K) b c z := by
  rw [ordinaryHypergeometric_neg_nat_eq_sum, ordinaryHypergeometricPolynomial_def,
    eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul]

variable [CharZero K]

/-- **Polynomial solutions of Gauss's equation.** If `c` is not a nonpositive integer and the
polynomial `r` satisfies `X (1 - X) r'' + (c - (a + b + 1) X) r' = a b r`, then each coefficient of
`r` is `r(0)` times the hypergeometric coefficient `(a)ₖ (b)ₖ / ((c)ₖ k!)`. -/
theorem coeff_eq_coeff_zero_mul_of_gaussEquation {a b c : K} (hc : ∀ k : ℕ, (k : K) ≠ -c)
    {r : K[X]} (hr : X * (1 - X) * derivative (derivative r) +
      (C c - C (a + b + 1) * X) * derivative r - C (a * b) * r = 0) (k : ℕ) :
    r.coeff k = r.coeff 0 * ordinaryHypergeometricCoefficient a b c k := by
  induction k with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ k ih =>
    have hk := coeff_gaussEquation a b c r k
    rw [hr, coeff_zero, ih] at hk
    have hk₁ : (k : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
    have hk₂ : c + k ≠ 0 := fun h ↦ hc k (by linear_combination h)
    rw [ordinaryHypergeometricCoefficient_add_one, mul_left_comm, div_mul_eq_mul_div,
      eq_div_iff (mul_ne_zero hk₁ hk₂)]
    linear_combination -hk

/-- **Gauss's equation for the hypergeometric coefficients.** If `c` is not a nonpositive integer
and the coefficients of the polynomial `r` are the hypergeometric coefficients
`(a)ₖ (b)ₖ / ((c)ₖ k!)`, then `X (1 - X) r'' + (c - (a + b + 1) X) r' = a b r`: this is the
power-series equation `TauCeti.mk_ordinaryHypergeometricCoefficient_gaussEquation` read on the
polynomial `r`. -/
theorem gaussEquation_of_coeff_eq {a b c : K} (hc : ∀ k : ℕ, (k : K) ≠ -c) {r : K[X]}
    (hr : ∀ k, r.coeff k = ordinaryHypergeometricCoefficient a b c k) :
    X * (1 - X) * derivative (derivative r) + (C c - C (a + b + 1) * X) * derivative r -
      C (a * b) * r = 0 := by
  have hF : (r : PowerSeries K) = PowerSeries.mk (ordinaryHypergeometricCoefficient a b c) :=
    PowerSeries.ext fun k ↦ by rw [Polynomial.coeff_coe, PowerSeries.coeff_mk, hr]
  have h := mk_ordinaryHypergeometricCoefficient_gaussEquation a b c hc
  rw [← hF, PowerSeries.derivative_coe, PowerSeries.derivative_coe] at h
  rw [sub_eq_zero]
  refine Polynomial.coe_injective (R := K) ?_
  simpa only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_C, Polynomial.coe_X] using h

/-- **Gauss's equation** for the terminating hypergeometric polynomial `₂F₁(-N, b; c; X)`, when
`c` is not a nonpositive integer. -/
theorem gaussEquation_ordinaryHypergeometricPolynomial (N : ℕ) {b c : K}
    (hc : ∀ k : ℕ, (k : K) ≠ -c) :
    X * (1 - X) * derivative (derivative (ordinaryHypergeometricPolynomial N b c)) +
        (C c - C (-N + b + 1) * X) * derivative (ordinaryHypergeometricPolynomial N b c) -
      C (-N * b) * ordinaryHypergeometricPolynomial N b c = 0 :=
  gaussEquation_of_coeff_eq hc (coeff_ordinaryHypergeometricPolynomial N b c)

/-- **Derivative** of the terminating hypergeometric polynomial (DLMF 15.5.1):
`d/dX ₂F₁(-(N + 1), b; c; X) = (-(N + 1) b / c) ₂F₁(-N, b + 1; c + 1; X)`. With the convention
`x / 0 = 0` this holds for all parameters. -/
theorem derivative_ordinaryHypergeometricPolynomial (N : ℕ) (b c : K) :
    derivative (ordinaryHypergeometricPolynomial (N + 1) b c) =
      C (-(N + 1) * b / c) * ordinaryHypergeometricPolynomial N (b + 1) (c + 1) := by
  ext k
  rw [coeff_derivative, coeff_C_mul, coeff_ordinaryHypergeometricPolynomial,
    coeff_ordinaryHypergeometricPolynomial]
  have hN : -((N : K) + 1) + 1 = -N := by ring
  have hk : (k : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  -- `(a)ₖ₊₁ = a (a + 1)ₖ` for each of the three Pochhammer symbols, and `(k + 1)! = (k + 1) k!`
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_left, eval_mul, eval_X,
    eval_comp, eval_add, eval_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    hN, div_eq_mul_inv, mul_inv]
  field_simp

/-- The top coefficient `(-N)_N (b)_N / ((c)_N N!)` of the terminating hypergeometric polynomial
is nonzero when neither `b` nor `c` is one of `0, -1, …, -(N - 1)`. -/
theorem coeff_ordinaryHypergeometricPolynomial_self_ne_zero {N : ℕ} {b c : K}
    (hb : ∀ j < N, (j : K) ≠ -b) (hc : ∀ j < N, (j : K) ≠ -c) :
    (ordinaryHypergeometricPolynomial N b c).coeff N ≠ 0 := by
  rw [coeff_ordinaryHypergeometricPolynomial]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (inv_ne_zero ?_)
  · exact inv_ne_zero (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
  · intro h
    obtain ⟨j, hj, he⟩ := (ascPochhammer_eval_eq_zero_iff ..).mp h
    rw [neg_neg, Nat.cast_inj] at he
    omega
  · intro h
    obtain ⟨j, hj, he⟩ := (ascPochhammer_eval_eq_zero_iff ..).mp h
    exact hb j hj he
  · intro h
    obtain ⟨j, hj, he⟩ := (ascPochhammer_eval_eq_zero_iff ..).mp h
    exact hc j hj he

/-- The terminating hypergeometric polynomial `₂F₁(-N, b; c; X)` has degree `N` when neither `b`
nor `c` is one of `0, -1, …, -(N - 1)`. -/
theorem natDegree_ordinaryHypergeometricPolynomial {N : ℕ} {b c : K}
    (hb : ∀ j < N, (j : K) ≠ -b) (hc : ∀ j < N, (j : K) ≠ -c) :
    (ordinaryHypergeometricPolynomial N b c).natDegree = N := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_
    (coeff_ordinaryHypergeometricPolynomial_self_ne_zero hb hc)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_ordinaryHypergeometricPolynomial, ordinaryHypergeometricCoefficient,
    ascPochhammer_eval_neg_natCast_of_lt (by exact_mod_cast hk)]
  simp

/-- **Reflection.** When `-N + b + 1 = 2 c`, `b` is not one of `0, -1, …, -(N - 1)` and `c` is
not a nonpositive integer, the reflection `X ↦ 1 - X` multiplies the terminating hypergeometric
polynomial `₂F₁(-N, b; c; X)` by `(-1) ^ N`. -/
theorem ordinaryHypergeometricPolynomial_comp_one_sub_X {N : ℕ} {b c : K}
    (h : -N + b + 1 = 2 * c) (hb : ∀ j < N, (j : K) ≠ -b) (hc : ∀ k : ℕ, (k : K) ≠ -c) :
    (ordinaryHypergeometricPolynomial N b c).comp (1 - X) =
      (-1) ^ N * ordinaryHypergeometricPolynomial N b c := by
  set q := ordinaryHypergeometricPolynomial N b c
  have hq : q.natDegree = N := natDegree_ordinaryHypergeometricPolynomial hb fun j _ ↦ hc j
  have hr := gaussEquation_comp_one_sub_X h q
  rw [gaussEquation_ordinaryHypergeometricPolynomial N hc, zero_comp] at hr
  have hcoeff (k : ℕ) : (q.comp (1 - X)).coeff k = (q.comp (1 - X)).coeff 0 * q.coeff k := by
    rw [coeff_eq_coeff_zero_mul_of_gaussEquation hc hr, coeff_ordinaryHypergeometricPolynomial]
  -- compare the coefficients of `X ^ N`: the reflection multiplies the leading one by `(-1) ^ N`
  have h1 : (1 - X : K[X]) = C (-1) * X + C 1 := by
    rw [map_neg, map_one]
    ring
  have hd : (1 - X : K[X]).natDegree = 1 := by
    rw [h1]
    exact natDegree_linear (by norm_num)
  have hl : (1 - X : K[X]).leadingCoeff = -1 := by
    rw [h1]
    exact leadingCoeff_linear (by norm_num)
  have hlead : (q.comp (1 - X)).coeff N = q.coeff N * (-1) ^ N := by
    have h := coeff_comp_degree_mul_degree (p := q) (q := 1 - X) (by rw [hd]; norm_num)
    rwa [hd, hl, mul_one, leadingCoeff, hq] at h
  have h0 : (q.comp (1 - X)).coeff 0 = (-1) ^ N := by
    have := hcoeff N
    rw [hlead, mul_comm] at this
    exact (mul_right_cancel₀
      (coeff_ordinaryHypergeometricPolynomial_self_ne_zero hb fun j _ ↦ hc j) this).symm
  ext k
  rw [show ((-1 : K[X]) ^ N) = C ((-1) ^ N) by simp, coeff_C_mul, hcoeff, h0]

end Field

end TauCeti

namespace Polynomial

open TauCeti

/-- The **hypergeometric form of the Gegenbauer polynomial** (DLMF 18.5.9): over a field of
characteristic zero, when `(λ + 1/2)_l ≠ 0`,
`C_l^{(λ)}(X) = ((2λ)_l / l!) ₂F₁(-l, l + 2λ; λ + 1/2; (1 - X)/2)`. The coefficients of `uᵏ` in
`C_l^{(λ)}(1 + u)` (`Polynomial.eval_one_add_gegenbauer`) are matched by the duplication formula
`(2λ)₂ₖ = 4ᵏ (λ)ₖ (λ + 1/2)ₖ`. -/
theorem gegenbauer_eq_C_mul_ordinaryHypergeometricPolynomial_comp {K : Type*} [Field K]
    [CharZero K] (lam : K) (l : ℕ) (h : (ascPochhammer K l).eval (lam + 1 / 2) ≠ 0) :
    gegenbauer lam l = C ((ascPochhammer K l).eval (2 * lam) / l !) *
      (ordinaryHypergeometricPolynomial l (l + 2 * lam) (lam + 1 / 2)).comp
        (C (1 / 2) * (1 - X)) := by
  refine Polynomial.funext fun x ↦ ?_
  obtain ⟨u, rfl⟩ : ∃ u, x = 1 + u := ⟨x - 1, by ring⟩
  rw [eval_one_add_gegenbauer, eval_mul, eval_C, eval_comp, ordinaryHypergeometricPolynomial_def,
    eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc : (ascPochhammer K k).eval (lam + 1 / 2) ≠ 0 := ascPochhammer_eval_ne_zero_of_le hkl h
  -- `4ᵏ (λ)ₖ (λ + 1/2)ₖ (2λ + 2k)_{l-k} = (2λ)_{l+k} = (2λ)_l (2λ + l)ₖ`
  have key : 4 ^ k * (ascPochhammer K k).eval lam * (ascPochhammer K k).eval (lam + 1 / 2) *
      (ascPochhammer K (l - k)).eval (2 * lam + 2 * k) =
        (ascPochhammer K l).eval (2 * lam) * (ascPochhammer K k).eval (2 * lam + l) := by
    rw [← ascPochhammer_eval_two_mul, show (2 : K) * k = ((2 * k : ℕ) : K) by push_cast; ring,
      ← ascPochhammer_add_eval, ← ascPochhammer_add_eval, show 2 * k + (l - k) = l + k by omega]
  have hfac : (l.choose k : K) * k ! * (l - k)! = l ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkl
  have hu : (1 / 2 * (1 - (1 + u)) : K) ^ k = (-1) ^ k * u ^ k / 2 ^ k := by
    rw [show (1 / 2 * (1 - (1 + u)) : K) = -1 * u / 2 by ring, div_pow, mul_pow]
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one,
    ordinaryHypergeometricCoefficient_eq_div, ascPochhammer_eval_neg_natCast, ← eval_eq_smeval,
    Rat.smul_def, hu]
  rw [add_comm (l : K) (2 * lam), ← hfac]
  push_cast
  generalize (ascPochhammer K k).eval lam = L at key ⊢
  generalize (ascPochhammer K k).eval (lam + 1 / 2) = P at key hc ⊢
  generalize (ascPochhammer K (l - k)).eval (2 * lam + 2 * k) = Q at key ⊢
  generalize (ascPochhammer K l).eval (2 * lam) = A at key ⊢
  generalize (ascPochhammer K k).eval (2 * lam + l) = R at key ⊢
  have : ((l - k)! : K) ≠ 0 := by positivity
  have : (l.choose k : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkl).ne'
  field_simp
  rw [← pow_mul, ← pow_mul, mul_comm k 2, pow_mul, pow_mul, neg_one_sq, one_pow, mul_one,
    show (2 : K) ^ 2 = 4 by norm_num]
  linear_combination u ^ k * key

end Polynomial
