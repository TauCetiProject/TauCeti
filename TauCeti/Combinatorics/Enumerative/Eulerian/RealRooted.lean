/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Polynomial.NormalPolynomial
public import TauCeti.Combinatorics.Enumerative.Eulerian
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import TauCeti.Algebra.Polynomial.Homogenize.Evaluation
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Eval.Monotone
import TauCeti.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Real zeros and log-concavity of the rows of Eulerian numbers

Write `A(n, q) = TauCeti.eulerianNumber n q` and `Gₙ = TauCeti.eulerianPolynomial n`, so that
`Gₙ = ∑_q A(n, q) X^q`, a monic polynomial of degree `n - 1`
(`TauCeti.monic_eulerianPolynomial`). This file proves that `Gₙ` has `n - 1` distinct real
roots, all negative. Consequently `Gₙ` is a product of linear factors `X + ρ` with `ρ > 0`, so
its coefficients form a log-concave sequence without internal zeros:

  `A(n, q) A(n, q + 2) ≤ A(n, q + 1)²` for all `n, q`.

Together with the closure of such sequences under products of polynomials
(`Polynomial.IsNormal.mul`), this is the input for the log-concavity of the self-convolutions of
Eulerian rows, among them the law of the difference of two independent descent numbers.

## Main results

* `TauCeti.splits_map_eulerianPolynomial` — `Gₙ` splits over `ℝ`.
* `TauCeti.nodup_roots_map_eulerianPolynomial`, `TauCeti.card_roots_map_eulerianPolynomial` — its
  real roots are simple, and there are `n - 1` of them.
* `TauCeti.neg_of_mem_roots_map_eulerianPolynomial` — every real root of `Gₙ` is negative.
* `TauCeti.isNormal_eulerianPolynomial` — `Gₙ` is a normal polynomial: its coefficients are
  nonnegative and log-concave, with no internal zeros.
* `TauCeti.eulerianNumber_mul_eulerianNumber_add_two_le_sq` — log-concavity of the Eulerian rows.

## Implementation notes

The classical proof (Frobenius) applies Rolle's theorem to `x Gₙ(x) / (1 - x)^(n + 1)`, whose
derivative is `Gₙ₊₁(x) / (1 - x)^(n + 2)`. We run it on polynomials: under `x = 1 - y⁻¹` the
function `x Gₙ(x) / (1 - x)^(n + 1)` becomes `(y - 1) Pₙ(y)` for the polynomial
`Pₙ = ∑_q A(n, q) (X - 1)^q X^(n - q)`. This is the degree-`n` homogenization of `Gₙ` evaluated
at `(X - 1, X)`, so `Pₙ(y) = yⁿ Gₙ(1 - y⁻¹)` by `Polynomial.eval_homogenize`. By the Eulerian
recurrence and `Polynomial.X_mul_derivative_X_sub_C_pow_succ_mul_X_pow`,
`Pₙ₊₁ = X ((X - 1) Pₙ)'`. Since `Pₙ(1) = 1` and `((X - 1) Pₙ)'(0) = (-1)ⁿ`, the root count of
Rolle's theorem for real polynomials (`Polynomial.card_roots_toFinset_le_derivative`) and
`Polynomial.card_roots_toFinset_X_sub_C_mul` show by induction that `Pₙ` has `n` distinct
real roots. The injective map `y ↦ 1 - y⁻¹` sends the nonzero ones, at least `n - 1` of them, to
distinct roots of `Gₙ`, which has degree `n - 1`. Log-concavity then follows from the
factorization of `Gₙ` and the normality of products of normal polynomials (Basu–Pollack–Roy,
Lemmas 2.41 and 2.43).

## References

* Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press,
  2012, Exercises 1.49 and 1.50, p. 124, with their solutions, p. 177.
* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer,
  2006, Lemmas 2.41 and 2.43, pp. 47–48.
-/

public section

open Polynomial Finset

namespace TauCeti

/-! ### The auxiliary polynomials `Pₙ` -/

/-- The polynomial `Pₙ = ∑_q A(n, q) (X - 1)^q X^(n - q)`: the degree-`n` homogenization of `Gₙ`
evaluated at `(X - 1, X)`, whose value at `y ≠ 0` is `yⁿ Gₙ(1 - y⁻¹)`. -/
private noncomputable def eulerianAux (n : ℕ) : ℝ[X] :=
  MvPolynomial.aeval ![X - 1, X] (((eulerianPolynomial n).map (Int.castRingHom ℝ)).homogenize n)

/-- The expansion `Pₙ = ∑_q A(n, q) (X - 1)^q X^(n - q)`. -/
private theorem eulerianAux_eq_sum (n : ℕ) :
    eulerianAux n =
      ∑ q ∈ range (n + 1), C (eulerianNumber n q : ℝ) * (X - 1) ^ q * X ^ (n - q) := by
  rw [eulerianAux, aeval_homogenize_eq_sum]
  simpa only [mul_assoc, C_eq_algebraMap, coeff_map, coeff_eulerianPolynomial, eq_intCast,
    Int.cast_natCast] using Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l => C (eulerianNumber n k : ℝ) * ((X - 1) ^ k * X ^ l)) n

/-- The image of the `q`-th summand of `Pₙ` under `p ↦ X ((X - 1) p)'`, computed from the
derivative of the basis polynomial `(X - 1)^(q + 1) X^(n - q)`. -/
private theorem X_mul_derivative_X_sub_one_mul_eulerianAux_term {n q : ℕ} (hqn : q ≤ n) :
    X * derivative ((X - 1) * (C (eulerianNumber n q : ℝ) * (X - 1) ^ q * X ^ (n - q))) =
      C ((eulerianNumber n q : ℝ) * (q + 1)) * (X - 1) ^ q * X ^ (n + 1 - q) +
        C ((eulerianNumber n q : ℝ) * ((n : ℝ) - q)) * (X - 1) ^ (q + 1) * X ^ (n - q) := by
  have hbasis := X_mul_derivative_X_sub_C_pow_succ_mul_X_pow (1 : ℝ) q (n - q)
  rw [C_1, ← Nat.sub_add_comm hqn, Nat.cast_sub hqn] at hbasis
  have hregroup : (X - 1) * (C (eulerianNumber n q : ℝ) * (X - 1) ^ q * X ^ (n - q)) =
      C (eulerianNumber n q : ℝ) * ((X - 1) ^ (q + 1) * X ^ (n - q)) := by
    ring
  rw [hregroup, derivative_C_mul, mul_left_comm, hbasis, C_mul, C_mul]
  ring

/-- Under `x = 1 - y⁻¹` the Eulerian recurrence reads `Pₙ₊₁ = X ((X - 1) Pₙ)'`. -/
private theorem eulerianAux_succ (n : ℕ) :
    eulerianAux (n + 1) = X * derivative ((X - 1) * eulerianAux n) := by
  -- The first family of terms, shifted by one: the term added at `q = n + 1` vanishes since
  -- `A(n, n + 1) = 0`, and the term at `q = 0` is `X^(n + 1)` since `A(n, 0) = 1`.
  have hfirst : ∑ q ∈ range (n + 1),
      C ((eulerianNumber n q : ℝ) * (q + 1)) * (X - 1) ^ q * X ^ (n + 1 - q) =
        X ^ (n + 1) + ∑ q ∈ range (n + 1),
          C ((eulerianNumber n (q + 1) : ℝ) * (q + 2)) * (X - 1) ^ (q + 1) * X ^ (n - q) := by
    have hA : eulerianNumber n (n + 1) = 0 := eulerianNumber_eq_zero_of_sub_one_lt (by omega)
    calc _ = ∑ q ∈ range (n + 1 + 1),
            C ((eulerianNumber n q : ℝ) * (q + 1)) * (X - 1) ^ q * X ^ (n + 1 - q) := by
          simp [sum_range_succ _ (n + 1), hA]
      _ = _ := by
          rw [sum_range_succ', add_comm]
          refine congrArg₂ (· + ·) (by simp [eulerianNumber_zero_right])
            (sum_congr rfl fun q _ => ?_)
          rw [Nat.add_sub_add_right, Nat.cast_add_one, add_assoc, one_add_one_eq_two]
  calc eulerianAux (n + 1)
      = X ^ (n + 1) + ∑ q ∈ range (n + 1),
          C (eulerianNumber (n + 1) (q + 1) : ℝ) * (X - 1) ^ (q + 1) * X ^ (n - q) := by
        rw [eulerianAux_eq_sum, sum_range_succ', add_comm]
        simp [eulerianNumber_zero_right]
    -- The Eulerian recurrence, coefficientwise.
    _ = X ^ (n + 1) + ∑ q ∈ range (n + 1),
          (C ((eulerianNumber n (q + 1) : ℝ) * (q + 2)) * (X - 1) ^ (q + 1) * X ^ (n - q) +
            C ((eulerianNumber n q : ℝ) * ((n : ℝ) - q)) * (X - 1) ^ (q + 1) * X ^ (n - q)) := by
        refine congrArg (X ^ (n + 1) + ·) (sum_congr rfl fun q hq => ?_)
        have hqn : q ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hq)
        rw [eulerianNumber_succ_succ]
        push_cast [Nat.cast_sub hqn]
        simp only [C_add, C_mul]
        ring
    _ = ∑ q ∈ range (n + 1),
          (C ((eulerianNumber n q : ℝ) * (q + 1)) * (X - 1) ^ q * X ^ (n + 1 - q) +
            C ((eulerianNumber n q : ℝ) * ((n : ℝ) - q)) * (X - 1) ^ (q + 1) * X ^ (n - q)) := by
        rw [sum_add_distrib, sum_add_distrib, hfirst, add_assoc]
    _ = ∑ q ∈ range (n + 1),
          X * derivative ((X - 1) * (C (eulerianNumber n q : ℝ) * (X - 1) ^ q * X ^ (n - q))) :=
        sum_congr rfl fun q hq => (X_mul_derivative_X_sub_one_mul_eulerianAux_term
          (Nat.lt_succ_iff.1 (mem_range.1 hq))).symm
    _ = X * derivative ((X - 1) * eulerianAux n) := by
        simp only [eulerianAux_eq_sum, mul_sum, derivative_sum]

/-- `Pₙ(y) = yⁿ Gₙ(1 - y⁻¹)` for `y ≠ 0`. -/
private theorem eval_eulerianAux {y : ℝ} (hy : y ≠ 0) (n : ℕ) :
    (eulerianAux n).eval y =
      y ^ n * ((eulerianPolynomial n).map (Int.castRingHom ℝ)).eval (1 - y⁻¹) := by
  have hdeg : ((eulerianPolynomial n).map (Int.castRingHom ℝ)).natDegree ≤ n := by
    rw [(monic_eulerianPolynomial n).natDegree_map, natDegree_eulerianPolynomial]
    exact Nat.sub_le n 1
  -- Evaluating `X - 1` and `X` at `y` gives the point `(y - 1, y)`.
  have hpt : (fun i => aeval y ((![X - 1, X] : Fin 2 → ℝ[X]) i)) = ![y - 1, y] := by
    ext i
    fin_cases i <;> simp
  rw [eulerianAux, ← coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, hpt,
    MvPolynomial.aeval_eq_eval, eval_homogenize hdeg _ (by simpa using hy)]
  simp [sub_div, div_self hy, mul_comm]

private theorem eval_one_eulerianAux (n : ℕ) : (eulerianAux n).eval 1 = 1 := by
  induction n with
  | zero => simp [eulerianAux_eq_sum]
  | succ n ih => simp [eulerianAux_succ, derivative_mul, ih]

/-- `((X - 1) Pₙ)'(0) = (-1)ⁿ`. -/
private theorem eval_zero_derivative_X_sub_one_mul_eulerianAux (n : ℕ) :
    (derivative ((X - 1) * eulerianAux n)).eval 0 = (-1) ^ n := by
  induction n with
  | zero => simp [eulerianAux_eq_sum]
  | succ n ih =>
    rw [pow_succ, ← ih]
    simp [eulerianAux_succ, derivative_mul]

/-- `Pₙ` has at least `n` distinct real roots. -/
private theorem le_card_roots_toFinset_eulerianAux (n : ℕ) :
    n ≤ (eulerianAux n).roots.toFinset.card := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h1 := card_roots_toFinset_X_sub_C_mul (a := 1)
      (by rw [eval_one_eulerianAux]; exact one_ne_zero : (eulerianAux n).eval 1 ≠ 0)
    have h2 := card_roots_toFinset_le_derivative ((X - C 1) * eulerianAux n)
    have h3 := card_roots_toFinset_X_sub_C_mul (a := 0)
      (p := derivative ((X - C 1) * eulerianAux n))
      (by
        rw [C_1, eval_zero_derivative_X_sub_one_mul_eulerianAux]
        exact pow_ne_zero _ (by norm_num))
    rw [C_1] at h1 h2 h3
    rw [C_0, sub_zero, ← eulerianAux_succ] at h3
    rw [h3]
    omega

/-! ### Real-rootedness -/

/-- The Eulerian polynomial over `ℝ` has at least `n - 1` distinct real roots. -/
private theorem sub_one_le_card_roots_toFinset_map_eulerianPolynomial (n : ℕ) :
    n - 1 ≤ ((eulerianPolynomial n).map (Int.castRingHom ℝ)).roots.toFinset.card := by
  have hG : (eulerianPolynomial n).map (Int.castRingHom ℝ) ≠ 0 :=
    ((monic_eulerianPolynomial n).map _).ne_zero
  set s := (eulerianAux n).roots.toFinset
  have hinj : Function.Injective fun y : ℝ => 1 - y⁻¹ := fun y z h => by
    simpa using h
  calc n - 1 ≤ s.card - 1 := Nat.sub_le_sub_right (le_card_roots_toFinset_eulerianAux n) 1
    _ ≤ (s.erase 0).card := card_sub_one_le_card_erase
    _ = ((s.erase 0).image fun y : ℝ => 1 - y⁻¹).card := (card_image_of_injective _ hinj).symm
    _ ≤ _ := card_le_card fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      obtain ⟨hy0, hy⟩ := mem_erase.1 hy
      have hroot := (mem_roots'.1 (Multiset.mem_toFinset.1 hy)).2
      rw [IsRoot.def, eval_eulerianAux hy0, mul_eq_zero] at hroot
      exact Multiset.mem_toFinset.2 <| (mem_roots hG).2 <|
        hroot.resolve_left (pow_ne_zero _ hy0)

/-- The real roots of the Eulerian polynomial `Gₙ` are exactly `n - 1` in number, and distinct. -/
private theorem card_roots_toFinset_map_eulerianPolynomial (n : ℕ) :
    ((eulerianPolynomial n).map (Int.castRingHom ℝ)).roots.toFinset.card = n - 1 ∧
      Multiset.card ((eulerianPolynomial n).map (Int.castRingHom ℝ)).roots = n - 1 := by
  have hdeg : ((eulerianPolynomial n).map (Int.castRingHom ℝ)).natDegree = n - 1 := by
    rw [(monic_eulerianPolynomial n).natDegree_map, natDegree_eulerianPolynomial]
  have h1 := sub_one_le_card_roots_toFinset_map_eulerianPolynomial n
  have h2 := Multiset.toFinset_card_le ((eulerianPolynomial n).map (Int.castRingHom ℝ)).roots
  have h3 := card_roots' ((eulerianPolynomial n).map (Int.castRingHom ℝ))
  omega

/-- The Eulerian polynomial `Gₙ = ∑_q A(n, q) X^q` has only real roots: it splits over `ℝ`. -/
theorem splits_map_eulerianPolynomial (n : ℕ) :
    ((eulerianPolynomial n).map (Int.castRingHom ℝ)).Splits := by
  rw [splits_iff_card_roots, (card_roots_toFinset_map_eulerianPolynomial n).2,
    (monic_eulerianPolynomial n).natDegree_map, natDegree_eulerianPolynomial]

/-- The Eulerian polynomial `Gₙ` has `n - 1` real roots, counted with multiplicity. -/
theorem card_roots_map_eulerianPolynomial (n : ℕ) :
    Multiset.card ((eulerianPolynomial n).map (Int.castRingHom ℝ)).roots = n - 1 :=
  (card_roots_toFinset_map_eulerianPolynomial n).2

/-- The real roots of the Eulerian polynomial `Gₙ` are simple. -/
theorem nodup_roots_map_eulerianPolynomial (n : ℕ) :
    ((eulerianPolynomial n).map (Int.castRingHom ℝ)).roots.Nodup := by
  rw [← Multiset.toFinset_card_eq_card_iff_nodup, (card_roots_toFinset_map_eulerianPolynomial n).1,
    (card_roots_toFinset_map_eulerianPolynomial n).2]

/-- Every real root of the Eulerian polynomial `Gₙ` is negative: `Gₙ(x) ≥ A(n, 0) = 1` for
`x ≥ 0`. -/
theorem neg_of_mem_roots_map_eulerianPolynomial {n : ℕ} {x : ℝ}
    (hx : x ∈ ((eulerianPolynomial n).map (Int.castRingHom ℝ)).roots) : x < 0 := by
  by_contra! hx0
  have hle : (1 : ℝ) ≤ ((eulerianPolynomial n).map (Int.castRingHom ℝ)).eval x := by
    have h := eval_le_eval_of_coeff_nonneg ((eulerianPolynomial n).map (Int.castRingHom ℝ))
      (fun i _ => by
        simp only [coeff_map, coeff_eulerianPolynomial, eq_intCast, Int.cast_natCast]
        positivity) le_rfl hx0
    rwa [eval_map, eval₂_at_zero, coeff_eulerianPolynomial, eulerianNumber_zero_right,
      Nat.cast_one, map_one] at h
  have hroot := (mem_roots'.1 hx).2
  rw [IsRoot.def] at hroot
  linarith

/-! ### Log-concavity -/

/-- Over `ℝ` the Eulerian polynomial is a product of factors `X - r` with `r < 0`, hence normal. -/
private theorem isNormal_map_eulerianPolynomial (n : ℕ) :
    ((eulerianPolynomial n).map (Int.castRingHom ℝ)).IsNormal := by
  rw [(splits_map_eulerianPolynomial n).eq_prod_roots_of_monic
    ((monic_eulerianPolynomial n).map _)]
  refine IsNormal.multiset_prod fun p hp => ?_
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hp
  exact isNormal_X_sub_C (neg_of_mem_roots_map_eulerianPolynomial hr).le

/-- The rows of Eulerian numbers are log-concave: `A(n, q) A(n, q + 2) ≤ A(n, q + 1)²`. -/
theorem eulerianNumber_mul_eulerianNumber_add_two_le_sq (n q : ℕ) :
    eulerianNumber n q * eulerianNumber n (q + 2) ≤ eulerianNumber n (q + 1) ^ 2 := by
  have h := (isNormal_map_eulerianPolynomial n).coeff_mul_coeff_add_two_le q
  simp only [coeff_map, coeff_eulerianPolynomial, eq_intCast, Int.cast_natCast] at h
  exact_mod_cast h

/-- The Eulerian polynomial `Gₙ` is a normal polynomial: its coefficients are nonnegative and
log-concave, with no internal zeros. -/
theorem isNormal_eulerianPolynomial (n : ℕ) : (eulerianPolynomial n).IsNormal := by
  refine isNormal_def.2 ⟨by rw [(monic_eulerianPolynomial n).leadingCoeff]; exact one_pos,
    fun i => by rw [coeff_eulerianPolynomial]; positivity, fun k => ?_,
    fun i j h _ hjh _ hh => ?_⟩
  · simp only [coeff_eulerianPolynomial]
    exact_mod_cast eulerianNumber_mul_eulerianNumber_add_two_le_sq n k
  · rw [coeff_eulerianPolynomial, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero,
      eulerianNumber_pos_iff] at hh ⊢
    omega

end TauCeti
