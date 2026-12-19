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
import Mathlib.Tactic.FieldSimp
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
`Pₙ = ∑_q A(n, q) (X - 1)^q X^(n - q)`, which satisfies `Pₙ(y) = yⁿ Gₙ(1 - y⁻¹)` and, by the
Eulerian recurrence, `Pₙ₊₁ = X ((X - 1) Pₙ)'`. Since `Pₙ(1) = 1` and `((X - 1) Pₙ)'(0) = (-1)ⁿ`,
the root count of Rolle's theorem for real polynomials
(`Polynomial.card_roots_toFinset_le_derivative`) shows by induction that `Pₙ` has `n` distinct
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

/-- The polynomial `Pₙ = ∑_q A(n, q) (X - 1)^q X^(n - q)`, whose value at `y ≠ 0` is
`yⁿ Gₙ(1 - y⁻¹)`. -/
private noncomputable def eulerianAux (n : ℕ) : ℝ[X] :=
  ∑ q ∈ range (n + 1), C (eulerianNumber n q : ℝ) * (X - 1) ^ q * X ^ (n - q)

private theorem X_mul_derivative_X_sub_one_pow_mul_X_pow {n q : ℕ} (hq : q ≤ n) :
    X * derivative ((X - 1 : ℝ[X]) ^ (q + 1) * X ^ (n - q)) =
      C ((q : ℝ) + 1) * (X - 1) ^ q * X ^ (n + 1 - q) +
        C ((n : ℝ) - q) * (X - 1) ^ (q + 1) * X ^ (n - q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show q + k + 1 - q = k + 1 by omega, Nat.add_sub_cancel_left, Nat.cast_add,
    add_sub_cancel_left]
  rcases k with _ | k
  · simp [derivative_pow]
    ring
  · simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_one,
      sub_zero, mul_one, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, map_add, map_one,
      map_natCast]
    ring

/-- Under `x = 1 - y⁻¹` the Eulerian recurrence reads `Pₙ₊₁ = X ((X - 1) Pₙ)'`. -/
private theorem eulerianAux_succ (n : ℕ) :
    eulerianAux (n + 1) = X * derivative ((X - 1) * eulerianAux n) := by
  have hterm (q : ℕ) (hq : q ∈ range (n + 1)) :
      X * derivative ((X - 1) * (C (eulerianNumber n q : ℝ) * (X - 1) ^ q * X ^ (n - q))) =
        C ((eulerianNumber n q : ℝ) * (q + 1)) * (X - 1) ^ q * X ^ (n + 1 - q) +
          C ((eulerianNumber n q : ℝ) * ((n : ℝ) - q)) * (X - 1) ^ (q + 1) * X ^ (n - q) := by
    rw [show (X - 1) * (C (eulerianNumber n q : ℝ) * (X - 1) ^ q * X ^ (n - q)) =
        C (eulerianNumber n q : ℝ) * ((X - 1) ^ (q + 1) * X ^ (n - q)) by ring,
      derivative_C_mul, mul_left_comm,
      X_mul_derivative_X_sub_one_pow_mul_X_pow (Nat.lt_succ_iff.1 (mem_range.1 hq)), C_mul, C_mul]
    ring
  -- The first family of terms, shifted by one: its last term vanishes since `A(n, n + 1) = 0`.
  have hfirst : ∑ q ∈ range (n + 1),
      C ((eulerianNumber n q : ℝ) * (q + 1)) * (X - 1) ^ q * X ^ (n + 1 - q) =
        X ^ (n + 1) + ∑ q ∈ range (n + 1),
          C ((eulerianNumber n (q + 1) : ℝ) * (q + 2)) * (X - 1) ^ (q + 1) * X ^ (n - q) := by
    rw [← add_zero (∑ q ∈ range (n + 1), _),
      ← show C ((eulerianNumber n (n + 1) : ℝ) * ((n + 1 : ℕ) + 1)) * (X - 1) ^ (n + 1) *
          X ^ (n + 1 - (n + 1)) = 0 by
        simp [eulerianNumber_eq_zero_of_sub_one_lt (show n - 1 < n + 1 by omega)],
      ← sum_range_succ (fun q => C ((eulerianNumber n q : ℝ) * (q + 1)) * (X - 1) ^ q *
        X ^ (n + 1 - q)), sum_range_succ', add_comm]
    congr 1
    · simp [eulerianNumber_zero_right]
    · refine sum_congr rfl fun q _ => ?_
      rw [Nat.add_sub_add_right, Nat.cast_add_one, add_assoc, one_add_one_eq_two]
  unfold eulerianAux
  rw [mul_sum, derivative_sum, mul_sum, sum_congr rfl hterm, sum_add_distrib, hfirst,
    sum_range_succ', add_comm, add_assoc, ← sum_add_distrib]
  congr 1
  · simp [eulerianNumber_zero_right]
  · refine sum_congr rfl fun q hq => ?_
    have hqn : q ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hq)
    rw [eulerianNumber_succ_succ, Nat.add_sub_add_right]
    push_cast [Nat.cast_sub hqn]
    simp only [C_add, C_mul]
    ring

/-- `Pₙ(y) = yⁿ Gₙ(1 - y⁻¹)` for `y ≠ 0`. -/
private theorem eval_eulerianAux {y : ℝ} (hy : y ≠ 0) (n : ℕ) :
    (eulerianAux n).eval y =
      y ^ n * ((eulerianPolynomial n).map (Int.castRingHom ℝ)).eval (1 - y⁻¹) := by
  rw [eulerianPolynomial_eq_sum, Polynomial.map_sum, eval_finsetSum, mul_sum, eulerianAux,
    eval_finsetSum]
  refine sum_congr rfl fun q hq => ?_
  have hqn : q ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hq)
  have hpow : (y - 1) ^ q = y ^ q * (1 - y⁻¹) ^ q := by
    rw [← mul_pow]
    congr 1
    field_simp
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one, Polynomial.map_mul,
    Polynomial.map_pow, map_X, eq_intCast, Int.cast_natCast, Polynomial.map_natCast, eval_natCast]
  rw [hpow, ← pow_sub_mul_pow y hqn]
  ring

private theorem eval_one_eulerianAux (n : ℕ) : (eulerianAux n).eval 1 = 1 := by
  induction n with
  | zero => simp [eulerianAux]
  | succ n ih => simp [eulerianAux_succ, derivative_mul, ih]

/-- `((X - 1) Pₙ)'(0) = (-1)ⁿ`. -/
private theorem eval_zero_derivative_X_sub_one_mul_eulerianAux (n : ℕ) :
    (derivative ((X - 1) * eulerianAux n)).eval 0 = (-1) ^ n := by
  induction n with
  | zero => simp [eulerianAux]
  | succ n ih =>
    rw [pow_succ, ← ih]
    simp [eulerianAux_succ, derivative_mul]

/-- `Pₙ` has at least `n` distinct real roots. -/
private theorem le_card_roots_toFinset_eulerianAux (n : ℕ) :
    n ≤ (eulerianAux n).roots.toFinset.card := by
  -- Multiplying by `X - a` at a point `a` where `p` does not vanish adds one distinct root.
  have card_roots_toFinset_X_sub_C_mul {p : ℝ[X]} {a : ℝ} (ha : p.eval a ≠ 0) :
      ((X - C a) * p).roots.toFinset.card = p.roots.toFinset.card + 1 := by
    have hp : p ≠ 0 := fun h => ha (by simp [h])
    rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero a) hp), roots_X_sub_C, Multiset.toFinset_add,
      Multiset.toFinset_singleton, ← insert_eq, card_insert_of_notMem]
    rwa [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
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
    _ ≤ (s.erase 0).card := pred_card_le_card_erase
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
    rw [eval_eq_sum_range]
    refine le_trans ?_ (single_le_sum (fun q _ => ?_) (mem_range.2 (Nat.succ_pos _)))
    · simp [eulerianNumber_zero_right]
    · simp only [coeff_map, coeff_eulerianPolynomial, eq_intCast, Int.cast_natCast]
      positivity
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
