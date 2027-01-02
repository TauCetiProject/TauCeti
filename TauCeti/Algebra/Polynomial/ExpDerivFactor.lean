/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Algebra.Polynomial.Derivative

/-!
# The operator `(D + c) ^ m` on polynomials

For an element `c` of a commutative semiring `R` and `m : ℕ`, `Polynomial.expDerivFactor c m` is
the `R`-linear endomorphism `(D + c) ^ m` of `R[X]`, where `D` is the derivative. Its purpose is
the derivatives of exponential polynomials: by the product rule,
`d/dz (P (z) exp (c z)) = (P′ (z) + c P (z)) exp (c z)`, so the `m`-th derivative of
`P (z) exp (c z)` is `expDerivFactor c m P (z) exp (c z)`. In the auxiliary functions of Baker's
method the coefficients of these polynomials are the numbers whose sizes and norms are estimated.

The operator is characterized by `expDerivFactor c 0 P = P` and the recursion
`expDerivFactor c (m + 1) P = (expDerivFactor c m P)′ + c · expDerivFactor c m P`. Since `D`
and multiplication by `c` commute, the binomial theorem gives the closed form
`expDerivFactor c m P = ∑_{j ≤ m} (m choose j) c ^ (m - j) P⁽ʲ⁾`. The operator never raises the
degree, commutes with coefficient maps, and, for an ultrametric norm, multiplies a bound for the
coefficients by at most `max 1 ‖c‖` for each derivative, because multiplying by a natural number
does not increase an ultrametric norm.

The iterate of `q ↦ q′ + C δ * q` itself, over possibly noncommutative semirings, is studied in
`TauCeti.Algebra.Polynomial.Derivative`, where for `δ ≠ 0` over a semiring without zero divisors
it is shown to preserve the degree and to have trivial kernel.
`Polynomial.natDegree_expDerivFactor` and `Polynomial.expDerivFactor_eq_zero_iff` expose these
properties directly for the canonical operator; over a ring it is injective for `c ≠ 0`
(`Polynomial.expDerivFactor_injective`).

## Main definitions

* `Polynomial.expDerivFactor c m`: the linear map `(D + c) ^ m` on `R[X]`.

## Main results

* `Polynomial.expDerivFactor_zero`, `Polynomial.expDerivFactor_succ`: the recursion.
* `Polynomial.expDerivFactor_add`: `(D + c) ^ (m + n) = (D + c) ^ m ∘ (D + c) ^ n`.
* `Polynomial.expDerivFactor_eq_sum`: the binomial form
  `∑_{j ≤ m} (m choose j) c ^ (m - j) P⁽ʲ⁾`.
* `Polynomial.eval_expDerivFactor_X_pow`: closed form for `(expDerivFactor c m (X ^ d)).eval x`.
* `Polynomial.natDegree_expDerivFactor_le`: the degree does not grow.
* `Polynomial.coeff_expDerivFactor_natDegree`: the coefficient of `(D + c) ^ m P` at the degree of
  `P` is `c ^ m` times the leading coefficient of `P`.
* `Polynomial.natDegree_expDerivFactor`, `Polynomial.expDerivFactor_eq_zero_iff`: over a
  commutative semiring without zero divisors, the degree is preserved and the kernel is trivial
  for `c ≠ 0`.
* `Polynomial.expDerivFactor_injective`: over a commutative ring without zero divisors,
  `(D + c) ^ m` is injective for `c ≠ 0`.
* `Polynomial.map_expDerivFactor` and `Polynomial.eval_expDerivFactor_map`: compatibility with
  ring homomorphisms of the coefficients.
* `Polynomial.norm_coeff_expDerivFactor_mul_pow_le`, `Polynomial.norm_coeff_expDerivFactor_le`:
  over an ultrametric seminormed commutative ring, for `r > 0`, `r`-weighted (and unweighted,
  `r = 1`) coefficients bounded by `B` become coefficients bounded by `max r⁻¹ ‖c‖ ^ m * B` (resp.
  `max 1 ‖c‖ ^ m * B`).

## References

* A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975, Chapter 2.
* M. Karatarakis, `Mathlib/NumberTheory/Transcendental/Baker/Padic/ExpSeries.lean` on the
  `baker-padic` branch of `mkaratarakis/mathlib4` (commit `65cdef5722`), which formalizes this
  operator as `derivAdd`.
-/

public section

open Finset

namespace Polynomial

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The linear map `(D + c) ^ m` on polynomials, where `D` is the derivative. The `m`-th
derivative of `P (z) exp (c z)` is `expDerivFactor c m P (z) exp (c z)`. -/
noncomputable def expDerivFactor (c : R) (m : ℕ) : R[X] →ₗ[R] R[X] :=
  (derivative + c • LinearMap.id) ^ m

/-- `expDerivFactor c m` is the `m`-th power of `D + c` as a linear endomorphism. -/
theorem expDerivFactor_def (c : R) (m : ℕ) :
    expDerivFactor c m = (derivative + c • LinearMap.id) ^ m :=
  (rfl)

/-- `(D + c) ^ 0` is the identity. -/
@[simp]
theorem expDerivFactor_zero (c : R) (P : R[X]) : expDerivFactor c 0 P = P := by
  simp [expDerivFactor]

/-- The recursion `(D + c) ^ (m + 1) P = D ((D + c) ^ m P) + c (D + c) ^ m P`. -/
theorem expDerivFactor_succ (c : R) (m : ℕ) (P : R[X]) :
    expDerivFactor c (m + 1) P =
      derivative (expDerivFactor c m P) + C c * expDerivFactor c m P := by
  simp [expDerivFactor, pow_succ', smul_eq_C_mul]

/-- The recursion with the new factor applied first:
`(D + c) ^ (m + 1) P = (D + c) ^ m (P′ + c P)`. -/
theorem expDerivFactor_succ' (c : R) (m : ℕ) (P : R[X]) :
    expDerivFactor c (m + 1) P = expDerivFactor c m (derivative P + C c * P) := by
  simp [expDerivFactor, pow_succ, smul_eq_C_mul]

/-- `(D + c) P = P′ + c P`. -/
@[simp]
theorem expDerivFactor_one (c : R) (P : R[X]) :
    expDerivFactor c 1 P = derivative P + C c * P := by
  simp [expDerivFactor_succ]

/-- `(D + c) ^ (m + n) = (D + c) ^ m ∘ (D + c) ^ n`. -/
theorem expDerivFactor_add (c : R) (m n : ℕ) (P : R[X]) :
    expDerivFactor c (m + n) P = expDerivFactor c m (expDerivFactor c n P) := by
  simp [expDerivFactor, pow_add]

/-- `expDerivFactor c m` is the `m`-th iterate of `q ↦ q′ + c q`. -/
theorem expDerivFactor_eq_iterate (c : R) (m : ℕ) (P : R[X]) :
    expDerivFactor c m P = (fun q ↦ derivative q + C c * q)^[m] P := by
  induction m with
  | zero => simp
  | succ m ih => rw [expDerivFactor_succ, ih, Function.iterate_succ_apply']

/-- For `c = 0` the operator is the iterated derivative. -/
@[simp]
theorem expDerivFactor_zero_left (m : ℕ) (P : R[X]) :
    expDerivFactor (0 : R) m P = derivative^[m] P := by
  induction m with
  | zero => simp
  | succ m ih => simp [expDerivFactor_succ, ih, Function.iterate_succ_apply']

/-- On a constant the derivative contributes nothing: `(D + c) ^ m a = c ^ m a`. -/
@[simp]
theorem expDerivFactor_C (c a : R) (m : ℕ) : expDerivFactor c m (C a) = C (c ^ m * a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [expDerivFactor_succ, ih, derivative_C]
    simp [pow_succ', mul_assoc]

/-- `(D + c) ^ m 1 = c ^ m`. -/
@[simp]
theorem expDerivFactor_apply_one (c : R) (m : ℕ) : expDerivFactor c m 1 = C (c ^ m) := by
  simpa using expDerivFactor_C c 1 m

/-- The operator commutes with the derivative. -/
theorem derivative_expDerivFactor (c : R) (m : ℕ) (P : R[X]) :
    derivative (expDerivFactor c m P) = expDerivFactor c m (derivative P) := by
  induction m with
  | zero => simp
  | succ m ih => simp [expDerivFactor_succ, ih]

/-- **The binomial form** `(D + c) ^ m P = ∑_{j ≤ m} (m choose j) c ^ (m - j) P⁽ʲ⁾`. -/
theorem expDerivFactor_eq_sum (c : R) (m : ℕ) (P : R[X]) :
    expDerivFactor c m P =
      ∑ j ∈ range (m + 1), C ((m.choose j : R) * c ^ (m - j)) * derivative^[j] P := by
  have hc : Commute (derivative : R[X] →ₗ[R] R[X]) (c • LinearMap.id) :=
    (Commute.one_right _).smul_right c
  rw [expDerivFactor, hc.add_pow, LinearMap.sum_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← Module.End.one_eq_id, smul_pow, one_pow]
  simp [pow_apply_eq_iterate, smul_eq_C_mul, nsmul_eq_mul]
  ring

/-- Closed form for evaluating `(D + c) ^ m (X ^ d)` at `x`. -/
theorem eval_expDerivFactor_X_pow (c x : R) (m d : ℕ) :
    (expDerivFactor c m (X ^ d)).eval x =
      ∑ j ∈ range (m + 1),
        (m.choose j : R) * (d.descFactorial j : R) * c ^ (m - j) * x ^ (d - j) := by
  rw [expDerivFactor_eq_sum, ← coe_evalRingHom, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [iterate_derivative_X_pow_eq_smul, smul_eq_C_mul]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- **The degree does not grow** under `(D + c) ^ m`. -/
theorem natDegree_expDerivFactor_le (c : R) (m : ℕ) (P : R[X]) :
    (expDerivFactor c m P).natDegree ≤ P.natDegree := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [expDerivFactor_succ]
    exact natDegree_add_le_of_degree_le ((natDegree_derivative_le _).trans (by omega))
      ((natDegree_C_mul_le _ _).trans ih)

/-- The coefficient of `(D + c) ^ m P` at the degree of `P` is `c ^ m` times the leading
coefficient of `P`. -/
@[simp]
theorem coeff_expDerivFactor_natDegree (c : R) (m : ℕ) (P : R[X]) :
    (expDerivFactor c m P).coeff P.natDegree = c ^ m * P.leadingCoeff := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hzero := coeff_eq_zero_of_natDegree_lt
      (Nat.lt_succ_of_le (natDegree_expDerivFactor_le c m P))
    simp [expDerivFactor_succ, coeff_derivative, ih, hzero, pow_succ', mul_assoc]

/-- For `c ≠ 0`, `(D + c) ^ m` preserves the degree over a semiring without zero divisors. -/
@[simp]
theorem natDegree_expDerivFactor [NoZeroDivisors R] {c : R} (hc : c ≠ 0) (m : ℕ)
    (P : R[X]) : (expDerivFactor c m P).natDegree = P.natDegree := by
  rw [expDerivFactor_eq_iterate, natDegree_iterate_derivative_add_C_mul hc]

/-- For `c ≠ 0`, `(D + c) ^ m` has trivial kernel over a semiring without zero divisors. -/
@[simp]
theorem expDerivFactor_eq_zero_iff [NoZeroDivisors R] {c : R} (hc : c ≠ 0) (m : ℕ)
    {P : R[X]} : expDerivFactor c m P = 0 ↔ P = 0 := by
  rw [expDerivFactor_eq_iterate, iterate_derivative_add_C_mul_eq_zero_iff hc]

/-- `(D + c) ^ m` commutes with a ring homomorphism `f` of the coefficients, which sends `c` to
`f c`. -/
theorem map_expDerivFactor {S : Type*} [CommSemiring S] (f : R →+* S) (c : R) (m : ℕ)
    (P : R[X]) : (expDerivFactor c m P).map f = expDerivFactor (f c) m (P.map f) := by
  induction m with
  | zero => simp
  | succ m ih => simp [expDerivFactor_succ, ← ih, ← derivative_map]

/-- Evaluating `(D + f c) ^ m (P.map f)` at `f x` commutes with the ring homomorphism `f`. -/
theorem eval_expDerivFactor_map {S : Type*} [CommSemiring S] (f : R →+* S) (c x : R) (m : ℕ)
    (P : R[X]) :
    (expDerivFactor (f c) m (P.map f)).eval (f x) = f ((expDerivFactor c m P).eval x) := by
  simp [← map_expDerivFactor, eval_map]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

/-- Over a commutative ring without zero divisors, `(D + c) ^ m` is injective for `c ≠ 0`. -/
theorem expDerivFactor_injective {c : R} (hc : c ≠ 0) (m : ℕ) :
    Function.Injective (expDerivFactor c m) :=
  (injective_iff_map_eq_zero _).2 fun _ ↦ (expDerivFactor_eq_zero_iff hc m).1

end CommRing

/-- If `∑ⱼ pⱼ (D + aᵢ)ʲ qᵢ = 0` for the `i ∈ s`, where the `aᵢ` are pairwise distinct, the `qᵢ` are
nonzero and `j` runs over `0, …, r`, with `p_r ≠ 0`, then `s` has at most `r` elements. -/
theorem card_le_of_sum_mul_expDerivFactor_eq_zero {k ι : Type*} [CommRing k] [IsDomain k]
    {s : Finset ι} {a : ι → k}
    (ha : Set.InjOn a s) {q : ι → k[X]} (hq : ∀ i ∈ s, q i ≠ 0) {r : ℕ} {p : Fin (r + 1) → k[X]}
    (hp : p (Fin.last r) ≠ 0)
    (h : ∀ i ∈ s, ∑ j, p j * expDerivFactor (a i) j (q i) = 0) : s.card ≤ r := by
  classical
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j ↦ (p j).degree)
    ⟨Fin.last r, Finset.mem_univ _⟩
  have hpj₀ : p j₀ ≠ 0 := fun h0 ↦ hp <| degree_eq_bot.mp <| le_bot_iff.mp <| by
    simpa [h0] using hj₀ (Fin.last r) (Finset.mem_univ _)
  let T := Polynomial.ofFn (r + 1) fun j ↦ (p j).coeff (p j₀).natDegree
  have hT : T ≠ 0 := fun h0 ↦ leadingCoeff_ne_zero.mpr hpj₀ <| by
    simpa only [T, ofFn_coeff_eq_val_of_lt _ j₀.isLt, coeff_zero, coeff_natDegree] using
      congrArg (fun P : k[X] ↦ P.coeff j₀) h0
  have hroot (i : ι) (hi : i ∈ s) : T.eval (a i) = 0 := by
    have hc := congrArg (fun P : k[X] ↦ P.coeff ((p j₀).natDegree + (q i).natDegree)) (h i hi)
    simp only [finsetSum_coeff, coeff_zero] at hc
    rw [Finset.sum_congr rfl fun j _ ↦ coeff_mul_add_eq_of_natDegree_le
      (natDegree_le_natDegree (hj₀ j (Finset.mem_univ _)))
        (natDegree_expDerivFactor_le _ _ _)] at hc
    simp only [coeff_expDerivFactor_natDegree, ← mul_assoc, ← Finset.sum_mul] at hc
    simpa [T, ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial] using
      (mul_eq_zero.mp hc).resolve_right (leadingCoeff_ne_zero.mpr (hq i hi))
  by_contra! hcard
  have hdeg : T.degree < s.card := (ofFn_degree_lt _).trans_le (by exact_mod_cast hcard)
  exact hT (eq_zero_of_degree_lt_of_eval_index_eq_zero s ha hdeg hroot)

section Ultrametric

variable {K : Type*} [SeminormedCommRing K] [IsUltrametricDist K]

/-- In an ultrametric seminormed commutative ring, if `‖P.coeff i‖ * r ^ i ≤ B` for `r > 0`, then
each step of `expDerivFactor c m` multiplies the `r`-weighted coefficient bound by at most
`max r⁻¹ ‖c‖`. -/
theorem norm_coeff_expDerivFactor_mul_pow_le (c : K) {P : K[X]} {r B : ℝ} (hr : 0 < r)
    (hP : ∀ i, ‖P.coeff i‖ * r ^ i ≤ B) (m i : ℕ) :
    ‖(expDerivFactor c m P).coeff i‖ * r ^ i ≤ max r⁻¹ ‖c‖ ^ m * B := by
  have hB : 0 ≤ B := (mul_nonneg (norm_nonneg _) (by positivity)).trans (hP 0)
  have : 0 ≤ max r⁻¹ ‖c‖ := le_max_of_le_right (norm_nonneg c)
  induction m generalizing i with
  | zero => simpa using hP i
  | succ m ih =>
    set Q := expDerivFactor c m P
    have hderiv : ‖Q.coeff (i + 1) * ((i : K) + 1)‖ ≤ ‖Q.coeff (i + 1)‖ := by
      have hnsmul : Q.coeff (i + 1) * ((i : K) + 1) = (i + 1) • Q.coeff (i + 1) := by
        rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
      rw [hnsmul]
      exact IsUltrametricDist.norm_nsmul_le _ _
    rw [expDerivFactor_succ, coeff_add, coeff_derivative, coeff_C_mul]
    refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _)
      (by positivity)).trans ?_
    rw [max_mul_of_nonneg _ _ (by positivity), pow_succ', mul_assoc]
    refine max_le ?_ ?_
    · calc
        ‖Q.coeff (i + 1) * ((i : K) + 1)‖ * r ^ i
            ≤ ‖Q.coeff (i + 1)‖ * r ^ i := by gcongr
        _ = ‖Q.coeff (i + 1)‖ * r ^ i * (r⁻¹ * r) := by rw [inv_mul_cancel₀ hr.ne', mul_one]
        _ = r⁻¹ * (‖Q.coeff (i + 1)‖ * r ^ (i + 1)) := by
            rw [pow_succ]
            ring
        _ ≤ r⁻¹ * (max r⁻¹ ‖c‖ ^ m * B) :=
            mul_le_mul_of_nonneg_left (ih (i + 1)) (by positivity)
        _ ≤ max r⁻¹ ‖c‖ * (max r⁻¹ ‖c‖ ^ m * B) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · calc
        ‖c * Q.coeff i‖ * r ^ i
            ≤ ‖c‖ * (‖Q.coeff i‖ * r ^ i) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (by positivity)
        _ ≤ ‖c‖ * (max r⁻¹ ‖c‖ ^ m * B) :=
            mul_le_mul_of_nonneg_left (ih i) (norm_nonneg c)
        _ ≤ max r⁻¹ ‖c‖ * (max r⁻¹ ‖c‖ ^ m * B) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **The coefficients of `(D + c) ^ m P` at an ultrametric absolute value.** If every
coefficient of `P` has norm at most `B`, then every coefficient of `(D + c) ^ m P` has norm at most
`max 1 ‖c‖ ^ m * B`: each derivative multiplies coefficients by natural numbers, which does not
increase their norms. -/
theorem norm_coeff_expDerivFactor_le (c : K) {P : K[X]} {B : ℝ} (hP : ∀ i, ‖P.coeff i‖ ≤ B)
    (m i : ℕ) : ‖(expDerivFactor c m P).coeff i‖ ≤ max 1 ‖c‖ ^ m * B := by
  simpa using norm_coeff_expDerivFactor_mul_pow_le c one_pos (by simpa using hP) m i

end Ultrametric

end Polynomial
