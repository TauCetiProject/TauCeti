/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
public import TauCeti.Combinatorics.Enumerative.Lah
public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.Combinatorics.Enumerative.RiordanArray.Basic
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.Lah
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.SetPartitions

/-!
# Exponential Riordan arrays

Let `A` be a `ℚ`-algebra. For power series `g` and `f` over `A`, the *exponential
Riordan array* `[g, f]` is the matrix with entries `n!/k! [tⁿ] g fᵏ`, so that column `k` has
exponential generating function `g fᵏ / k!`. When `f(0) = 0` the array is lower triangular. If
`A` is also a commutative ring, the array acts on exponential generating functions by
`B ↦ g · B(f)`, and two such arrays multiply by the law
`[g, f] [e, l] = [g · e(f), l(f)]`.

The standard examples are Pascal's triangle `[eᵗ, t]`, the Stirling array of the second kind
`[1, eᵗ - 1]` and the Lah array `[1, t/(1 - t)]`, with `t/(1 - t)` written `X * mk 1`.

## Main definitions

* `TauCeti.expRiordanArray g f`: the matrix with entries `n!/k! [tⁿ] g fᵏ`.

## Main results

* `TauCeti.factorial_mul_expRiordanArray`: conjugation by factorials,
  `k! [g, f]_{n,k} = n! (g, f)_{n,k}` with the ordinary Riordan array `TauCeti.riordanArray g f`.
* `TauCeti.expRiordanArray_zero_right`, `TauCeti.expRiordanArray_self`: column `0` and, for
  `f(0) = 0`, the diagonal.
* `TauCeti.factorial_smul_egf_expRiordanArray`: column `k` has exponential generating function
  `g fᵏ / k!`.
* `TauCeti.sum_expRiordanArray_mul`: the fundamental theorem
  `∑ₖ [g, f]_{n,k} aₖ = n! [tⁿ] g · (egf a)(f)` for `f(0) = 0`.
* `TauCeti.sum_expRiordanArray_mul_expRiordanArray`: `[g, f] [e, l] = [g · e(f), l(f)]` for
  `f(0) = 0`.
* `TauCeti.expRiordanArray_exp_X`: Pascal's triangle `[eᵗ, t]` has entries `(n choose k)`.
* `TauCeti.expRiordanArray_one_exp_sub_one`: `[1, eᵗ - 1]` has entries `S(n, k)`.
* `TauCeti.expRiordanArray_one_X_mul_mk_one`: `[1, t/(1 - t)]` has entries `L(n, k)`.

## References

* The definition, product computation and Pascal proof are adapted from B. Braams,
  [lean-COMB](https://github.com/bjbraams/lean-COMB), `COMB/RiordanArray/Exponential.lean`
  (commit `33abc96`).
* L. Shapiro, R. Sprugnoli, P. Barry, G.-S. Cheon, T.-X. He, D. Merlini and W. Wang, *The Riordan
  Group and Applications*, Springer, 2022: (6.1.1), p. 124; (6.1.2), the product law and
  Example 6.1, p. 125; Theorem 6.6, p. 134; §6.4, pp. 153–154; p. 170.
-/

public section

noncomputable section

namespace TauCeti

open Finset PowerSeries
open scoped Nat

section Semiring

variable {A : Type*} [Semiring A] [Algebra ℚ A]

/-- The exponential Riordan array `[g, f]`, with entries `n!/k! [tⁿ] g fᵏ` (Shapiro et al.,
(6.1.1), p. 124). -/
def expRiordanArray (g f : A⟦X⟧) : Matrix ℕ ℕ A :=
  fun n k ↦ algebraMap ℚ A ((n.factorial : ℚ) / k.factorial) * coeff n (g * f ^ k)

/-- The entry of `[g, f]` at `(n, k)` is `n!/k! [tⁿ] g fᵏ`. -/
theorem expRiordanArray_apply (g f : A⟦X⟧) (n k : ℕ) :
    expRiordanArray g f n k = algebraMap ℚ A ((n ! : ℚ) / k !) * coeff n (g * f ^ k) :=
  (rfl)

/-- The exponential Riordan array `[1, t]` is the identity matrix. -/
@[simp] theorem expRiordanArray_one_X : expRiordanArray (1 : A⟦X⟧) X = 1 := by
  ext n k
  rw [expRiordanArray_apply, one_mul, coeff_X_pow, Matrix.one_apply]
  split_ifs with h
  · subst k
    rw [div_self (by positivity), map_one, one_mul]
  · exact mul_zero _

/-- **Conjugation by factorials** (Shapiro et al., Theorem 6.6, p. 134): the exponential Riordan
array `[g, f]` and the ordinary Riordan array `(g, f)` satisfy `k! [g, f]_{n,k} = n! (g, f)_{n,k}`.
-/
theorem factorial_mul_expRiordanArray (g f : A⟦X⟧) (n k : ℕ) :
    (k ! : A) * expRiordanArray g f n k = n ! * riordanArray g f n k := by
  rw [expRiordanArray_apply, riordanArray_apply, ← mul_assoc, ← map_natCast (algebraMap ℚ A),
    ← map_mul, mul_div_cancel₀ _ (by positivity : (k ! : ℚ) ≠ 0), map_natCast]

/-- Column `0` of `[g, f]` has entries `n! [tⁿ] g`. -/
@[simp] theorem expRiordanArray_zero_right (g f : A⟦X⟧) (n : ℕ) :
    expRiordanArray g f n 0 = n ! * coeff n g := by
  rw [expRiordanArray_apply, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
    map_natCast]

/-- If `f(0) = 0`, the diagonal entries of `[g, f]` are `g(0) f'(0)ⁿ`. -/
theorem expRiordanArray_self (g : A⟦X⟧) {f : A⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    expRiordanArray g f n n = constantCoeff g * coeff 1 f ^ n := by
  rw [expRiordanArray_apply, div_self (by positivity), map_one, one_mul, ← riordanArray_apply,
    riordanArray_self g hf]

/-- If `f(0) = 0`, the array `[g, f]` is lower triangular. -/
theorem expRiordanArray_eq_zero_of_lt (g : A⟦X⟧) {f : A⟦X⟧} (hf : constantCoeff f = 0)
    {n k : ℕ} (hnk : n < k) : expRiordanArray g f n k = 0 := by
  rw [expRiordanArray_apply, ← riordanArray_apply, riordanArray_eq_zero_of_lt g hf hnk, mul_zero]

/-- Column `k` of `[g, f]` has exponential generating function `g fᵏ / k!` (Shapiro et al.,
(6.1.1), p. 124). -/
theorem factorial_smul_egf_expRiordanArray (g f : A⟦X⟧) (k : ℕ) :
    (k ! : ℚ) • egf (fun n ↦ expRiordanArray g f n k) = g * f ^ k := by
  ext n
  have hfac : (k ! : ℚ) * (1 / n !) * (n ! / k !) = 1 := by field_simp
  rw [coeff_smul]
  simp only [coeff_egf, expRiordanArray_apply, Algebra.smul_def, ← mul_assoc,
    ← map_mul, hfac, map_one, one_mul]

/-- An entry of `[g, f]` is read off from an exponential generating function of its column:
if `k! egf c = g fᵏ`, then `[g, f]_{n,k} = c n`. -/
theorem expRiordanArray_eq_of_factorial_smul_egf_eq {g f : A⟦X⟧} {k : ℕ} {c : ℕ → A}
    (hc : (k ! : ℚ) • egf c = g * f ^ k) (n : ℕ) : expRiordanArray g f n k = c n := by
  rw [← factorial_smul_egf_expRiordanArray] at hc
  have h := congrArg ((k ! : ℚ)⁻¹ • ·) hc
  simp only [inv_smul_smul₀ (by positivity : (k ! : ℚ) ≠ 0), egf_inj] at h
  exact congrFun h.symm n

/-- **The Lah array** (Shapiro et al., p. 170, in the signed form `[1, t/(t - 1)]`):
`[1, t/(1 - t)]`, with `t/(1 - t)` written `X * mk 1`, has entries `L(n, k)`. -/
@[simp] theorem expRiordanArray_one_X_mul_mk_one (n k : ℕ) :
    expRiordanArray 1 (X * mk 1) n k = (Nat.lah n k : A) := by
  refine expRiordanArray_eq_of_factorial_smul_egf_eq (c := fun n ↦ (Nat.lah n k : A)) ?_ n
  rw [one_mul, egf_lah]

end Semiring

section CommRing

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- **The fundamental theorem for exponential Riordan arrays** (Shapiro et al., (6.1.2), p. 125):
if `f(0) = 0`, then `∑ₖ [g, f]_{n,k} aₖ = n! [tⁿ] g · (egf a)(f)`. -/
theorem sum_expRiordanArray_mul (g : A⟦X⟧) {f : A⟦X⟧} (hf : constantCoeff f = 0) (a : ℕ → A)
    (n : ℕ) :
    ∑ k ∈ range (n + 1), expRiordanArray g f n k * a k =
      n ! * coeff n (g * (egf a).subst f) := by
  rw [← sum_riordanArray_mul_coeff g (egf a) hf n, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [coeff_egf, expRiordanArray_apply, riordanArray_apply, div_eq_mul_one_div (n ! : ℚ), map_mul,
    map_natCast]
  ring

/-- **The product of exponential Riordan arrays** (Shapiro et al., p. 125): if `f(0) = 0`, then
`[g, f] [e, l] = [g · e(f), l(f)]`. -/
theorem sum_expRiordanArray_mul_expRiordanArray (g e l : A⟦X⟧) {f : A⟦X⟧}
    (hf : constantCoeff f = 0) (n k : ℕ) :
    ∑ j ∈ range (n + 1), expRiordanArray g f n j * expRiordanArray e l j k =
      expRiordanArray (g * e.subst f) (l.subst f) n k := by
  rw [expRiordanArray_apply, ← riordanArray_apply, ← sum_riordanArray_mul_riordanArray g e l hf,
    mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hfac : algebraMap ℚ A ((n ! : ℚ) / k !) =
      algebraMap ℚ A ((n ! : ℚ) / j !) * algebraMap ℚ A ((j ! : ℚ) / k !) := by
    rw [← map_mul, div_mul_div_cancel₀ (by positivity)]
  rw [expRiordanArray_apply, expRiordanArray_apply, riordanArray_apply, riordanArray_apply,
    hfac]
  ring

end CommRing

section Ring

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- **Pascal's triangle** (Shapiro et al., Example 6.1, p. 125): `[eᵗ, t]` has entries
`(n choose k)`. -/
@[simp] theorem expRiordanArray_exp_X (n k : ℕ) :
    expRiordanArray (exp A) X n k = (n.choose k : A) := by
  rw [expRiordanArray_apply, coeff_mul_X_pow', coeff_exp]
  split_ifs with h
  · rw [← map_mul, ← map_natCast (algebraMap ℚ A), Nat.cast_choose ℚ h]
    congr 1
    field_simp
  · rw [mul_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- **The Stirling array of the second kind** (Shapiro et al., §6.4, pp. 153–154): `[1, eᵗ - 1]`
has entries `S(n, k)`. -/
@[simp] theorem expRiordanArray_one_exp_sub_one (n k : ℕ) :
    expRiordanArray 1 (exp A - 1) n k = (Nat.stirlingSecond n k : A) := by
  refine expRiordanArray_eq_of_factorial_smul_egf_eq (c := fun n ↦ (Nat.stirlingSecond n k : A))
    ?_ n
  rw [one_mul, ← factorial_smul_egf_stirlingSecond, Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul]

end Ring

end TauCeti
