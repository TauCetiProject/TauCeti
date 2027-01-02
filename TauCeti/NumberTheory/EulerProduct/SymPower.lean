/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.NumberTheory.LucasSequence.Specializations

/-!
# Euler factors of symmetric powers

If `α`, `β` are the Satake parameters of a `GL₂` automorphic form at an unramified prime `p`,
the Satake parameters of its `n`-th symmetric power are the `n + 1` products `α ^ j β ^ (n - j)`,
`0 ≤ j ≤ n`, and the reciprocal of its local `L`-factor at `p` is

`symPowerEulerFactor n α β x = ∏_{j=0}^{n} (1 - α ^ j β ^ (n - j) x)`,   with `x = p ^ (-s)`.

This file develops the elementary algebra of this factor over an arbitrary commutative ring,
which is what statements about the Euler products of symmetric power `L`-functions of modular
forms need before any analysis: the factor is symmetric in `α` and `β`, and in fact depends only
on `α + β` and `α β`, so it is a function of the unordered pair of Satake parameters (for a newform,
of `a_p` and `χ(p) p ^ (k - 1)`); it is `1 - x` for `n = 0` and the `GL₂` factor
`1 - (α + β) x + α β x ^ 2` for `n = 1`; rescaling both parameters by `c` (a change of
normalisation, or a twist by a character) rescales `x` by `c ^ n`; and it is the evaluation of a
polynomial of degree at most `n + 1` with constant coefficient `1`.

## Main definitions

* `TauCeti.symPowerEulerFactor n α β x`: the product `∏_{j=0}^{n} (1 - α ^ j β ^ (n - j) x)`.
* `TauCeti.symPowerEulerPolynomial n α β`: the same product as a polynomial in `x`.

## Main results

* `TauCeti.symPowerEulerFactor_comm`: symmetry in `α` and `β`.
* `TauCeti.symPowerEulerFactor_add_two`: the recursion
  `F_{n+2}(α, β; x) = (1 - α ^ (n + 2) x) (1 - β ^ (n + 2) x) F_n(α, β; α β x)`.
* `TauCeti.symPowerEulerFactor_eq_of_add_eq_of_mul_eq`: the factor depends only on `α + β` and
  `α β`; `TauCeti.symPowerEulerFactor_eq_of_pair_eq` restates this for unordered pairs.
* `TauCeti.symPowerEulerFactor_one`, `TauCeti.symPowerEulerFactor_two`: the factors for `n = 1, 2`
  in terms of `α + β` and `α β`.
* `TauCeti.symPowerEulerFactor_mul_mul`: rescaling the parameters by `c` rescales `x` by `c ^ n`.
* `TauCeti.symPowerEulerFactor_eq_zero_iff`: over a ring without zero divisors the factor
  vanishes exactly when `α ^ j β ^ (n - j) x = 1` for some `j ≤ n`.
* `TauCeti.coeff_symPowerEulerPolynomial_succ`, `TauCeti.natDegree_symPowerEulerPolynomial`: the
  coefficient of `x ^ (n + 1)` is `(-1) ^ (n + 1) (α β) ^ ((n + 1) choose 2)`, so the degree is
  exactly `n + 1` when `α β` is regular (not a zero divisor) in a nontrivial ring
  (`TauCeti.natDegree_symPowerEulerPolynomial_of_mul_ne_zero`: when `α β ≠ 0` in a ring without
  zero divisors).
* `TauCeti.symPowerEulerPolynomial_eq_symPowerEulerFactor`: the polynomial is the factor over `R[X]`
  at `C α`, `C β`, `X`, so it inherits symmetry (`TauCeti.symPowerEulerPolynomial_comm`) and
  dependence on `α + β` and `α β` only
  (`TauCeti.symPowerEulerPolynomial_eq_of_add_eq_of_mul_eq`).
* `TauCeti.reflect_symPowerEulerPolynomial`: the reflection of this polynomial is the monic
  polynomial `∏_{j=0}^{n} (X - α ^ j β ^ (n - j))`, whose roots over a domain are the Satake
  parameters, so that one depends on `α + β` and `α β` only, too
  (`TauCeti.prod_X_sub_C_pow_mul_pow_eq_of_add_eq_of_mul_eq`).
* `TauCeti.prod_X_sub_C_pow_mul_pow_eq_prod_mul_ite`, `TauCeti.prod_X_sub_C_pow_mul_neg_pow`: that
  polynomial with the factors for `j` and `n - j` paired, and its value for `β = -α`.

## References

* J. Newton, J. A. Thorne, *Symmetric power functoriality for holomorphic modular forms*,
  Publ. Math. IHÉS **134** (2021), 1–116, p. 2.
-/

public section

open Finset Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The **Euler factor of the `n`-th symmetric power** with Satake parameters `α`, `β`, as a
function of `x` (which is `p ^ (-s)` at a prime `p`): `∏_{j=0}^{n} (1 - α ^ j β ^ (n - j) x)`.
Its reciprocal is the local factor of the `n`-th symmetric power `L`-function at an unramified
prime. -/
def symPowerEulerFactor (n : ℕ) (α β x : R) : R :=
  ∏ j ∈ range (n + 1), (1 - α ^ j * β ^ (n - j) * x)

/-- The definition of `symPowerEulerFactor` as a product over `0 ≤ j ≤ n`. -/
theorem symPowerEulerFactor_def (n : ℕ) (α β x : R) :
    symPowerEulerFactor n α β x = ∏ j ∈ range (n + 1), (1 - α ^ j * β ^ (n - j) * x) := (rfl)

/-- The zeroth symmetric power has the Euler factor `1 - x` of the Riemann zeta function. -/
@[simp]
theorem symPowerEulerFactor_zero (α β x : R) : symPowerEulerFactor 0 α β x = 1 - x := by
  simp [symPowerEulerFactor_def]

/-- The first symmetric power has the `GL₂` Euler factor `1 - (α + β) x + α β x ^ 2`. -/
theorem symPowerEulerFactor_one (α β x : R) :
    symPowerEulerFactor 1 α β x = 1 - (α + β) * x + α * β * x ^ 2 := by
  simp only [symPowerEulerFactor_def, prod_range_succ, range_zero, prod_empty]
  ring

/-- The symmetric square has the Euler factor
`(1 - α ^ 2 x) (1 - α β x) (1 - β ^ 2 x) = 1 - t x + α β t x ^ 2 - (α β) ^ 3 x ^ 3`, where
`t = (α + β) ^ 2 - α β`. -/
theorem symPowerEulerFactor_two (α β x : R) :
    symPowerEulerFactor 2 α β x =
      1 - ((α + β) ^ 2 - α * β) * x + α * β * ((α + β) ^ 2 - α * β) * x ^ 2 -
        (α * β) ^ 3 * x ^ 3 := by
  simp only [symPowerEulerFactor_def, prod_range_succ, range_zero, prod_empty]
  ring

/-- The Euler factor takes the value `1` at `x = 0`. -/
@[simp]
theorem symPowerEulerFactor_zero_right (n : ℕ) (α β : R) : symPowerEulerFactor n α β 0 = 1 := by
  simp [symPowerEulerFactor_def]

/-- **The Euler factor is symmetric in the Satake parameters**: exchanging `α` and `β` reindexes
the product by `j ↦ n - j`. -/
theorem symPowerEulerFactor_comm (n : ℕ) (α β x : R) :
    symPowerEulerFactor n α β x = symPowerEulerFactor n β α x := by
  rw [symPowerEulerFactor_def, symPowerEulerFactor_def, ← prod_range_reflect]
  refine prod_congr rfl fun j hj ↦ ?_
  have hj : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega]
  ring

/-- **The two-step recursion** in `n`: the outer factors `j = 0` and `j = n + 2` of the
`(n + 2)`-nd symmetric power split off, and the inner ones are those of the `n`-th symmetric power
at `α β x`. -/
theorem symPowerEulerFactor_add_two (n : ℕ) (α β x : R) :
    symPowerEulerFactor (n + 2) α β x =
      (1 - α ^ (n + 2) * x) * (1 - β ^ (n + 2) * x) * symPowerEulerFactor n α β (α * β * x) := by
  rw [symPowerEulerFactor_def, symPowerEulerFactor_def, prod_range_succ, prod_range_succ']
  have hmid : ∏ j ∈ range (n + 1), (1 - α ^ (j + 1) * β ^ (n + 2 - (j + 1)) * x) =
      ∏ j ∈ range (n + 1), (1 - α ^ j * β ^ (n - j) * (α * β * x)) := by
    refine prod_congr rfl fun j hj ↦ ?_
    rw [show n + 2 - (j + 1) = n - j + 1 by
      have := mem_range.mp hj
      omega]
    ring
  simp only [hmid, Nat.sub_self, Nat.sub_zero, pow_zero, mul_one, one_mul]
  ring

/-- The product `(1 - α ^ m x) (1 - β ^ m x)`, written through the power sum
`α ^ m + β ^ m = V_m(α + β, α β)`. -/
private theorem one_sub_pow_mul_mul_one_sub_pow_mul (m : ℕ) (α β x : R) :
    (1 - α ^ m * x) * (1 - β ^ m * x) =
      1 - lucasV (α + β) (α * β) m * x + (α * β) ^ m * x ^ 2 := by
  rw [lucasV_add_mul]
  ring

/-- **The Euler factor depends only on `α + β` and `α β`**: in every commutative ring, two pairs
of parameters with the same sum and product have the same symmetric power Euler factors. For
a newform these are `a_p` and `χ(p) p ^ (k - 1)`. -/
theorem symPowerEulerFactor_eq_of_add_eq_of_mul_eq {α β α' β' : R} (hs : α + β = α' + β')
    (hp : α * β = α' * β') (n : ℕ) (x : R) :
    symPowerEulerFactor n α β x = symPowerEulerFactor n α' β' x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => simp
  | one => rw [symPowerEulerFactor_one, symPowerEulerFactor_one, hs, hp]
  | more n ih _ =>
    rw [symPowerEulerFactor_add_two, symPowerEulerFactor_add_two,
      one_sub_pow_mul_mul_one_sub_pow_mul, one_sub_pow_mul_mul_one_sub_pow_mul, hs, hp, ih]

/-- The Euler factor depends only on the unordered pair `{α, β}`. -/
theorem symPowerEulerFactor_eq_of_pair_eq {α β α' β' : R}
    (h : ({α, β} : Multiset R) = {α', β'}) (n : ℕ) (x : R) :
    symPowerEulerFactor n α β x = symPowerEulerFactor n α' β' x := by
  refine symPowerEulerFactor_eq_of_add_eq_of_mul_eq ?_ ?_ n x
  · simpa using congrArg Multiset.sum h
  · simpa using congrArg Multiset.prod h

/-- **Rescaling the Satake parameters**: multiplying `α` and `β` by `c` multiplies each
`α ^ j β ^ (n - j)` by `c ^ n`. With `c = p ^ (-w)` this compares the arithmetic and unitary
normalisations of the parameters; with `c = μ(p)` it is the twist `Sym^n (r ⊗ μ) = Sym^n r ⊗ μ ^ n`
by a character. -/
theorem symPowerEulerFactor_mul_mul (n : ℕ) (c α β x : R) :
    symPowerEulerFactor n (c * α) (c * β) x = symPowerEulerFactor n α β (c ^ n * x) := by
  rw [symPowerEulerFactor_def, symPowerEulerFactor_def]
  refine prod_congr rfl fun j hj ↦ ?_
  have hj : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [mul_pow, mul_pow, show c ^ n = c ^ j * c ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' hj]]
  ring

/-- Ring homomorphisms commute with the Euler factor. -/
@[simp]
theorem map_symPowerEulerFactor {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) (α β x : R) :
    f (symPowerEulerFactor n α β x) = symPowerEulerFactor n (f α) (f β) (f x) := by
  simp [symPowerEulerFactor_def]

/-- Over a ring without zero divisors the Euler factor vanishes exactly when one of its linear
factors does, that is, when `x` is the inverse of some `α ^ j β ^ (n - j)`. -/
theorem symPowerEulerFactor_eq_zero_iff [NoZeroDivisors R] {n : ℕ} {α β x : R} :
    symPowerEulerFactor n α β x = 0 ↔ ∃ j ≤ n, α ^ j * β ^ (n - j) * x = 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact iff_of_true (Subsingleton.elim _ _) ⟨0, n.zero_le, Subsingleton.elim _ _⟩
  rw [symPowerEulerFactor_def, prod_eq_zero_iff]
  simp_rw [mem_range, Nat.lt_succ_iff, sub_eq_zero, eq_comm (a := (1 : R))]

/-! ### The Euler factor as a polynomial -/

/-- The **Euler polynomial of the `n`-th symmetric power**: `∏_{j=0}^{n} (1 - α ^ j β ^ (n - j) X)`,
whose evaluation at `x` is `symPowerEulerFactor n α β x`. -/
noncomputable def symPowerEulerPolynomial (n : ℕ) (α β : R) : R[X] :=
  ∏ j ∈ range (n + 1), (1 - C (α ^ j * β ^ (n - j)) * X)

/-- The definition of `symPowerEulerPolynomial` as a product of linear polynomials. -/
theorem symPowerEulerPolynomial_def (n : ℕ) (α β : R) :
    symPowerEulerPolynomial n α β = ∏ j ∈ range (n + 1), (1 - C (α ^ j * β ^ (n - j)) * X) :=
  (rfl)

/-- The Euler polynomial is the Euler factor over `R[X]`, with parameters `C α`, `C β`, at `X`. -/
theorem symPowerEulerPolynomial_eq_symPowerEulerFactor (n : ℕ) (α β : R) :
    symPowerEulerPolynomial n α β = symPowerEulerFactor n (C α) (C β) X := by
  simp [symPowerEulerPolynomial_def, symPowerEulerFactor_def]

/-- The Euler polynomial is symmetric in the Satake parameters. -/
theorem symPowerEulerPolynomial_comm (n : ℕ) (α β : R) :
    symPowerEulerPolynomial n α β = symPowerEulerPolynomial n β α := by
  simp only [symPowerEulerPolynomial_eq_symPowerEulerFactor, symPowerEulerFactor_comm n (C α)]

/-- The Euler polynomial depends only on `α + β` and `α β`. -/
theorem symPowerEulerPolynomial_eq_of_add_eq_of_mul_eq {α β α' β' : R} (hs : α + β = α' + β')
    (hp : α * β = α' * β') (n : ℕ) :
    symPowerEulerPolynomial n α β = symPowerEulerPolynomial n α' β' := by
  simp only [symPowerEulerPolynomial_eq_symPowerEulerFactor]
  exact symPowerEulerFactor_eq_of_add_eq_of_mul_eq (by rw [← C_add, ← C_add, hs])
    (by rw [← C_mul, ← C_mul, hp]) n X

/-- Evaluating the Euler polynomial gives the Euler factor. -/
@[simp]
theorem eval_symPowerEulerPolynomial (n : ℕ) (α β x : R) :
    (symPowerEulerPolynomial n α β).eval x = symPowerEulerFactor n α β x := by
  simp [symPowerEulerPolynomial_def, symPowerEulerFactor_def, eval_prod]

/-- Mapping the coefficients of the Euler polynomial along a ring homomorphism maps its
parameters. -/
@[simp]
theorem map_symPowerEulerPolynomial {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (α β : R) :
    (symPowerEulerPolynomial n α β).map f = symPowerEulerPolynomial n (f α) (f β) := by
  simp [symPowerEulerPolynomial_def, Polynomial.map_prod]

/-- The Euler polynomial has constant coefficient `1`. -/
@[simp]
theorem coeff_zero_symPowerEulerPolynomial (n : ℕ) (α β : R) :
    (symPowerEulerPolynomial n α β).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_symPowerEulerPolynomial, symPowerEulerFactor_zero_right]

/-- The Euler polynomial of the `n`-th symmetric power has degree at most `n + 1`. -/
theorem natDegree_symPowerEulerPolynomial_le (n : ℕ) (α β : R) :
    (symPowerEulerPolynomial n α β).natDegree ≤ n + 1 := by
  rw [symPowerEulerPolynomial_def]
  refine (natDegree_prod_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 1 fun j _ ↦ ?_).trans_eq (by simp)
  compute_degree

/-- The coefficient of `X ^ (n + 1)` in the Euler polynomial is the product of the negated
parameters `-α ^ j β ^ (n - j)`, namely `(-1) ^ (n + 1) (α β) ^ ((n + 1) choose 2)`. -/
theorem coeff_symPowerEulerPolynomial_succ (n : ℕ) (α β : R) :
    (symPowerEulerPolynomial n α β).coeff (n + 1) =
      (-1) ^ (n + 1) * (α * β) ^ (n + 1).choose 2 := by
  have h := coeff_prod_of_natDegree_le (s := range (n + 1))
    (fun j ↦ 1 - C (α ^ j * β ^ (n - j)) * X) 1 fun j _ ↦ by compute_degree
  rw [card_range, mul_one] at h
  rw [symPowerEulerPolynomial_def, h]
  have hsum : ∑ j ∈ range (n + 1), j = (n + 1).choose 2 := by
    rw [sum_range_id, Nat.choose_two_right, Nat.add_sub_cancel]
  have hsum' : ∑ j ∈ range (n + 1), (n - j) = (n + 1).choose 2 := by
    rw [← hsum, ← sum_range_reflect (fun j ↦ j) (n + 1), Nat.add_sub_cancel]
  have hcoeff : ∀ j ∈ range (n + 1),
      (1 - C (α ^ j * β ^ (n - j)) * X).coeff 1 = -1 * (α ^ j * β ^ (n - j)) := by
    intro j _
    rw [coeff_sub, coeff_C_mul_X, coeff_one]
    simp
  rw [prod_congr rfl hcoeff]
  simp only [prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum _ (fun j ↦ j), hsum, hsum', mul_pow]

/-- **The Euler polynomial has degree exactly `n + 1`** when `α β` is regular (not a zero
divisor) in a nontrivial ring. -/
theorem natDegree_symPowerEulerPolynomial [Nontrivial R] {α β : R} (h : IsRegular (α * β))
    (n : ℕ) : (symPowerEulerPolynomial n α β).natDegree = n + 1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_symPowerEulerPolynomial_le n α β) ?_
  rw [coeff_symPowerEulerPolynomial_succ]
  exact (((isUnit_neg_one (α := R)).pow _).isRegular.mul (h.pow _)).ne_zero

/-- **The Euler polynomial has degree exactly `n + 1`** when `α β` is nonzero in a ring without
zero divisors. -/
theorem natDegree_symPowerEulerPolynomial_of_mul_ne_zero [NoZeroDivisors R] {α β : R}
    (h : α * β ≠ 0) (n : ℕ) : (symPowerEulerPolynomial n α β).natDegree = n + 1 :=
  have : Nontrivial R := ⟨⟨_, _, h⟩⟩
  natDegree_symPowerEulerPolynomial (.of_ne_zero h) n

/-! ### The monic polynomial with the factors `X - α ^ j β ^ (n - j)` -/

/-- **The reflection of the Euler polynomial** is the monic polynomial with the linear factors
`X - α ^ j β ^ (n - j)`. Over a domain its roots are the Satake parameters of the `n`-th symmetric
power. -/
theorem reflect_symPowerEulerPolynomial (n : ℕ) (α β : R) :
    (symPowerEulerPolynomial n α β).reflect (n + 1) =
      ∏ j ∈ range (n + 1), (X - C (α ^ j * β ^ (n - j))) := by
  have h := reflect_prod (range (n + 1)) (fun j ↦ 1 - C (α ^ j * β ^ (n - j)) * X) (fun _ ↦ 1)
    fun _ _ ↦ natDegree_one_sub_C_mul_X_le _
  rw [sum_const, card_range, smul_eq_mul, mul_one] at h
  rw [symPowerEulerPolynomial_def, h]
  exact prod_congr rfl fun _ _ ↦ by simpa only [pow_one] using reflect_one_sub_C_mul_X_pow _ 1

/-- The product of the factors `X - α ^ j β ^ (n - j)` depends only on `α + β` and `α β`. -/
theorem prod_X_sub_C_pow_mul_pow_eq_of_add_eq_of_mul_eq {α β α' β' : R} (hs : α + β = α' + β')
    (hp : α * β = α' * β') (n : ℕ) :
    ∏ j ∈ range (n + 1), (X - C (α ^ j * β ^ (n - j))) =
      ∏ j ∈ range (n + 1), (X - C (α' ^ j * β' ^ (n - j))) := by
  rw [← reflect_symPowerEulerPolynomial, symPowerEulerPolynomial_eq_of_add_eq_of_mul_eq hs hp,
    reflect_symPowerEulerPolynomial]

/-- The product of the factors `X - α ^ j β ^ (n - j)`, with those for `j` and `n - j` paired.
For even `n` this leaves the factor `X - (α β) ^ (n / 2)` for the middle index. -/
theorem prod_X_sub_C_pow_mul_pow_eq_prod_mul_ite (n : ℕ) (α β : R) :
    ∏ j ∈ range (n + 1), (X - C (α ^ j * β ^ (n - j))) =
      (∏ j ∈ range ((n + 1) / 2),
        (X - C (α ^ (n - j) * β ^ j)) * (X - C (β ^ (n - j) * α ^ j))) *
          if Even n then X - C ((α * β) ^ (n / 2)) else 1 := by
  rw [prod_range_succ_eq_prod_mul_mul_ite]
  congr 1
  · refine prod_congr rfl fun j hj ↦ ?_
    rw [Nat.sub_sub_self (by have := mem_range.1 hj; lia), mul_comm (X - _), mul_comm (α ^ j)]
  · refine ite_congr rfl (fun hn ↦ ?_) fun _ ↦ rfl
    rw [mul_pow, show n - n / 2 = n / 2 by have := Nat.div_two_mul_two_of_even hn; lia]

/-- The product of the factors `X - α ^ j β ^ (n - j)` for `β = -α`: these are `X - α ^ n` and
`X + α ^ n` in turn, so the product is a power of `X ^ 2 - α ^ (2 n)`, times `X - α ^ n` if `n` is
even. It is written in terms of `α ^ 2`, as `X ^ 2 - α ^ 2 = (X - α) (X + α)`. -/
theorem prod_X_sub_C_pow_mul_neg_pow (n : ℕ) (α : R) :
    ∏ j ∈ range (n + 1), (X - C (α ^ j * (-α) ^ (n - j))) =
      (X ^ 2 - C ((α ^ 2) ^ n)) ^ ((n + 1) / 2) *
        if Even n then X - C ((α ^ 2) ^ (n / 2)) else 1 := by
  have hsign {j : ℕ} (hj : j ∈ range (n + 1)) :
      α ^ (n - j) * (-α) ^ (n - (n - j)) = (-1) ^ j * α ^ n := by
    have hjn := mem_range_succ_iff.1 hj
    rw [Nat.sub_sub_self hjn, neg_pow, mul_left_comm, pow_sub_mul_pow _ hjn]
  have heven (i : ℕ) : (-1 : R) ^ (2 * i) * α ^ n = α ^ n := by
    rw [(even_two_mul i).neg_one_pow, one_mul]
  have hodd (i : ℕ) : (-1 : R) ^ (2 * i + 1) * α ^ n = -α ^ n := by
    rw [(odd_two_mul_add_one i).neg_one_pow, neg_one_mul]
  -- The factors for `2 i` and `2 i + 1` are `X - α ^ n` and `X + α ^ n`.
  have hpairs (m : ℕ) : ∏ j ∈ range (2 * m), (X - C ((-1) ^ j * α ^ n)) =
      (X ^ 2 - C ((α ^ 2) ^ n)) ^ m := by
    simp only [prod_range_two_mul, heven, hodd, prod_const, card_range, ← mul_pow,
      X_pow_two_sub_C_eq_mul (pow_right_comm α n 2)]
  rw [← prod_range_reflect, Nat.add_sub_cancel, prod_congr rfl fun j hj ↦ by rw [hsign hj]]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [prod_range_succ, hpairs, heven, ite_eq_left (even_two_mul m),
      show (2 * m + 1) / 2 = m by omega, Nat.mul_div_cancel_left _ two_pos, pow_mul α 2 m]
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, hpairs, Nat.mul_div_cancel_left _ two_pos,
      ite_eq_right (by simp), mul_one]

end TauCeti
