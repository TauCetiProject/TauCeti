/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import TauCeti.Algebra.Polynomial.Roots

/-!
# Linearized polynomials

A *`q`-polynomial*, or linearized polynomial, is a polynomial `L = ∑ aᵢ X ^ (q ^ i)`: every exponent
that occurs in it is a power of `q`. The `q`-polynomials over a semiring are closed under sums,
finite sums, scalar multiples and coefficient maps, and over a ring under negation and differences.
The trailing degree of a nonzero `q`-polynomial is a power of `q`.

The finite-field theory of `q`-polynomials, for `q` the number of elements of a finite field, is
in `TauCeti.FieldTheory.Finite.Linearized`.

## Main definitions

* `Polynomial.IsLinearized q L`: every exponent occurring in `L` is a power of `q`.

## Main results

* `Polynomial.IsLinearized.add`, `Polynomial.IsLinearized.C_mul`, `Polynomial.isLinearized_sum`,
  `Polynomial.IsLinearized.map`, `Polynomial.IsLinearized.neg`, `Polynomial.IsLinearized.sub`:
  closure properties.
* `Polynomial.IsLinearized.exists_natTrailingDegree_eq_pow`: the trailing degree of a nonzero
  `q`-polynomial is a power of `q`.
* `Polynomial.IsLinearized.natTrailingDegree_eq_one_iff`: for `q ≠ 0`, the trailing degree is `1`
  exactly when the coefficient of `X` is not zero.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, Definition 3.49, p. 108.

Adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>), file
`POLY/FiniteField/Linearized.lean`.
-/

public section

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R] {q : ℕ} {L M : R[X]}

/-- A polynomial `L` is a **`q`-polynomial**, or linearized polynomial, if it has the form
`∑ aᵢ X ^ (q ^ i)`: every exponent occurring in `L` is a power of `q`. -/
def IsLinearized (q : ℕ) (L : R[X]) : Prop :=
  ∀ n ∈ L.support, ∃ i : ℕ, n = q ^ i

/-- Unfolding lemma for `Polynomial.IsLinearized`. -/
theorem isLinearized_iff : IsLinearized q L ↔ ∀ n ∈ L.support, ∃ i : ℕ, n = q ^ i :=
  Iff.rfl

-- Membership unfolds to the support condition in IsLinearized.
private noncomputable abbrev linearizedSubmodule (R : Type*) [Semiring R] (q : ℕ) :
    Submodule R R[X] :=
  AddMonoidAlgebra.supported R R {n : ℕ | ∃ i : ℕ, n = q ^ i}

/-- The zero polynomial is a `q`-polynomial. -/
@[simp]
theorem isLinearized_zero (q : ℕ) : IsLinearized q (0 : R[X]) :=
  (linearizedSubmodule R q).zero_mem

/-- The monomials `a X ^ (q ^ i)` are `q`-polynomials. -/
@[simp]
theorem isLinearized_monomial (q i : ℕ) (a : R) : IsLinearized q (monomial (q ^ i) a) :=
  fun _ hn ↦ ⟨i, Finset.mem_singleton.1 (support_monomial_subset _ _ hn)⟩

/-- The powers `X ^ (q ^ i)` are `q`-polynomials. -/
@[simp]
theorem isLinearized_X_pow (q i : ℕ) : IsLinearized q (X ^ q ^ i : R[X]) := by
  rw [X_pow_eq_monomial]
  exact isLinearized_monomial q i 1

/-- The variable `X = X ^ (q ^ 0)` is a `q`-polynomial. -/
@[simp]
theorem isLinearized_X (q : ℕ) : IsLinearized q (X : R[X]) := by
  simpa using isLinearized_X_pow (R := R) q 0

/-- Sums of `q`-polynomials are `q`-polynomials. -/
theorem IsLinearized.add (hL : IsLinearized q L) (hM : IsLinearized q M) :
    IsLinearized q (L + M) := (linearizedSubmodule R q).add_mem hL hM

/-- Scalar multiples of `q`-polynomials are `q`-polynomials. -/
theorem IsLinearized.C_mul (hL : IsLinearized q L) (a : R) : IsLinearized q (C a * L) := by
  rw [← smul_eq_C_mul]
  exact (linearizedSubmodule R q).smul_mem a hL

/-- Mapping the coefficients of a `q`-polynomial preserves linearization. -/
theorem IsLinearized.map {S : Type*} [Semiring S] (hL : IsLinearized q L) (f : R →+* S) :
    IsLinearized q (L.map f) :=
  fun n hn ↦ hL n (support_map_subset f L hn)

/-- Finite sums of `q`-polynomials are `q`-polynomials. -/
theorem isLinearized_sum {ι : Type*} (s : Finset ι) {f : ι → R[X]}
    (h : ∀ i ∈ s, IsLinearized q (f i)) : IsLinearized q (∑ i ∈ s, f i) :=
  (linearizedSubmodule R q).sum_mem h

/-- The trailing degree of a nonzero `q`-polynomial is a power of `q`. -/
theorem IsLinearized.exists_natTrailingDegree_eq_pow (hL : IsLinearized q L) (hL0 : L ≠ 0) :
    ∃ i : ℕ, L.natTrailingDegree = q ^ i :=
  hL _ (natTrailingDegree_mem_support_of_ne_zero hL0)

/-- For `q ≠ 0`, the trailing degree of a `q`-polynomial is `1` exactly when the coefficient of
`X` is not zero. -/
theorem IsLinearized.natTrailingDegree_eq_one_iff (hL : IsLinearized q L) (hq : q ≠ 0) :
    L.natTrailingDegree = 1 ↔ L.coeff 1 ≠ 0 := by
  -- the exponent `0` is not a power of `q ≠ 0`, so the constant coefficient vanishes
  have h0 : L.coeff 0 = 0 := by
    by_contra h
    obtain ⟨i, hi⟩ := hL 0 (mem_support_iff.2 h)
    exact pow_ne_zero i hq hi.symm
  simpa [h0] using Polynomial.natTrailingDegree_eq_one_iff (p := L)

end Semiring

section Ring

variable {R : Type*} [Ring R] {q : ℕ} {L M : R[X]}

/-- The negative of a `q`-polynomial is a `q`-polynomial. -/
theorem IsLinearized.neg (hL : IsLinearized q L) : IsLinearized q (-L) :=
  (linearizedSubmodule R q).neg_mem hL

/-- Differences of `q`-polynomials are `q`-polynomials. -/
theorem IsLinearized.sub (hL : IsLinearized q L) (hM : IsLinearized q M) :
    IsLinearized q (L - M) :=
  (linearizedSubmodule R q).sub_mem hL hM

end Ring

end Polynomial
