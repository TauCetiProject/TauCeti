/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.LinearOver
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.LinearPow
import TauCeti.Algebra.Polynomial.XPow.Span
import TauCeti.Algebra.Polynomial.Eval.Degree

/-!
# The linear polynomials over a finite field

Let `K` be a finite field with `q` elements and `R` a commutative `K`-algebra. A polynomial over
`R` is `K`-linear (`Polynomial.IsLinearOver`), that is, `f(X + Y) = f(X) + f(Y)` and
`f(c X) = c f(X)` for `c ∈ K`, exactly when it is a *`q`-polynomial* `∑ aᵢ X ^ q ^ i`.

Additivity alone allows the exponents `p ^ m` for `p` the characteristic of `K`. If `a ≠ 0` is the
coefficient of `X ^ n`, homogeneity says `c ^ n • a = c • a`, hence `c ^ n = c`, for every `c ∈ K`,
and for `n = p ^ m` this happens exactly when `n` is a power of `q`.

## Main statements

* `Polynomial.isLinearOver_iff_forall_mem_support`: a polynomial is `K`-linear exactly when all
  the exponents in its support are powers of `q`.
* `Polynomial.isLinearOver_iff_mem_span`: the `K`-linear polynomials are the `R`-span of the
  powers `X ^ q ^ i`.
* `Polynomial.isLinearOver_X_pow_iff`: `X ^ n` is `K`-linear exactly when `n` is a power of `q`.

## References

* B. Poonen, *Introduction to Drinfeld modules*, Contemp. Math. 779 (2022), §3.1.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1997,
  Definition 3.49 and equations (3.11), (3.12).
-/

public section

namespace Polynomial

variable (K : Type*) {R : Type*} [Field K] [Finite K] [CommRing R] [Algebra K R] {f : R[X]}

/-- For `n` a power of the number of elements of a finite field `K`, the polynomial `X ^ n` is
`K`-linear. -/
theorem isLinearOver_X_pow_of_mem_powers {n : ℕ} (hn : n ∈ Submonoid.powers (Nat.card K)) :
    (X ^ n : R[X]).IsLinearOver K :=
  isLinearOver_X_pow_of_isLinearMap (TauCeti.FiniteField.isLinearMap_pow_of_mem_powers K hn)

variable {K}

/-- **The linear polynomials over a finite field are the `q`-polynomials.** Over a commutative
algebra over a finite field `K` with `q` elements, a polynomial is `K`-linear exactly when every
exponent in its support is a power of `q`. -/
theorem isLinearOver_iff_forall_mem_support :
    f.IsLinearOver K ↔ ∀ n ∈ f.support, n ∈ Submonoid.powers (Nat.card K) := by
  constructor
  · intro hf n hn
    have ha : f.coeff n ≠ 0 := mem_support_iff.1 hn
    -- Homogeneity at the coefficient of `X ^ n` shows that `x ↦ x ^ n` fixes `K`.
    have hfix (c : K) : c ^ n = c := by
      refine smul_left_injective K ha ?_
      have h := comp_C_mul_X_eq_C_mul_iff.1 (hf.comp_C_mul_X c) n
      simpa [Algebra.smul_def, mul_comm] using h
    -- Additivity shows that `n` is a power of the characteristic `p`.
    have := Fintype.ofFinite K
    obtain ⟨p, _, r, hp, hr⟩ := FiniteField.card' K
    have : Fact p.Prime := ⟨hp⟩
    rw [← Nat.card_eq_fintype_card] at hr
    have hR : (p : R) = 0 := by
      rw [← map_natCast (algebraMap K R), CharP.cast_eq_zero, map_zero]
    obtain ⟨m, rfl⟩ : n ∈ Set.range (p ^ ·) := mem_span_range_X_pow_iff.1
      ((aeval_C_X_add_Y_eq_iff_mem_span p hR).1 hf.aeval_C_X_add_Y) n hn
    obtain ⟨d, rfl⟩ :=
      (TauCeti.FiniteField.forall_pow_pow_eq_self_iff_dvd hp.one_lt hr).1 hfix
    exact ⟨d, by simp only [hr, pow_mul]⟩
  · intro hf
    rw [f.as_sum_support_C_mul_X_pow]
    exact .sum fun n hn ↦ (isLinearOver_X_pow_of_mem_powers K (hf n hn)).C_mul _

/-- Over a commutative algebra over a finite field `K` with `q` elements, the `K`-linear polynomials
are the linear combinations of the powers `X ^ q ^ i`. -/
theorem isLinearOver_iff_mem_span :
    f.IsLinearOver K ↔ f ∈ Submodule.span R (Set.range fun i ↦ (X : R[X]) ^ Nat.card K ^ i) := by
  simp only [isLinearOver_iff_forall_mem_support, mem_span_range_X_pow_iff,
    Submonoid.mem_powers_iff, Set.mem_range]

/-- The power `X ^ n` is `K`-linear exactly when `n` is a power of the number of elements of the
finite field `K`. For instance `X ^ p` is additive in characteristic `p`, but it is `K`-linear only
for the prime field `K`. -/
@[simp]
theorem isLinearOver_X_pow_iff [Nontrivial R] {n : ℕ} :
    (X ^ n : R[X]).IsLinearOver K ↔ n ∈ Submonoid.powers (Nat.card K) := by
  simp [isLinearOver_iff_forall_mem_support, support_X_pow]

end Polynomial
