/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Support bounds for multivariate polynomials

A finite sum `∑ j ∈ s, monomial (a j) (w j)` of monomials in a multivariate polynomial ring has
support contained in `s.image a`, so its support has cardinality at most `#s`. Specializing to
degree-one monomials `C (w j) * X (g j) = monomial (Finsupp.single (g j) 1) (w j)` yields the
corresponding support inclusion and cardinality bound for finite linear combinations of variables.

For a polynomial `P` in finitely many variables, let `dᵢ = P.degreeOf i`. The binomial weights
`∏ᵢ (dᵢ choose νᵢ)` sum to at most `2^(∑ᵢ dᵢ)` over the support of `P`. This is the counting
step in comparing the length of a complex polynomial with its Mahler measure.

## Main results

* `MvPolynomial.sum_support_prod_choose_le` gives
  `∑ ν ∈ P.support, ∏ i, (P.degreeOf i).choose (ν i) ≤ 2 ^ ∑ i, P.degreeOf i`.
* `MvPolynomial.support_sum_monomial_subset`:
  `(∑ j ∈ s, monomial (a j) (w j)).support ⊆ s.image a`.
* `MvPolynomial.card_support_sum_monomial_le`:
  `#(∑ j ∈ s, monomial (a j) (w j)).support ≤ #s`.
* `MvPolynomial.sum_support_sum_monomial`: for `a` injective on `s` and `f 0 = 0`, the sum of
  `f` over the coefficients of `P = ∑ j ∈ s, monomial (a j) (w j)` is
  `∑ ν ∈ P.support, f (P.coeff ν) = ∑ j ∈ s, f (w j)`.
* `MvPolynomial.support_sum_C_mul_X_subset`:
  `(∑ j ∈ s, C (w j) * X (g j)).support ⊆ s.image fun j ↦ Finsupp.single (g j) 1`.
* `MvPolynomial.card_support_sum_C_mul_X_le`:
  `#(∑ j ∈ s, C (w j) * X (g j)).support ≤ #s`.
* `MvPolynomial.card_support_linearForm_le`:
  `#(∑ j, C (r j) * X j).support ≤ Fintype.card σ`.
-/

public section

open Finset

namespace MvPolynomial

variable {ι σ R : Type*} [CommSemiring R]

/-- The support of a finite sum of monomials `∑ j ∈ s, monomial (a j) (w j)` is contained in the
image of `s` under `a`. -/
theorem support_sum_monomial_subset [DecidableEq σ] (s : Finset ι) (a : ι → σ →₀ ℕ) (w : ι → R) :
    (∑ j ∈ s, monomial (a j) (w j)).support ⊆ s.image a :=
  support_sum.trans (biUnion_subset.2 fun _ hj ↦
    support_monomial_subset.trans (singleton_subset_iff.2 (mem_image_of_mem _ hj)))

/-- A finite sum of monomials `∑ j ∈ s, monomial (a j) (w j)` has at most `#s` monomials in its
support. -/
theorem card_support_sum_monomial_le (s : Finset ι) (a : ι → σ →₀ ℕ) (w : ι → R) :
    #(∑ j ∈ s, monomial (a j) (w j)).support ≤ #s := by
  classical
  exact (card_le_card (support_sum_monomial_subset s a w)).trans card_image_le

/-- For a finite sum of monomials `P = ∑ j ∈ s, monomial (a j) (w j)` with exponents `a` injective
on `s`, and a function `f` with `f 0 = 0`, summing `f` over the coefficients of `P` gives
`∑ ν ∈ P.support, f (P.coeff ν) = ∑ j ∈ s, f (w j)`. -/
theorem sum_support_sum_monomial {M : Type*} [AddCommMonoid M] (s : Finset ι) {a : ι → σ →₀ ℕ}
    (ha : Set.InjOn a s) (w : ι → R) {f : R → M} (hf : f 0 = 0) :
    ∑ ν ∈ (∑ j ∈ s, monomial (a j) (w j)).support,
      f ((∑ j ∈ s, monomial (a j) (w j)).coeff ν) = ∑ j ∈ s, f (w j) := by
  classical
  rw [sum_subset (support_sum_monomial_subset s a w) fun ν _ hν ↦ by
    rw [notMem_support_iff.1 hν, hf], sum_image ha]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [coeff_sum, sum_eq_single j (fun k hk hkj ↦ ?_) fun hj' ↦ absurd hj hj', coeff_monomial,
    ite_eq_left rfl]
  rw [coeff_monomial, ite_eq_right fun h ↦ hkj (ha hk hj h.symm)]

/-- The support of a finite linear combination `∑ j ∈ s, C (w j) * X (g j)` is contained in the
image of `s` under `j ↦ Finsupp.single (g j) 1`. -/
theorem support_sum_C_mul_X_subset [DecidableEq σ] (s : Finset ι) (w : ι → R) (g : ι → σ) :
    (∑ j ∈ s, C (w j) * X (g j) : MvPolynomial σ R).support ⊆
      s.image fun j ↦ Finsupp.single (g j) 1 := by
  simp_rw [C_mul_X_eq_monomial]
  exact support_sum_monomial_subset s (fun j ↦ Finsupp.single (g j) 1) w

/-- A finite linear combination `∑ j ∈ s, C (w j) * X (g j)` has at most `#s` monomials in its
support. -/
theorem card_support_sum_C_mul_X_le (s : Finset ι) (w : ι → R) (g : ι → σ) :
    #(∑ j ∈ s, C (w j) * X (g j) : MvPolynomial σ R).support ≤ #s := by
  simp_rw [C_mul_X_eq_monomial]
  exact card_support_sum_monomial_le s (fun j ↦ Finsupp.single (g j) 1) w

/-- A linear form `∑ j, C (r j) * X j` in `card σ` variables has at most `card σ` monomials in
its support. -/
theorem card_support_linearForm_le [Fintype σ] (r : σ → R) :
    #(∑ j, C (r j) * X j : MvPolynomial σ R).support ≤ Fintype.card σ :=
  (card_support_sum_C_mul_X_le univ r id).trans_eq card_univ

/-- The products of binomial coefficients for the variable degrees sum to at most
`2 ^ (∑ᵢ dᵢ)` over the support, where `dᵢ` is the degree in variable `i`. -/
theorem sum_support_prod_choose_le [Fintype σ] (P : MvPolynomial σ R) :
    ∑ ν ∈ P.support, ∏ i, (P.degreeOf i).choose (ν i) ≤ 2 ^ ∑ i, P.degreeOf i := by
  classical
  calc ∑ ν ∈ P.support, ∏ i, (P.degreeOf i).choose (ν i)
      = ∑ f ∈ P.support.image fun ν : σ →₀ ℕ ↦ (ν : σ → ℕ), ∏ i, (P.degreeOf i).choose (f i) := by
        rw [sum_image DFunLike.coe_injective.injOn]
    _ ≤ ∑ f ∈ Fintype.piFinset fun i ↦ range (P.degreeOf i + 1),
          ∏ i, (P.degreeOf i).choose (f i) := by
        refine sum_le_sum_of_subset (image_subset_iff.2 fun ν hν ↦
          Fintype.mem_piFinset.2 fun i ↦ ?_)
        exact mem_range_succ_iff.2 (degreeOf_le_iff.1 le_rfl ν hν)
    _ = 2 ^ ∑ i, P.degreeOf i := by
        rw [← prod_univ_sum, ← prod_pow_eq_pow_sum]
        exact prod_congr rfl fun i _ ↦ Nat.sum_range_choose _

end MvPolynomial
