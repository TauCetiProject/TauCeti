/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Ring.Parity
import TauCeti.Algebra.Ring.Basic

/-!
# Identities for finite sums and products in rings and semirings

`Finset.sq_dvd_prod_sub_one_sub_sum_add_card` expands a product of elements congruent to `1`
modulo `r`, up to terms divisible by `r ^ 2`.

## Scaling weighted sums of natural numbers

In a (not necessarily associative or commutative) semiring, multiplying a weighted sum `∑ᵢ sᵢ cᵢ`
of natural numbers `cᵢ` by a natural number `d` gives the weighted sum `∑ᵢ sᵢ (cᵢ d)` of the
products, computed in `ℕ`. This turns inequalities for counts `cᵢ` weighted by a dimension `d`,
such as the strong Morse inequalities with coefficients in a `d`-dimensional space, into
inequalities for the sequence `cᵢ d` of natural numbers.

## Replacing the factors of a triple product by constants

`TauCeti.sum_sum_sum_mul_sub_eq` writes the difference between a triple sum
`∑ x, ∑ y, ∑ z, a x y * b x z * c y z` and the sum of the constant product of the three constants
over all triples, `(#s₀ * #s₁ * #s₂) * (p * q * r)`, as a sum of three one-factor discrepancies.

## Reassociating a row, a matrix and a column

`TauCeti.sum_sum_mul_mul_eq` is `Matrix.dotProduct_mulVec` written with sums over finsets:
`∑ⱼ (∑ᵢ aᵢ bᵢⱼ) cⱼ = ∑ᵢ aᵢ ∑ⱼ bᵢⱼ cⱼ`.

## Factoring sums over products of products

`Finset.sum_product_product_mul_eq_sum_mul_sum`: the sum over `(s ×ˢ s') ×ˢ (t ×ˢ t')` of
`f (i, k) * g (i', k')` is the product `(∑ p ∈ s ×ˢ t, f p) * ∑ q ∈ s' ×ˢ t', g q`.

## Weights of total weight one

`TauCeti.sum_mul_const_of_sum_eq_one`: weights of total weight `1` average a constant to itself.

`TauCeti.sum_sum_mul_mul_eq_self`: every element is the sum of its two-sided cuts
`∑ i ∈ s, ∑ j ∈ s, e i * x * e j` by a finite family summing to `1`.

## Coefficients of a Cauchy product

`TauCeti.sum_range_mul_pow_mul_mul_pow_sub`: the `n`-th term
`∑_{k ≤ n} uₖ ζᵏ v_{n-k} ζ^{n-k}` of the Cauchy product of `∑ uₖ ζᵏ` and `∑ vₖ ζᵏ` is
`ζⁿ ∑_{k ≤ n} uₖ v_{n-k}`.

`TauCeti.sum_range_mul_pow_sub_mul_sum_range_mul_pow_sub`: the same product with the coefficients
written in reverse order, `∑_{i ≤ m₁} fᵢ A^{m₁ - i}` times `∑_{j ≤ m₂} gⱼ A^{m₂ - j}`, is
`∑_{k ≤ m₁ + m₂} (∑_{i ≤ k} fᵢ g_{k - i}) A^{m₁ + m₂ - k}` when `f` and `g` vanish above `m₁` and
`m₂`.

## Splitting a power sum

`TauCeti.sum_range_pow_mul_eq_sum_add_pow_mul` splits the finite power sum `∑_{i < n} xⁱ cᵢ` in a
semiring into its terms of degree below `k` plus `xᵏ` times the shifted tail over `Ico k n`.
The coefficients need only vanish for `n ≤ i < k`.

## Double and triple sums against kernels

`Finset.sum_sum_mul_mul_eq_sum_mul_sub`: if `v` sums to `0` over `s`, pairing `u i * v j` against
a kernel equal to `α` on the diagonal and `β` off the diagonal gives
`(∑ i ∈ s, u i * v i) * (α - β)`.

`Finset.sum_sum_sum_mul_mul_mul_eq_sum_mul` gives the triple sum for a kernel depending only
on the equality pattern of the three indices.

`Finset.sum_sum_mul_eq_neg_sum_mul_sum_of_antisymm` transposes a weighted double sum of an
antisymmetric kernel, expressing it as the negative pairing of its row sums with the weight.

## Scaling vanishing subsums

`Finset.sum_mul_ite_eq_of_sum_filter_eq_zero`: multiplying the terms of a vanishing filtered subsum
by a common right factor leaves the total sum unchanged.

## Detecting singletons by a polynomial

`Finset.sum_ite_mul_prod_erase_one_sub_ite`: at the indicator vector of a predicate `p` on a
finset `t`, the polynomial `∑_{i ∈ t} xᵢ ∏_{j ∈ t \ {i}} (1 - xⱼ)` is `1` if `p` holds at a unique
element of `t` and `0` otherwise. Products of such factors over the rows and columns of a `0`/`1`
matrix detect permutation matrices, as in the witnesses of Valiant's class `VNP` that sum over
permutations.

## Products of sums with vanishing cross terms

`Finset.prod_add_eq_of_mul_eq_zero`: if `f i * g j = 0` for all distinct `i, j ∈ s` and `s` is
nonempty, then `∏ i ∈ s, (f i + g i) = ∏ i ∈ s, f i + ∏ i ∈ s, g i`: every mixed term of the
expansion vanishes.

## Products of `±1` and parity signs over set differences

`Finset.prod_eq_one_or_neg_one`: a finite product of elements each equal to `1` or `-1` is
`1` or `-1`.

`TauCeti.prod_eq_prod_or_eq_neg_prod`: if two finite families agree termwise up to sign, their
products agree up to sign.

`Finset.prod_ne_one_iff_eq_neg_one`: when `-1 ≠ 1`, such a product differs from `1` exactly when
it equals `-1`.

`Finset.neg_one_pow_sum_sdiff` and `Finset.neg_one_pow_sum_sdiff_add_sum_sdiff` relate the parity
sign of a sum of natural numbers over a set difference `u \ s` (and pairs `u \ s`, `u \ t`) to the
parity sign over `s` (and `t`).

## Extracting exponents from products of powers

`Finset.eq_of_prod_pow_mul_eq`: over an additively cancellative, additively torsion-free
commutative semiring, if `(∏ b ∈ s, x b ^ u b) * r = (∏ b ∈ s, x b ^ w b) * r` for every
`x : ι → R` and some `r ≠ 0`, then `u a = w a` for every `a ∈ s`.

## Finite products annihilating a family of functions

`TauCeti.exists_prod_sub_eq_zero`: for a family `d x g` of elements of `A` with `x` in a finite
type, there are finitely many pairs `(elt i, val i)` with `val i ∈ A` nonzero such that
`∏ i, (val i - d x (elt i))` vanishes at every `x` for which some `d x g` is nonzero.
-/

public section

namespace TauCeti

/-- Scaling a weighted sum of natural numbers `cᵢ` by a natural number `d` gives the same weighted
sum of the products `cᵢ d`: `d ∑ᵢ sᵢ cᵢ = ∑ᵢ sᵢ (cᵢ d)`. This turns the strong inequalities for
counts `cᵢ` weighted by the dimension `d` of a coefficient space into strong inequalities for the
sequence `cᵢ d`. -/
theorem natCast_mul_sum_mul_natCast {ι R : Type*} [NonAssocSemiring R] (d : ℕ) (s : ι → R)
    (c : ι → ℕ) (t : Finset ι) :
    (d : R) * ∑ i ∈ t, s i * c i = ∑ i ∈ t, s i * ((c i * d : ℕ) : R) := by
  simp only [Finset.mul_sum, ← nsmul_eq_mul, ← nsmul_eq_mul', ← mul_nsmul', Nat.mul_comm]

open Finset in
/-- Replacing the three factors of a triple product by constants one at a time: the difference of
`∑ a b c` and the triple sum `(#s₀ * #s₁ * #s₂) * (p * q * r)` of the constant product is a sum of
three one-factor discrepancies. -/
theorem sum_sum_sum_mul_sub_eq {α β γ R : Type*} [CommRing R] (a : α → β → R) (b : α → γ → R)
    (c : β → γ → R) (p q r : R) (s₀ : Finset α) (s₁ : Finset β) (s₂ : Finset γ) :
    ∑ x ∈ s₀, ∑ y ∈ s₁, ∑ z ∈ s₂, a x y * b x z * c y z -
      (#s₀ * #s₁ * #s₂ : R) * (p * q * r) =
      ∑ z ∈ s₂, ∑ x ∈ s₀, ∑ y ∈ s₁, b x z * c y z * (a x y - p) +
        p * ∑ y ∈ s₁, ∑ x ∈ s₀, ∑ z ∈ s₂, c y z * (b x z - q) +
        p * q * (#s₀ * ∑ y ∈ s₁, ∑ z ∈ s₂, (c y z - r)) := by
  have e₁ : ∑ z ∈ s₂, ∑ x ∈ s₀, ∑ y ∈ s₁, b x z * c y z * (a x y - p) =
      ∑ x ∈ s₀, ∑ y ∈ s₁, ∑ z ∈ s₂, b x z * c y z * (a x y - p) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  have e₃ : (#s₀ * #s₁ * #s₂ : R) * (p * q * r) =
      ∑ _ ∈ s₀, ∑ _ ∈ s₁, ∑ _ ∈ s₂, p * q * r := by
    simp only [sum_const, nsmul_eq_mul]
    ring
  have e₄ : (#s₀ : R) * ∑ y ∈ s₁, ∑ z ∈ s₂, (c y z - r) =
      ∑ _x ∈ s₀, ∑ y ∈ s₁, ∑ z ∈ s₂, (c y z - r) := by
    rw [sum_const, nsmul_eq_mul]
  rw [e₁, sum_comm (s := s₁), e₃, e₄]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
  ring

/-- Reassociating a product of a row, a matrix and a column: `Matrix.dotProduct_mulVec` written
with sums over finsets, `∑ⱼ (∑ᵢ aᵢ bᵢⱼ) cⱼ = ∑ᵢ aᵢ ∑ⱼ bᵢⱼ cⱼ`. -/
theorem sum_sum_mul_mul_eq {ι κ R : Type*} [NonUnitalSemiring R] (a : ι → R) (b : ι → κ → R)
    (c : κ → R) (s : Finset ι) (t : Finset κ) :
    ∑ j ∈ t, (∑ i ∈ s, a i * b i j) * c j = ∑ i ∈ s, a i * ∑ j ∈ t, b i j * c j := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Weights of total weight `1` average a constant to itself. -/
theorem sum_mul_const_of_sum_eq_one {ι α : Type*} [NonAssocSemiring α] {s : Finset ι}
    {p : ι → α} (hp : ∑ i ∈ s, p i = 1) (c : α) : ∑ i ∈ s, p i * c = c := by
  rw [← Finset.sum_mul, hp, one_mul]

/-- Every element is the sum of its two-sided cuts by a finite family summing to `1`:
`∑ i ∈ s, ∑ j ∈ s, e i * x * e j = x`. -/
theorem sum_sum_mul_mul_eq_self {ι A : Type*} [NonAssocSemiring A] {s : Finset ι} {e : ι → A}
    (he : ∑ i ∈ s, e i = 1) (x : A) : ∑ i ∈ s, ∑ j ∈ s, e i * x * e j = x := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, he, one_mul, mul_one]

open Finset in
/-- The coefficient of `ζⁿ` in the Cauchy product of `∑ uₖ ζᵏ` and `∑ vₖ ζᵏ`, written as `ζⁿ`
times a sum of coefficients. -/
theorem sum_range_mul_pow_mul_mul_pow_sub {R : Type*} [CommSemiring R] (ζ : R)
    (u v : ℕ → R) (n : ℕ) :
    ∑ k ∈ range (n + 1), u k * ζ ^ k * (v (n - k) * ζ ^ (n - k)) =
      ζ ^ n * ∑ k ∈ range (n + 1), u k * v (n - k) := by
  rw [mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← pow_mul_pow_sub ζ (mem_range_succ_iff.mp hk)]
  ring

/-- The product of `∑_{i ≤ m₁} fᵢ A^{m₁ - i}` and `∑_{j ≤ m₂} gⱼ A^{m₂ - j}`, for coefficients
vanishing above `m₁` and `m₂`, is `∑_{k ≤ m₁ + m₂} (∑_{i ≤ k} fᵢ g_{k - i}) A^{m₁ + m₂ - k}`: the
product of two polynomials, written with their coefficients in reverse order. -/
theorem sum_range_mul_pow_sub_mul_sum_range_mul_pow_sub {R : Type*} [CommSemiring R] (A : R)
    {m₁ m₂ : ℕ} {f g : ℕ → R} (hf : ∀ i, m₁ < i → f i = 0) (hg : ∀ j, m₂ < j → g j = 0) :
    (∑ i ∈ Finset.range (m₁ + 1), f i * A ^ (m₁ - i)) *
        (∑ j ∈ Finset.range (m₂ + 1), g j * A ^ (m₂ - j)) =
      ∑ k ∈ Finset.range (m₁ + m₂ + 1),
        (∑ i ∈ Finset.range (k + 1), f i * g (k - i)) * A ^ (m₁ + m₂ - k) := by
  -- Write the right side as a sum over the pairs `(i, k - i)`, then over the pairs `(i, j)` with
  -- `i + j ≤ m₁ + m₂`; both sides then agree on the pairs with `i ≤ m₁` and `j ≤ m₂`, and the
  -- other terms vanish.
  have h : ∀ k ∈ Finset.range (m₁ + m₂ + 1),
      (∑ i ∈ Finset.range (k + 1), f i * g (k - i)) * A ^ (m₁ + m₂ - k) =
        ∑ i ∈ Finset.range (k + 1), f i * g (k - i) * A ^ (m₁ + m₂ - (i + (k - i))) :=
    fun k _ ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.1 hi))]
  rw [Finset.sum_congr rfl h,
    Finset.sum_range_diag_flip (m₁ + m₂ + 1) fun i j ↦ f i * g j * A ^ (m₁ + m₂ - (i + j)),
    Finset.sum_mul_sum]
  refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans
    (Finset.sum_subset (fun i hi ↦ by simp at hi ⊢; omega) fun i _ hi ↦ ?_)
  · rw [Finset.mem_range] at hi
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
      (Finset.sum_subset (fun j hj ↦ by simp at hj ⊢; omega) fun j _ hj ↦ ?_)
    · rw [Finset.mem_range] at hj
      rw [mul_mul_mul_comm, ← pow_add]
      congr 2
      omega
    · rw [Finset.mem_range, not_lt] at hj
      rw [hg j (by omega), mul_zero, zero_mul]
  · rw [Finset.mem_range, not_lt] at hi
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hf i (by omega), zero_mul, zero_mul]

open Finset in
/-- Split `∑_{i < n} xⁱ cᵢ` at degree `k` and factor `x ^ k` on the left of the tail.
For `k > n`, the extra coefficients in the initial sum must vanish. -/
theorem sum_range_pow_mul_eq_sum_add_pow_mul {A : Type*} [Semiring A] {c : ℕ → A} {x : A}
    {n k : ℕ} (hc : ∀ i ∈ Ico n k, c i = 0) :
    ∑ i ∈ range n, x ^ i * c i =
      (∑ i ∈ range k, x ^ i * c i) + x ^ k * ∑ i ∈ Ico k n, x ^ (i - k) * c i := by
  have hmax : ∑ i ∈ range n, x ^ i * c i = ∑ i ∈ range (max k n), x ^ i * c i :=
    sum_subset (range_mono (le_max_right _ _)) fun i hi hni ↦ by
      rw [mem_range, lt_sup_iff] at hi
      rw [mem_range] at hni
      rw [hc i (mem_Ico.mpr ⟨by omega, by omega⟩), mul_zero]
  have hIco : Ico k (max k n) = Ico k n := by
    ext i
    simp only [mem_Ico, lt_sup_iff]
    omega
  rw [hmax, ← sum_range_add_sum_Ico _ (le_max_left _ _), hIco, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (mem_Ico.mp hi).1]

/-- Let `d x g` be elements of a commutative ring `R` lying in `A` (a subring, say), with `x` in a
finite type `Y`. Then there exist finitely many `elt i : G` and nonzero `val i : A` such that
`∏ i, (val i - d x (elt i)) = 0` at every `x : Y` for which some `d x g` is nonzero.

For matrices `u x g` with `det (1 - u x g)` in `A` (see
`Matrix.det_one_sub_mem_of_charpoly_coeff_mem`), the case `d x g = det (1 - u x g)` gives a product
that vanishes at every `x` for which some `u x g` does not have `1` as a characteristic root.

Adapted from `New.Selmer.exists_det_one_sub_ne_zero` and
`New.Selmer.exists_prod_sub_det_one_sub_eq_zero` in
`grh/src/New/Congruences/FirstOrder/DenominatorBound.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem exists_prod_sub_eq_zero {Y G R S : Type*} [Finite Y] [CommRing R] [SetLike S R]
    [ZeroMemClass S R] {A : S} (d : Y → G → R) (hd : ∀ x g, d x g ∈ A) :
    ∃ (k : ℕ) (elt : Fin k → G) (val : Fin k → A), (∀ i, val i ≠ 0) ∧
      ∀ x, (∃ g, d x g ≠ 0) → ∏ i, ((val i : R) - d x (elt i)) = 0 := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin {x : Y // ∃ g, d x g ≠ 0}
  -- For each `x` in this subtype, choose `g` with `d x g ≠ 0`, and record the value `d x g`.
  choose elt h_elt using fun x : {x : Y // ∃ g, d x g ≠ 0} ↦ x.property
  refine ⟨k, elt ∘ e.symm, fun i ↦ ⟨d (e.symm i) (elt (e.symm i)), hd _ _⟩, fun i h_zero ↦ ?_,
    fun x hx ↦ Finset.prod_eq_zero (Finset.mem_univ (e ⟨x, hx⟩)) ?_⟩
  · exact h_elt (e.symm i) (by simpa using congrArg ((↑) : A → R) h_zero)
  · simp

end TauCeti

namespace Finset

/-- The sum over `(s ×ˢ s') ×ˢ (t ×ˢ t')` of a product of a function of `(i, k)` and a function of
`(i', k')` is the product of the sums over `s ×ˢ t` and over `s' ×ˢ t'`. -/
theorem sum_product_product_mul_eq_sum_mul_sum {ι κ ι' κ' R : Type*}
    [NonUnitalNonAssocSemiring R] (s : Finset ι) (s' : Finset ι') (t : Finset κ) (t' : Finset κ')
    (f : ι × κ → R) (g : ι' × κ' → R) :
    ∑ c ∈ (s ×ˢ s') ×ˢ (t ×ˢ t'), f (c.1.1, c.2.1) * g (c.1.2, c.2.2) =
      (∑ p ∈ s ×ˢ t, f p) * ∑ q ∈ s' ×ˢ t', g q := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_equiv (Equiv.prodProdProdComm ι ι' κ κ') (fun c ↦ ?_) (fun _ _ ↦ rfl)
  simp only [mem_product, Equiv.prodProdProdComm_apply]
  tauto

/-- A double sum over `s × s` against a kernel equal to `α` on the diagonal and `β` off the
diagonal: if `v` sums to `0` over `s`, only the right factor `α - β` of the diagonal sum
contributes. -/
theorem sum_sum_mul_mul_eq_sum_mul_sub {ι R : Type*} [NonUnitalNonAssocRing R] (s : Finset ι)
    {u v : ι → R} (hv : ∑ i ∈ s, v i = 0) {g : ι → ι → R} {α β : R}
    (hdiag : ∀ i ∈ s, g i i = α) (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g i j = β) :
    ∑ i ∈ s, ∑ j ∈ s, u i * v j * g i j = (∑ i ∈ s, u i * v i) * (α - β) := by
  classical
  have hterm (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      u i * v j * g i j = u i * v j * β + if i = j then u i * v i * (α - β) else 0 := by
    split_ifs with h
    · subst h
      rw [hdiag i hi, mul_sub, add_sub_cancel]
    · rw [hoff i hi j hj h, add_zero]
  calc
    ∑ i ∈ s, ∑ j ∈ s, u i * v j * g i j
      = ∑ i ∈ s, ∑ j ∈ s, (u i * v j * β + if i = j then u i * v i * (α - β) else 0) :=
        sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ hterm i hi j hj
    _ = ∑ i ∈ s, ((u i * ∑ j ∈ s, v j) * β + u i * v i * (α - β)) :=
        sum_congr rfl fun i hi ↦ by
          simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_ite_eq, hi, ite_true]
    _ = (∑ i ∈ s, u i * v i) * (α - β) := by
        simp only [hv, mul_zero, zero_mul, zero_add, ← sum_mul]

/-- If `u`, `v`, `w` sum to `0` over `s`, pairing `u i * v j * w k` against a kernel `g` that
takes the value `A` on the diagonal, `B₁`, `B₂`, `B₃` where exactly the first two, the first and
third, or the last two indices agree, and `C` where all three differ gives
`(∑ i ∈ s, u i * v i * w i) * (A - B₁ - B₂ - B₃ + 2 • C)`. -/
theorem sum_sum_sum_mul_mul_mul_eq_sum_mul {ι R : Type*} [NonUnitalNonAssocRing R]
    (s : Finset ι) {u v w : ι → R} (hu : ∑ i ∈ s, u i = 0)
    (hv : ∑ i ∈ s, v i = 0) (hw : ∑ i ∈ s, w i = 0) {g : ι → ι → ι → R} {A B₁ B₂ B₃ C : R}
    (hA : ∀ i ∈ s, g i i i = A) (hB₁ : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → g i i k = B₁)
    (hB₂ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g i j i = B₂)
    (hB₃ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g i j j = B₃)
    (hC : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k → g i j k = C) :
    ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, u i * v j * w k * g i j k =
      (∑ i ∈ s, u i * v i * w i) * (A - B₁ - B₂ - B₃ + 2 • C) := by
  classical
  have hg (i) (hi : i ∈ s) (j) (hj : j ∈ s) (k) (hk : k ∈ s) : g i j k =
      C + (if i = j then B₁ - C else 0) + (if i = k then B₂ - C else 0) +
        (if j = k then B₃ - C else 0) +
          (if i = j ∧ j = k then A - B₁ - B₂ - B₃ + 2 • C else 0) := by
    rcases eq_or_ne i j with rfl | hij <;> rcases eq_or_ne i k with rfl | hik
    · simp only [hA i hi, and_self, ↓reduceIte]; abel
    · simp only [hB₁ i hi k hk hik, hik, ↓reduceIte, and_false]; abel
    · simp only [hB₂ i hi j hj hij, hij, hij.symm, ↓reduceIte, false_and]; abel
    · rcases eq_or_ne j k with rfl | hjk
      · simp only [hB₃ i hi j hj hij, hij, ↓reduceIte, false_and]; abel
      · simp only [hC i hi j hj k hk hij hik hjk, hij, hik, hjk, ↓reduceIte, false_and]; abel
  -- Swap sums and factor `w j`, then `v j`, out on the right, leaving the sum of `u` over `i`.
  have hu' : ∑ i ∈ s, ∑ j ∈ s, u i * v j * w j = 0 := by
    rw [sum_comm]
    simp only [← sum_mul, hu, zero_mul, sum_const_zero]
  calc ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, u i * v j * w k * g i j k
      = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, u i * v j * w k * (C + (if i = j then B₁ - C else 0) +
          (if i = k then B₂ - C else 0) + (if j = k then B₃ - C else 0) +
          (if i = j ∧ j = k then A - B₁ - B₂ - B₃ + 2 • C else 0)) :=
        sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦ by
          rw [hg i hi j hj k hk]
    _ = _ := by
      simp only [ite_and, mul_add, mul_ite, mul_zero, sum_add_distrib, ← mul_sum, ← sum_mul,
        hu', hv, hw, zero_mul, sum_ite_irrel, sum_const_zero, ite_self, add_zero, sum_ite_eq,
        zero_add, sum_ite_mem, inter_self]

/-- Pairing an antisymmetric kernel with a weight on its second coordinate gives the negative
of pairing its row sums with that weight. -/
theorem sum_sum_mul_eq_neg_sum_mul_sum_of_antisymm {ι R : Type*}
    [NonUnitalNonAssocCommRing R] (s : Finset ι) {θ : ι → ι → R}
    (hθ : ∀ x ∈ s, ∀ y ∈ s, θ x y = -θ y x) (f : ι → R) :
    ∑ x ∈ s, ∑ y ∈ s, θ x y * f y = -(∑ x ∈ s, f x * ∑ y ∈ s, θ x y) := by
  rw [sum_comm]
  simp only [← sum_neg_distrib, mul_sum]
  exact sum_congr rfl fun y hy => sum_congr rfl fun x hx => by
    rw [hθ x hx y hy, neg_mul, mul_comm]

/-- Multiplying the terms of a vanishing filtered subsum by a common right factor leaves the total
sum unchanged. -/
theorem sum_mul_ite_eq_of_sum_filter_eq_zero {ι R : Type*} [NonAssocSemiring R]
    (s : Finset ι) (p : ι → Prop) [DecidablePred p] {f : ι → R} (t : R)
    (hp : ∑ i ∈ s with p i, f i = 0) :
    ∑ i ∈ s, f i * (if p i then t else 1) = ∑ i ∈ s, f i := by
  simp only [mul_ite, mul_one, sum_ite, ← sum_mul, hp, zero_mul, zero_add]
  rw [← sum_filter_add_sum_filter_not s p, hp, zero_add]

/-- At the indicator vector of a predicate `p` on a finset `t`, the polynomial
`∑ i ∈ t, xᵢ ∏_{j ∈ t \ {i}} (1 - xⱼ)` takes the value `1` if `p` holds at a unique element of `t`
and `0` otherwise: its `i`-th term is `1` exactly when `{j ∈ t | p j} = {i}`. -/
theorem sum_ite_mul_prod_erase_one_sub_ite {ι R : Type*} [DecidableEq ι] [CommRing R]
    (t : Finset ι) (p : ι → Prop) [DecidablePred p] :
    ∑ i ∈ t, (if p i then (1 : R) else 0) *
        ∏ j ∈ t.erase i, (1 - if p j then (1 : R) else 0) =
      if #{i ∈ t | p i} = 1 then 1 else 0 := by
  have hterm (i : ι) (hi : i ∈ t) :
      (if p i then (1 : R) else 0) * ∏ j ∈ t.erase i, (1 - if p j then (1 : R) else 0) =
        if {j ∈ t | p j} = {i} then 1 else 0 := by
    have hsub (j : ι) : (1 - if p j then (1 : R) else 0) = if ¬p j then 1 else 0 := by
      split_ifs <;> simp
    simp only [hsub, prod_boole, ite_zero_mul_ite_zero, mul_one]
    refine if_congr ?_ rfl rfl
    simp only [eq_singleton_iff_unique_mem, mem_filter]
    refine ⟨fun ⟨hpi, h⟩ ↦ ⟨⟨hi, hpi⟩, fun j ⟨hjt, hpj⟩ ↦ ?_⟩,
      fun ⟨⟨_, hpi⟩, h⟩ ↦ ⟨hpi, fun j hj hpj ↦ ?_⟩⟩
    · by_contra hji
      exact h j (mem_erase.2 ⟨hji, hjt⟩) hpj
    · exact (mem_erase.1 hj).1 (h j ⟨mem_of_mem_erase hj, hpj⟩)
  rw [sum_congr rfl hterm]
  split_ifs with h
  · obtain ⟨a, ha⟩ := card_eq_one.1 h
    have hat : a ∈ t := (mem_filter.1 (ha.symm ▸ mem_singleton_self a)).1
    simp [ha, hat, singleton_inj]
  · refine sum_eq_zero fun i _ ↦ ite_eq_right_iff.2 fun h' ↦ absurd ?_ h
    rw [h', card_singleton]

/-- If every factor is `1` modulo `r`, its product is `1 + ∑ (u i - 1)` modulo `r²`. -/
theorem sq_dvd_prod_sub_one_sub_sum_add_card {R ι : Type*} [CommRing R] (s : Finset ι)
    {u : ι → R} {r : R} (hu : ∀ i ∈ s, r ∣ u i - 1) :
    r ^ 2 ∣ ∏ i ∈ s, u i - 1 - ∑ i ∈ s, u i + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    obtain ⟨f, hf⟩ := ih fun i hi ↦ hu i (mem_insert_of_mem hi)
    obtain ⟨c, hc⟩ := hu a (mem_insert_self a s)
    obtain ⟨e, he⟩ : r ∣ ∑ i ∈ s, u i - s.card := by
      simpa [sum_sub_distrib] using dvd_sum fun i hi ↦ hu i (mem_insert_of_mem hi)
    rw [prod_insert has, sum_insert has, card_insert_of_notMem has]
    push_cast
    refine ⟨f + c * (r * f + e), ?_⟩
    linear_combination (∏ i ∈ s, u i - 1) * hc + (1 + r * c) * hf + r * c * he

/-- If `f i * g j = 0` for all distinct `i, j ∈ s`, the product of the `f i + g i` over a nonempty
`s` is `∏ i ∈ s, f i + ∏ i ∈ s, g i`: every term of the expansion mixing an `f` and a `g` vanishes.
For an empty `s` the left-hand side is `1` and the right-hand side is `2`. -/
theorem prod_add_eq_of_mul_eq_zero {ι R : Type*} [CommSemiring R] {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → R} (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * g j = 0) :
    ∏ i ∈ s, (f i + g i) = ∏ i ∈ s, f i + ∏ i ∈ s, g i := by
  classical
  rw [prod_add, sum_eq_add_of_mem s ∅ (mem_powerset_self s) (empty_mem_powerset s) hs.ne_empty]
  · simp
  rintro t ht ⟨hts, ht'⟩
  rw [mem_powerset] at ht
  obtain ⟨i, hi⟩ := nonempty_of_ne_empty ht'
  obtain ⟨j, hj⟩ := sdiff_nonempty.mpr fun h ↦ hts (ht.antisymm h)
  have hij : i ≠ j := fun h' ↦ (mem_sdiff.mp hj).2 (h' ▸ hi)
  rw [← mul_prod_erase t f hi, ← mul_prod_erase _ g hj, mul_mul_mul_comm,
    h i (ht hi) j (mem_sdiff.mp hj).1 hij, zero_mul]

end Finset

namespace TauCeti

/-- If two finite families agree termwise up to sign, their products agree up to sign. -/
theorem prod_eq_prod_or_eq_neg_prod {M : Type*} [CommMonoid M] [HasDistribNeg M]
    {α : Type*} (s : Finset α) (a b : α → M)
    (h : ∀ i ∈ s, a i = b i ∨ a i = -b i) :
    ∏ i ∈ s, a i = ∏ i ∈ s, b i ∨ ∏ i ∈ s, a i = -∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_eq_mul_or_eq_neg_mul (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end TauCeti

namespace Finset

/-- A finite product of elements each equal to `1` or `-1` is equal to `1` or `-1`. -/
theorem prod_eq_one_or_neg_one {ι M : Type*} [CommMonoid M] [HasDistribNeg M]
    (s : Finset ι) {f : ι → M} (hf : ∀ i ∈ s, f i = 1 ∨ f i = -1) :
    ∏ i ∈ s, f i = 1 ∨ ∏ i ∈ s, f i = -1 :=
  prod_induction f (fun x ↦ x = 1 ∨ x = -1)
    (fun _ _ ha hb ↦ by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp)
    (Or.inl rfl) hf

/-- A finite product of elements each equal to `1` or `-1` differs from `1` exactly when it equals
`-1`, provided `-1 ≠ 1`. -/
theorem prod_ne_one_iff_eq_neg_one {ι M : Type*} [CommMonoid M] [HasDistribNeg M]
    {s : Finset ι} {f : ι → M} (hf : ∀ i ∈ s, f i = 1 ∨ f i = -1) (h : (-1 : M) ≠ 1) :
    ∏ i ∈ s, f i ≠ 1 ↔ ∏ i ∈ s, f i = -1 := by
  have := prod_eq_one_or_neg_one s hf
  grind

/-- The parity sign of a sum of natural numbers over a set difference `u \ s` (with `s ⊆ u`)
equals the parity sign of the sum over `u` times the parity sign of the sum over `s`. -/
theorem neg_one_pow_sum_sdiff {ι M : Type*} [DecidableEq ι] [Monoid M] [HasDistribNeg M]
    {s u : Finset ι} (hsu : s ⊆ u) (f : ι → ℕ) :
    (-1 : M) ^ (∑ x ∈ u \ s, f x) = (-1 : M) ^ (∑ x ∈ u, f x) * (-1 : M) ^ (∑ x ∈ s, f x) := by
  rw [← sum_sdiff hsu, add_comm, TauCeti.neg_one_pow_add_mul_neg_one_pow]

/-- The parity sign of the sum of `f` over two set differences `u \ s` and `u \ t` inside the same
finset `u` equals the parity sign of the sum over `s` and `t`. -/
theorem neg_one_pow_sum_sdiff_add_sum_sdiff {ι M : Type*} [DecidableEq ι] [Monoid M]
    [HasDistribNeg M] {s t u : Finset ι} (hsu : s ⊆ u) (htu : t ⊆ u) (f : ι → ℕ) :
    (-1 : M) ^ (∑ x ∈ u \ s, f x + ∑ y ∈ u \ t, f y) =
      (-1 : M) ^ (∑ x ∈ s, f x + ∑ y ∈ t, f y) := by
  rw [pow_add, neg_one_pow_sum_sdiff hsu f, neg_one_pow_sum_sdiff htu f]
  simp only [← pow_add]
  have hexp : (∑ x ∈ u, f x) + (∑ x ∈ s, f x) + ((∑ x ∈ u, f x) + (∑ y ∈ t, f y)) =
      (∑ x ∈ s, f x + ∑ y ∈ t, f y) + 2 * (∑ x ∈ u, f x) := by
    omega
  rw [hexp, TauCeti.neg_one_pow_add_two_mul]

/-- Over an additively cancellative, additively torsion-free commutative semiring, if
`(∏ b ∈ s, x b ^ u b) * r = (∏ b ∈ s, x b ^ w b) * r` for every `x : ι → R` and `r ≠ 0`, then
`u a = w a` for every `a ∈ s`. -/
theorem eq_of_prod_pow_mul_eq {ι R : Type*} [CommSemiring R] [IsCancelAdd R] [IsAddTorsionFree R]
    {s : Finset ι} {u w : ι → ℕ} {r : R} (hr : r ≠ 0)
    (h : ∀ x : ι → R, (∏ b ∈ s, x b ^ u b) * r = (∏ b ∈ s, x b ^ w b) * r) {a : ι} (ha : a ∈ s) :
    u a = w a := by
  classical
  let x : ι → R := fun b ↦ if b = a then 2 else 1
  have hprod (v : ι → ℕ) : ∏ b ∈ s, x b ^ v b = (2 : R) ^ v a := by
    rw [prod_eq_single a (fun b _ hb ↦ by simp [x, hb]) (fun h' ↦ absurd ha h')]
    simp [x]
  have hx : (2 ^ u a) • r = (2 ^ w a) • r := by
    have h2 (n : ℕ) : (2 : R) ^ n * r = (2 ^ n) • r := by
      rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    simpa only [hprod, h2] using h x
  -- `IsAddTorsionFree.nsmul_left_injective` takes the bundled `AddCancelMonoid` class rather than
  -- the `IsCancelAdd` mixin (Mathlib has no global instance from `[AddMonoid R] [IsCancelAdd R]`
  -- to avoid diamonds). Assemble it locally from the ambient `AddMonoid R` so its `toAddMonoid`
  -- agrees definitionally with `hx`; `let` (not `letI`) is required in `Prop` proofs.
  let : AddCancelMonoid R :=
    { (inferInstance : AddMonoid R), (inferInstance : IsCancelAdd R) with }
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) (IsAddTorsionFree.nsmul_left_injective hr hx)

end Finset
