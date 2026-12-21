/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Ring.Parity

/-!
# Identities for finite sums and products in commutative rings

`Finset.sq_dvd_prod_sub_one_sub_sum_add_card` expands a product of elements congruent to `1`
modulo `r`, up to terms divisible by `r ^ 2`. Its additive counterpart is exact:
`Fintype.sum_eq_card_add_sum_sub_one` writes the sum of a family equal to `1` outside a finset `s`
as `card ι + ∑ i ∈ s, (g i - 1)`.

## Scaling weighted sums of natural numbers

In a commutative semiring, multiplying a weighted sum `∑ᵢ sᵢ cᵢ` of natural numbers `cᵢ` by a
natural number `d` gives the weighted sum `∑ᵢ sᵢ (cᵢ d)` of the products, computed in `ℕ`. This
turns inequalities for counts `cᵢ` weighted by a dimension `d`, such as the strong Morse
inequalities with coefficients in a `d`-dimensional space, into inequalities for the sequence
`cᵢ d` of natural numbers.

## Replacing the factors of a triple product by constants

`TauCeti.sum_sum_sum_mul_sub_eq` writes the difference between a triple sum
`∑ x, ∑ y, ∑ z, a x y * b x z * c y z` and the sum of the constant product of the three constants
over all triples, `(#s₀ * #s₁ * #s₂) * (p * q * r)`, as a sum of three one-factor discrepancies.

## Reassociating a row, a matrix and a column

`TauCeti.sum_sum_mul_mul_eq` is `Matrix.dotProduct_mulVec` written with sums over finsets:
`∑ⱼ (∑ᵢ aᵢ bᵢⱼ) cⱼ = ∑ᵢ aᵢ ∑ⱼ bᵢⱼ cⱼ`.

## Factoring sums over products of products

`TauCeti.sum_prod_type_prod_type_mul_eq_sum_mul_sum`: the sum over `(ι × ι') × (κ × κ')` of
`f (i, k) * g (i', k')` is the product `(∑ p, f p) * ∑ q, g q` of the sums over `ι × κ` and over
`ι' × κ'`.

## Weights of total weight one

`TauCeti.sum_mul_const_of_sum_eq_one`: weights of total weight `1` average a constant to itself.

## Coefficients of a Cauchy product

`TauCeti.sum_range_mul_pow_mul_mul_pow_sub`: the `n`-th term
`∑_{k ≤ n} uₖ ζᵏ v_{n-k} ζ^{n-k}` of the Cauchy product of `∑ uₖ ζᵏ` and `∑ vₖ ζᵏ` is
`ζⁿ ∑_{k ≤ n} uₖ v_{n-k}`.

`TauCeti.sum_range_mul_pow_sub_mul_sum_range_mul_pow_sub`: the same product with the coefficients
written in reverse order, `∑_{i ≤ m₁} fᵢ A^{m₁ - i}` times `∑_{j ≤ m₂} gⱼ A^{m₂ - j}`, is
`∑_{k ≤ m₁ + m₂} (∑_{i ≤ k} fᵢ g_{k - i}) A^{m₁ + m₂ - k}` when `f` and `g` vanish above `m₁` and
`m₂`.

## Restricting a weighted sum to the points in a set

`Finset.sum_filter_mem_mul_eq`: when the weight `w` vanishes outside a set `U`, the weighted sum
`∑ s ∈ S, w s * r s` only sees the points of `S` lying in `U`.

## Detecting singletons by a polynomial

`Finset.sum_ite_mem_mul_prod_erase_one_sub_ite_mem`: at the indicator vector of a finset `s`, the
polynomial `∑ᵢ xᵢ ∏_{j ≠ i} (1 - xⱼ)` is `1` if `s` is a singleton and `0` otherwise. Products of
such factors over the rows and columns of a `0`/`1` matrix detect permutation matrices, as in the
witnesses of Valiant's class `VNP` that sum over permutations.

## Pairing antisymmetric kernels

`Finset.sum_sum_mul_eq_neg_sum_mul_sum_of_antisymm` transposes a weighted double sum of an
antisymmetric kernel, expressing it as the negative pairing of its row sums with the weight.

## Factors annihilated by a multiplier

`Finset.mul_prod_add_eq_of_mul_eq_zero`: if `a * e = 0`, then
`a * ∏ l ∈ s, (g l + e) = a * ∏ l ∈ s, g l`.

`Finset.prod_add_eq_of_mul_eq_zero`: if `f i * g j = 0` for all `i, j ∈ s` and `s` is nonempty,
then `∏ i ∈ s, (f i + g i) = ∏ i ∈ s, f i + ∏ i ∈ s, g i`: every mixed term of the expansion
vanishes.

## Products of `±1`

`Finset.prod_eq_one_or_neg_one`: a finite product of elements each equal to `1` or `-1` is
`1` or `-1`.

`Finset.prod_ne_one_iff_eq_neg_one`: when `-1 ≠ 1`, such a product differs from `1` exactly when
it equals `-1`.

## Extracting exponents from products of powers

`Finset.eq_of_prod_pow_mul_eq`: over an additively torsion-free commutative ring, if
`(∏ b, x b ^ u b) * r = (∏ b, x b ^ w b) * r` for every `x : ι → R` and some `r ≠ 0`, then
`u a = w a` for every `a`.
-/

public section

namespace TauCeti

/-- Scaling a weighted sum of natural numbers `cᵢ` by a natural number `d` gives the same weighted
sum of the products `cᵢ d`: `d ∑ᵢ sᵢ cᵢ = ∑ᵢ sᵢ (cᵢ d)`. This turns the strong inequalities for
counts `cᵢ` weighted by the dimension `d` of a coefficient space into strong inequalities for the
sequence `cᵢ d`. -/
theorem natCast_mul_sum_mul_natCast {ι R : Type*} [CommSemiring R] (d : ℕ) (s : ι → R)
    (c : ι → ℕ) (t : Finset ι) :
    (d : R) * ∑ i ∈ t, s i * c i = ∑ i ∈ t, s i * ((c i * d : ℕ) : R) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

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

/-- The sum over `(ι × ι') × (κ × κ')` of a product of a function of `(i, k)` and a function of
`(i', k')` is the product of the sums over `ι × κ` and over `ι' × κ'`. -/
theorem sum_prod_type_prod_type_mul_eq_sum_mul_sum {ι κ ι' κ' R : Type*} [Fintype ι] [Fintype κ]
    [Fintype ι'] [Fintype κ'] [NonUnitalNonAssocSemiring R] (f : ι × κ → R) (g : ι' × κ' → R) :
    ∑ c : (ι × ι') × (κ × κ'), f (c.1.1, c.2.1) * g (c.1.2, c.2.2) = (∑ p, f p) * ∑ q, g q := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  exact Fintype.sum_equiv (Equiv.prodProdProdComm ι ι' κ κ') _ _ fun c ↦ rfl

/-- Weights of total weight `1` average a constant to itself. -/
theorem sum_mul_const_of_sum_eq_one {ι α : Type*} [NonAssocSemiring α] {s : Finset ι}
    {p : ι → α} (hp : ∑ i ∈ s, p i = 1) (c : α) : ∑ i ∈ s, p i * c = c := by
  rw [← Finset.sum_mul, hp, one_mul]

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
/-- A double sum against a matrix with the value `α` on the diagonal and `β` off the diagonal:
if `v` has coordinate sum `0`, only the multiple `α - β` of the identity contributes. -/
theorem sum_sum_mul_mul_eq_sub_mul_sum {ι R : Type*} [Fintype ι] [CommRing R]
    {u v : ι → R} (hv : ∑ i, v i = 0) {g : ι → ι → R} {α β : R} (hdiag : ∀ i, g i i = α)
    (hoff : ∀ i j, i ≠ j → g i j = β) :
    ∑ i, ∑ j, u i * v j * g i j = (α - β) * ∑ i, u i * v i := by
  classical
  have hterm (i j : ι) :
      u i * v j * g i j = u i * v j * β + if i = j then u i * v i * (α - β) else 0 := by
    split_ifs with h
    · subst h
      rw [hdiag]
      ring
    · rw [hoff i j h, add_zero]
  simp only [hterm, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_mul, ← mul_sum, hv,
    mul_zero, zero_mul, zero_add]
  ring

end TauCeti

namespace Finset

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

/-- If the weight `w` vanishes outside `U`, then the weighted sum over the points of `S` lying in
`U` is the weighted sum over all of `S`. -/
theorem sum_filter_mem_mul_eq {α R : Type*} [NonUnitalNonAssocSemiring R] (S : Finset α)
    (U : Set α) [DecidablePred (· ∈ U)] {w r : α → R} (hw : ∀ s ∉ U, w s = 0) :
    ∑ s ∈ S.filter (· ∈ U), w s * r s = ∑ s ∈ S, w s * r s :=
  sum_filter_of_ne fun s _ hs ↦ by_contra fun hsU ↦ hs <| by rw [hw s hsU, zero_mul]

/-- Multiplying the terms of a vanishing subsum by a common right factor leaves the total sum
unchanged. -/
theorem sum_mul_ite_eq_of_subsum_eq_zero {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (I : Finset ι) {f : ι → R} (t : R) (hI : ∑ i ∈ I, f i = 0) :
    ∑ i, f i * (if i ∈ I then t else 1) = ∑ i, f i := by
  calc
    ∑ i, f i * (if i ∈ I then t else 1) = ∑ i ∈ Iᶜ, f i := by
      simp only [mul_ite, mul_one, sum_ite, filter_mem_eq_inter, univ_inter,
        filter_notMem_eq_sdiff, ← compl_eq_univ_sdiff, ← sum_mul, hI, zero_mul, zero_add]
    _ = ∑ i, f i := by rw [← sum_add_sum_compl I, hI, zero_add]

/-- At the indicator vector of a finset `s`, the polynomial `∑ᵢ xᵢ ∏_{j ≠ i} (1 - xⱼ)` takes the
value `1` if `s` is a singleton and `0` otherwise: its `i`-th term is `1` exactly when `s = {i}`. -/
theorem sum_ite_mem_mul_prod_erase_one_sub_ite_mem {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (s : Finset ι) :
    ∑ i, (if i ∈ s then (1 : R) else 0) * ∏ j ∈ univ.erase i, (1 - if j ∈ s then (1 : R) else 0) =
      if #s = 1 then 1 else 0 := by
  have hterm : ∀ i, (if i ∈ s then (1 : R) else 0) *
      ∏ j ∈ univ.erase i, (1 - if j ∈ s then (1 : R) else 0) = if s = {i} then 1 else 0 := by
    intro i
    have hsub : ∀ j, (1 - if j ∈ s then (1 : R) else 0) = if j ∉ s then 1 else 0 := by
      intro j
      split_ifs <;> simp_all
    simp only [hsub, prod_boole, ite_zero_mul_ite_zero, mul_one, eq_singleton_iff_unique_mem]
    refine if_congr ⟨fun ⟨hi, h⟩ ↦ ⟨hi, fun j hj ↦ ?_⟩, fun ⟨hi, h⟩ ↦ ⟨hi, fun j hj hjs ↦ ?_⟩⟩
      rfl rfl
    · by_contra hji
      exact h j (mem_erase.2 ⟨hji, mem_univ j⟩) hj
    · exact (mem_erase.1 hj).1 (h j hjs)
  simp only [hterm]
  split_ifs with h
  · obtain ⟨a, rfl⟩ := card_eq_one.1 h
    simp [singleton_inj]
  · refine sum_eq_zero fun i _ ↦ ite_eq_right_iff.2 ?_
    rintro rfl
    exact absurd (card_singleton i) h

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

/-- If `a * e = 0`, the factors `g l + e` multiply `a` as the factors `g l` do:
`a * ∏ l ∈ s, (g l + e) = a * ∏ l ∈ s, g l`. -/
theorem mul_prod_add_eq_of_mul_eq_zero {ι R : Type*} [CommSemiring R] {a e : R} (g : ι → R)
    (h : a * e = 0) (s : Finset ι) : a * ∏ l ∈ s, (g l + e) = a * ∏ l ∈ s, g l := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert l s hl ih =>
    calc a * ∏ l ∈ insert l s, (g l + e) = (g l + e) * (a * ∏ l ∈ s, g l) := by
          rw [prod_insert hl, mul_left_comm, ih]
      _ = g l * (a * ∏ l ∈ s, g l) + a * e * ∏ l ∈ s, g l := by ring
      _ = a * ∏ l ∈ insert l s, g l := by rw [h, zero_mul, add_zero, prod_insert hl, mul_left_comm]

/-- If `f i * g j = 0` for all `i, j ∈ s`, the product of the `f i + g i` over a nonempty `s` is
`∏ i ∈ s, f i + ∏ i ∈ s, g i`: every term of the expansion mixing an `f` and a `g` vanishes. For
an empty `s` the left-hand side is `1` and the right-hand side is `2`. -/
theorem prod_add_eq_of_mul_eq_zero {ι R : Type*} [CommSemiring R] {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → R} (h : ∀ i ∈ s, ∀ j ∈ s, f i * g j = 0) :
    ∏ i ∈ s, (f i + g i) = ∏ i ∈ s, f i + ∏ i ∈ s, g i := by
  classical
  rw [prod_add, sum_eq_add_of_mem s ∅ (mem_powerset_self s) (empty_mem_powerset s) hs.ne_empty]
  · simp
  rintro t ht ⟨hts, ht'⟩
  rw [mem_powerset] at ht
  obtain ⟨i, hi⟩ := nonempty_of_ne_empty ht'
  obtain ⟨j, hj⟩ := sdiff_nonempty.mpr fun h ↦ hts (ht.antisymm h)
  rw [← mul_prod_erase t f hi, ← mul_prod_erase _ g hj, mul_mul_mul_comm,
    h i (ht hi) j (mem_sdiff.mp hj).1, zero_mul]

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

/-- The parity sign of a sum of natural numbers over the complement `sᶜ` of a finset equals the
parity sign of the total sum times the parity sign of the sum over `s`. -/
theorem neg_one_pow_sum_compl {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [Monoid M] [HasDistribNeg M] (s : Finset ι) (f : ι → ℕ) :
    (-1 : M) ^ (∑ x ∈ sᶜ, f x) = (-1 : M) ^ (∑ x, f x) * (-1 : M) ^ (∑ x ∈ s, f x) := by
  rw [← sum_compl_add_sum s f, add_comm, TauCeti.neg_one_pow_add_mul_neg_one_pow]

/-- The parity sign of the sum of `f` over the complements `sᶜ` and `tᶜ` of two finsets of the
same finite type equals the parity sign of the sum over `s` and `t`. -/
theorem neg_one_pow_sum_compl_add_sum_compl {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [Monoid M] [HasDistribNeg M] (s t : Finset ι) (f : ι → ℕ) :
    (-1 : M) ^ (∑ x ∈ sᶜ, f x + ∑ y ∈ tᶜ, f y) =
      (-1 : M) ^ (∑ x ∈ s, f x + ∑ y ∈ t, f y) := by
  rw [pow_add, neg_one_pow_sum_compl s f, neg_one_pow_sum_compl t f]
  simp only [← pow_add]
  -- Regroup the two copies of `∑ x, f x` into `2 * ∑ x, f x` on the right to match
  -- `TauCeti.neg_one_pow_add_two_mul`.
  have hexp :
      (∑ x, f x) + (∑ x ∈ s, f x) + ((∑ x, f x) + (∑ y ∈ t, f y)) =
        (∑ x ∈ s, f x + ∑ y ∈ t, f y) + 2 * (∑ x, f x) := by
    omega
  rw [hexp, TauCeti.neg_one_pow_add_two_mul]

/-- Over an additively torsion-free commutative ring, if
`(∏ b, x b ^ u b) * r = (∏ b, x b ^ w b) * r` for every `x : ι → R` and `r ≠ 0`, then
`u a = w a` for every `a`. -/
theorem eq_of_prod_pow_mul_eq {ι R : Type*} [Fintype ι] [CommRing R] [IsAddTorsionFree R]
    {u w : ι → ℕ} {r : R} (hr : r ≠ 0)
    (h : ∀ x : ι → R, (∏ b, x b ^ u b) * r = (∏ b, x b ^ w b) * r) (a : ι) :
    u a = w a := by
  classical
  let x : ι → R := fun b ↦ if b = a then 2 else 1
  have hprod (v : ι → ℕ) : ∏ b, x b ^ v b = (2 : R) ^ v a := by
    rw [prod_eq_single a (fun b _ hb ↦ by simp [x, hb]) (by simp)]; simp [x]
  have heq : ((2 : ℤ) ^ u a - (2 : ℤ) ^ w a) • r = 0 := by
    have hx := h x
    simp only [hprod] at hx
    rw [zsmul_eq_mul]
    push_cast
    rw [sub_mul, hx, sub_self]
  have hpow : (2 : ℤ) ^ u a = (2 : ℤ) ^ w a :=
    sub_eq_zero.mp (by_contra fun hne ↦ hr ((IsAddTorsionFree.zsmul_eq_zero_iff_right hne).mp heq))
  exact pow_right_injective₀ (by decide : (0 : ℤ) < 2) (by decide) hpow

end Finset

/-- The sum of a family that equals `1` outside a finset `s` is the number of indices plus the
excesses `g i - 1` over `s`. -/
theorem Fintype.sum_eq_card_add_sum_sub_one {ι R : Type*} [Fintype ι] [AddCommGroupWithOne R]
    {g : ι → R} (s : Finset ι) (hg : ∀ i ∉ s, g i = 1) :
    ∑ i, g i = Fintype.card ι + ∑ i ∈ s, (g i - 1) := by
  rw [Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by rw [hg i hi, sub_self],
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_one, add_sub_cancel]
