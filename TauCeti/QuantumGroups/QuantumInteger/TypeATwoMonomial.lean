/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Defs
public import TauCeti.QuantumGroups.QuantumInteger.Straightening

/-!
# The two families of monomials of type `A₂`

For two elements `a`, `b` of an algebra over a field and a scalar `u`, consider the products of
divided powers in `u`

`a^(l) b^(m) a^(n)` and `b^(l) a^(m) b^(n)`, with `m ≥ l + n`.

If `a` and `b` satisfy the quantum Serre relations of type `A₂`, the two products for `m = l + n`
that correspond to each other are equal. So the products can be indexed by triples `(x, y, z)`. If
the quantum factorials of `x + y` and `y + z` are not zero, the product at `(x, y, z)` is
`a^(x) t^(y) b^(z)` plus a combination of the `a^(x') t^(y') b^(z')` with `y' < y`, where
`t = b a - u a b`.

## Main definitions

* `TauCeti.typeATwoMonomial`: the product at `(x, y, z)`.

## Main results

* `TauCeti.typeATwoMonomial_swap`: if the two products for `m = l + n` agree, then exchanging `a`
  and `b` permutes the products.
* `TauCeti.range_typeATwoMonomial`: under the same condition, the products are those of the two
  families.
* `TauCeti.typeATwoMonomial_sub_mem_span`: the triangular expansion, if the quantum factorials of
  `x + y` and `y + z` are not zero.

## References

* G. Lusztig, *Canonical bases arising from quantized enveloping algebras*, J. Amer. Math. Soc. 3
  (1990), 447-498.
* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), Example 12.2.
-/

public section

namespace TauCeti

open Finset Submodule

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {u : K} {a b t : A}

/-- The product of divided powers in `u` at `(x, y, z)`: it is `a^(x) b^(y + z) a^(y)` if `x ≤ z`,
and `b^(y) a^(x + y) b^(z)` if `z < x`. -/
noncomputable def typeATwoMonomial (u : K) (a b : A) (p : ℕ × ℕ × ℕ) : A :=
  if p.1 ≤ p.2.2 then
    quantumDividedPower u a p.1 * quantumDividedPower u b (p.2.1 + p.2.2) *
      quantumDividedPower u a p.2.1
  else
    quantumDividedPower u b p.2.1 * quantumDividedPower u a (p.1 + p.2.1) *
      quantumDividedPower u b p.2.2

theorem typeATwoMonomial_of_le (u : K) (a b : A) {x y z : ℕ} (h : x ≤ z) :
    typeATwoMonomial u a b (x, y, z) =
      quantumDividedPower u a x * quantumDividedPower u b (y + z) * quantumDividedPower u a y :=
  ite_eq_left h

theorem typeATwoMonomial_of_lt (u : K) (a b : A) {x y z : ℕ} (h : z < x) :
    typeATwoMonomial u a b (x, y, z) =
      quantumDividedPower u b y * quantumDividedPower u a (x + y) * quantumDividedPower u b z :=
  ite_eq_right h.not_ge

@[simp]
theorem typeATwoMonomial_inv (u : K) (a b : A) :
    typeATwoMonomial u⁻¹ a b = typeATwoMonomial u a b := by
  funext p
  simp only [typeATwoMonomial, quantumDividedPower_inv]

/-- If `a^(l) b^(l + n) a^(n) = b^(n) a^(l + n) b^(l)` for all `l` and `n`, then the product of
divided powers for `(b, a)` at `(y + z - m, m, x + y - m)`, where `m = min x z`, is the one for
`(a, b)` at `(x, y, z)`. The hypothesis holds if `a` and `b` satisfy the quantum Serre relations of
type `A₂`, by `quantumDividedPower_mul_mul_quantumDividedPower_of_mul_eq_smul_mul_add`. -/
theorem typeATwoMonomial_swap
    (h : ∀ l n, quantumDividedPower u a l * quantumDividedPower u b (l + n) *
      quantumDividedPower u a n = quantumDividedPower u b n * quantumDividedPower u a (l + n) *
        quantumDividedPower u b l) (x y z : ℕ) :
    typeATwoMonomial u b a (y + z - min x z, min x z, x + y - min x z) =
      typeATwoMonomial u a b (x, y, z) := by
  rcases lt_trichotomy x z with hxz | hxz | hxz
  · have h' : x + y - x < y + z - x := by omega
    rw [min_eq_left hxz.le, typeATwoMonomial_of_le u a b hxz.le, typeATwoMonomial_of_lt u b a h',
      show y + z - x + x = y + z by omega, Nat.add_sub_cancel_left]
  · have h' : y + x - x ≤ x + y - x := by omega
    rw [← hxz, min_self, typeATwoMonomial_of_le u a b le_rfl, typeATwoMonomial_of_le u b a h',
      Nat.add_sub_cancel, Nat.add_sub_cancel_left, add_comm y x, h x y]
  · have h' : y + z - z ≤ x + y - z := by omega
    rw [min_eq_right hxz.le, typeATwoMonomial_of_lt u a b hxz, typeATwoMonomial_of_le u b a h',
      show z + (x + y - z) = x + y by omega, Nat.add_sub_cancel]

/-- If `a^(l) b^(l + n) a^(n) = b^(n) a^(l + n) b^(l)` for all `l` and `n`, then the products at the
triples `(x, y, z)` are the products `a^(l) b^(m) a^(n)` and `b^(l) a^(m) b^(n)` with `l + n ≤ m`.
The hypothesis holds if `a` and `b` satisfy the quantum Serre relations of type `A₂`, by
`quantumDividedPower_mul_mul_quantumDividedPower_of_mul_eq_smul_mul_add`. -/
theorem range_typeATwoMonomial
    (h : ∀ l n, quantumDividedPower u a l * quantumDividedPower u b (l + n) *
      quantumDividedPower u a n = quantumDividedPower u b n * quantumDividedPower u a (l + n) *
        quantumDividedPower u b l) :
    Set.range (typeATwoMonomial u a b) =
      {w | ∃ l m n, l + n ≤ m ∧ w = quantumDividedPower u a l * quantumDividedPower u b m *
          quantumDividedPower u a n} ∪
        {w | ∃ l m n, l + n ≤ m ∧ w = quantumDividedPower u b l * quantumDividedPower u a m *
          quantumDividedPower u b n} := by
  ext w
  constructor
  · rintro ⟨⟨x, y, z⟩, rfl⟩
    rcases le_or_gt x z with hxz | hxz
    · exact Or.inl ⟨x, y + z, y, by omega, typeATwoMonomial_of_le u a b hxz⟩
    · exact Or.inr ⟨y, x + y, z, by omega, typeATwoMonomial_of_lt u a b hxz⟩
  · rintro (⟨l, m, n, hm, rfl⟩ | ⟨l, m, n, hm, rfl⟩)
    · refine ⟨(l, n, m - n), ?_⟩
      rw [typeATwoMonomial_of_le u a b (by omega), Nat.add_sub_cancel' (by omega)]
    · refine ⟨(m - l, l, n), ?_⟩
      rcases hm.eq_or_lt with rfl | hm
      · rw [Nat.add_sub_cancel_left, typeATwoMonomial_of_le u a b le_rfl, add_comm l n, h]
      · rw [typeATwoMonomial_of_lt u a b (by omega), Nat.sub_add_cancel (by omega)]

/-- **The triangular expansion.** If `b a = u a b + t`, `t a = u⁻¹ a t` and `b t = u⁻¹ t b`, and
the quantum factorials of `x + y` and `y + z` are not zero, then the product at `(x, y, z)` is
`a^(x) t^(y) b^(z)` plus a combination of the `a^(x') t^(y') b^(z')` with `y' < y`. -/
theorem typeATwoMonomial_sub_mem_span (hba : b * a = u • (a * b) + t)
    (hta : t * a = u⁻¹ • (a * t)) (hbt : b * t = u⁻¹ • (t * b)) {x y z : ℕ}
    (hxy : quantumFactorial u (x + y) ≠ 0) (hyz : quantumFactorial u (y + z) ≠ 0) :
    typeATwoMonomial u a b (x, y, z) - quantumDividedPower u a x * quantumDividedPower u t y *
        quantumDividedPower u b z ∈
      span K ((fun p : ℕ × ℕ × ℕ => quantumDividedPower u a p.1 * quantumDividedPower u t p.2.1 *
        quantumDividedPower u b p.2.2) '' {p | p.2.1 < y}) := by
  rcases le_or_gt x z with h | h
  · rw [typeATwoMonomial_of_le u a b h,
      quantumDividedPower_mul_mul_eq_sum_right_of_mul_eq_smul_mul_add_of_le hba hta hbt
        (Nat.le_add_right y z) hyz hxy, sum_range_succ]
    simp only [Nat.sub_self, mul_zero, pow_zero, add_zero, quantumBinomial_self, mul_one, one_smul,
      Nat.add_sub_cancel_left, add_sub_cancel_right]
    exact sum_mem fun k hk => smul_mem _ _
      (subset_span ⟨(x + (y - k), k, y + z - k), mem_range.1 hk, rfl⟩)
  · rw [typeATwoMonomial_of_lt u a b h,
      quantumDividedPower_mul_mul_eq_sum_left_of_mul_eq_smul_mul_add_of_le hba hta hbt
        (Nat.le_add_left y x) hxy (add_comm y z ▸ hyz), sum_range_succ]
    simp only [Nat.sub_self, mul_zero, pow_zero, add_zero, quantumBinomial_self, mul_one, one_smul,
      Nat.add_sub_cancel_right, add_sub_cancel_right]
    exact sum_mem fun k hk => smul_mem _ _
      (subset_span ⟨(x + y - k, k, z + (y - k)), mem_range.1 hk, rfl⟩)

end TauCeti
