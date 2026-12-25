/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre.TypeATwo.Basis
public import TauCeti.QuantumGroups.QuantumInteger.TypeATwoMonomial

import TauCeti.LinearAlgebra.Basis.OfTriangular
import TauCeti.LinearAlgebra.LinearIndependent.Unitriangular

/-!
# The monomial basis of the half quantum algebra in type `A₂`

Let `D` be a Cartan datum and `i`, `j` indices with `aᵢⱼ = aⱼᵢ = -1`, and let `qᵢ` be generic. The
products of divided powers

`θᵢ^(l) θⱼ^(m) θᵢ^(n)` and `θⱼ^(l) θᵢ^(m) θⱼ^(n)`, with `m ≥ l + n`,

in the half quantum algebra are linearly independent, where the two products for `m = l + n` that
are equal are counted once. If `i` and `j` are the only indices, they are a basis.

The products are indexed by triples as in `TauCeti.typeATwoMonomial`. The proof uses the triangular
expansion in the basis `θᵢ^x t^y θⱼ^z`, where `t = θⱼ θᵢ - qᵢ⁻¹ θᵢ θⱼ`.

## Main results

In each of these `aᵢⱼ = aⱼᵢ = -1`.

* `TauCeti.linearIndependent_typeATwoMonomial_halfGenerator`: if `qᵢ` is generic, the products are
  linearly independent.
* `TauCeti.span_range_typeATwoMonomial_halfGenerator`: if `qᵢ` is generic and there are no other
  indices, the products span.
* `TauCeti.range_typeATwoMonomial_halfGenerator`: the products are those of the two families.
* `TauCeti.quantumDividedPower_halfGenerator_mul_mul_eq_iff`: if `qᵢ` is generic, the two families
  meet exactly in the products with `m = l + n`.

## References

* G. Lusztig, *Canonical bases arising from quantized enveloping algebras*, J. Amer. Math. Soc. 3
  (1990), 447-498.
* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), Example 12.2.
-/

public section

namespace TauCeti

open Submodule

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq I]
  {D : CartanDatum I X Y} {q : K} {i j : I}

local notation "θ" => halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "qᵢ" => q ^ D.symmetrizer i
local notation "t" => θ j * θ i - (qᵢ)⁻¹ • (θ i * θ j)

private theorem linearIndependent_dividedPower (hij : D.cartan i j = -1)
    (hq : IsGenericQuantumParameter qᵢ) :
    LinearIndependent K fun p : ℕ × ℕ × ℕ => quantumDividedPower (qᵢ)⁻¹ (θ i) p.1 *
      quantumDividedPower (qᵢ)⁻¹ t p.2.1 * quantumDividedPower (qᵢ)⁻¹ (θ j) p.2.2 := by
  have hf (n : ℕ) := inv_ne_zero (quantumFactorial_ne_zero hq.inv n)
  convert (linearIndependent_halfGenerator_of_cartan_eq_neg_one hij hq).units_smul fun p =>
    Units.mk0 _ (mul_ne_zero (mul_ne_zero (hf p.1) (hf p.2.1)) (hf p.2.2)) using 2 with p
  simp only [quantumDividedPower_def, smul_mul_smul_comm, Pi.smul_apply', Units.smul_mk0]

private theorem sub_mem_span (hij : D.cartan i j = -1) (hji : D.cartan j i = -1)
    (hq : IsGenericQuantumParameter qᵢ) (p : ℕ × ℕ × ℕ) :
    typeATwoMonomial (qᵢ)⁻¹ (θ i) (θ j) p - quantumDividedPower (qᵢ)⁻¹ (θ i) p.1 *
        quantumDividedPower (qᵢ)⁻¹ t p.2.1 * quantumDividedPower (qᵢ)⁻¹ (θ j) p.2.2 ∈
      span K ((fun p : ℕ × ℕ × ℕ => quantumDividedPower (qᵢ)⁻¹ (θ i) p.1 *
        quantumDividedPower (qᵢ)⁻¹ t p.2.1 * quantumDividedPower (qᵢ)⁻¹ (θ j) p.2.2) ''
          {p' | p'.2.1 < p.2.1}) :=
  typeATwoMonomial_sub_mem_span (by abel)
    (halfGenerator_sub_smul_mul hij (quantumFactorial_ne_zero hq 2)
      (by rw [inv_inv, add_comm]))
    (halfGenerator_mul_sub_smul_left hij hji (quantumFactorial_ne_zero hq 2)
      (by rw [inv_inv, add_comm]))
    (quantumFactorial_ne_zero hq.inv _) (quantumFactorial_ne_zero hq.inv _)

/-- **The products of divided powers are linearly independent.** If `aᵢⱼ = aⱼᵢ = -1` and `qᵢ` is
generic, then the elements `θᵢ^(x) θⱼ^(y + z) θᵢ^(y)`, `x ≤ z`, and `θⱼ^(y) θᵢ^(x + y) θⱼ^(z)`,
`z < x`, of the half quantum algebra are linearly independent. The other indices of `D` are
arbitrary. -/
theorem linearIndependent_typeATwoMonomial_halfGenerator (hij : D.cartan i j = -1)
    (hji : D.cartan j i = -1) (hq : IsGenericQuantumParameter qᵢ) :
    LinearIndependent K (typeATwoMonomial qᵢ (θ i) (θ j)) := by
  let : Preorder (ℕ × ℕ × ℕ) := Preorder.lift fun p => p.2.1
  rw [← typeATwoMonomial_inv]
  exact (linearIndependent_dividedPower hij hq).of_eq_add_mem_span_image_Iio fun p =>
    ⟨_, sub_mem_span hij hji hq p, (add_sub_cancel _ _).symm⟩

/-- **The products of divided powers span.** If `aᵢⱼ = aⱼᵢ = -1`, there are no indices besides `i`
and `j`, and `qᵢ` is generic, then the elements `θᵢ^(x) θⱼ^(y + z) θᵢ^(y)`, `x ≤ z`, and
`θⱼ^(y) θᵢ^(x + y) θⱼ^(z)`, `z < x`, span the half quantum algebra. -/
theorem span_range_typeATwoMonomial_halfGenerator (hij : D.cartan i j = -1)
    (hji : D.cartan j i = -1) (hI : ∀ k, k = i ∨ k = j) (hq : IsGenericQuantumParameter qᵢ) :
    span K (Set.range (typeATwoMonomial qᵢ (θ i) (θ j))) = ⊤ := by
  have hf := quantumFactorial_ne_zero hq.inv
  have hs : ⊤ ≤ span K (Set.range fun p : ℕ × ℕ × ℕ => quantumDividedPower (qᵢ)⁻¹ (θ i) p.1 *
      quantumDividedPower (qᵢ)⁻¹ t p.2.1 * quantumDividedPower (qᵢ)⁻¹ (θ j) p.2.2) := by
    rw [← span_halfGenerator_typeATwo hij hji hI (quantumFactorial_ne_zero hq 2), span_le]
    rintro _ ⟨p, rfl⟩
    have h := smul_mem _ (quantumFactorial (qᵢ)⁻¹ p.1 * quantumFactorial (qᵢ)⁻¹ p.2.1 *
      quantumFactorial (qᵢ)⁻¹ p.2.2) (subset_span (R := K) (Set.mem_range_self
        (f := fun p : ℕ × ℕ × ℕ => quantumDividedPower (qᵢ)⁻¹ (θ i) p.1 *
          quantumDividedPower (qᵢ)⁻¹ t p.2.1 * quantumDividedPower (qᵢ)⁻¹ (θ j) p.2.2) p))
    simpa only [SetLike.mem_coe, ← smul_mul_smul_comm,
      quantumFactorial_smul_quantumDividedPower (hf _)] using h
  rw [← typeATwoMonomial_inv]
  refine (_root_.Module.Basis.mk (linearIndependent_dividedPower hij hq)
    hs).span_range_eq_top_of_sub_smul_mem_span_image_apply_lt (fun p : ℕ × ℕ × ℕ => p.2.1)
    (fun _ => isUnit_one) fun p => ?_
  rw [one_smul, _root_.Module.Basis.coe_mk]
  exact sub_mem_span hij hji hq p

/-- **The two families.** If `aᵢⱼ = aⱼᵢ = -1`, then the products at the triples `(x, y, z)` are the
`θᵢ^(l) θⱼ^(m) θᵢ^(n)` and the `θⱼ^(l) θᵢ^(m) θⱼ^(n)` with `l + n ≤ m`. This holds for all `q`. -/
theorem range_typeATwoMonomial_halfGenerator (hij : D.cartan i j = -1) (hji : D.cartan j i = -1) :
    Set.range (typeATwoMonomial qᵢ (θ i) (θ j)) =
      {w | ∃ l m n, l + n ≤ m ∧ w = quantumDividedPower qᵢ (θ i) l *
          quantumDividedPower qᵢ (θ j) m * quantumDividedPower qᵢ (θ i) n} ∪
        {w | ∃ l m n, l + n ≤ m ∧ w = quantumDividedPower qᵢ (θ j) l *
          quantumDividedPower qᵢ (θ i) m * quantumDividedPower qᵢ (θ j) n} :=
  range_typeATwoMonomial (quantumDividedPower_halfGenerator_mul_mul hij hji)

/-- **The two families meet exactly in the boundary products.** Suppose `aᵢⱼ = aⱼᵢ = -1`, `qᵢ` is
generic, `l + n ≤ m` and `l' + n' ≤ m'`. Then `θᵢ^(l) θⱼ^(m) θᵢ^(n) = θⱼ^(l') θᵢ^(m') θⱼ^(n')` if
and only if `m = l + n`, `l' = n`, `m' = l + n` and `n' = l`. -/
theorem quantumDividedPower_halfGenerator_mul_mul_eq_iff (hij : D.cartan i j = -1)
    (hji : D.cartan j i = -1) (hq : IsGenericQuantumParameter qᵢ) {l m n l' m' n' : ℕ}
    (h : l + n ≤ m) (h' : l' + n' ≤ m') :
    quantumDividedPower qᵢ (θ i) l * quantumDividedPower qᵢ (θ j) m *
          quantumDividedPower qᵢ (θ i) n =
        quantumDividedPower qᵢ (θ j) l' * quantumDividedPower qᵢ (θ i) m' *
          quantumDividedPower qᵢ (θ j) n' ↔
      m = l + n ∧ l' = n ∧ m' = l + n ∧ n' = l := by
  have hinj := (linearIndependent_typeATwoMonomial_halfGenerator hij hji hq).injective
  have h1 := typeATwoMonomial_of_le qᵢ (θ i) (θ j) (x := l) (y := n) (z := m - n) (by omega)
  rw [Nat.add_sub_cancel' (by omega)] at h1
  constructor
  · intro he
    rcases h'.eq_or_lt with h2 | h2
    · have hb := quantumDividedPower_halfGenerator_mul_mul (q := q) hij hji n' l'
      rw [← h2, add_comm l' n', ← hb] at he
      have h3 := typeATwoMonomial_of_le qᵢ (θ i) (θ j) (x := n') (y := l') (z := n') le_rfl
      rw [add_comm l' n'] at h3
      have := hinj (h1.trans (he.trans h3.symm))
      simp only [Prod.mk.injEq] at this
      omega
    · have h3 := typeATwoMonomial_of_lt qᵢ (θ i) (θ j) (x := m' - l') (y := l') (z := n') (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h3
      have := hinj (h1.trans (he.trans h3.symm))
      simp only [Prod.mk.injEq] at this
      omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact quantumDividedPower_halfGenerator_mul_mul hij hji _ _

end TauCeti
