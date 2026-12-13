/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.PrimitivePolynomial.Basic
public import TauCeti.RingTheory.Polynomial.Order
import TauCeti.RingTheory.AdjoinRoot.Card
import TauCeti.RingTheory.Finite.Order

/-!
# Primitive polynomials and maximal order

Over a finite field with `q` elements, primitivity is equivalent to monicity, a nonzero
constant term and order `q ^ f.natDegree - 1`. At this order the powers of the quotient root
cover every nonzero residue class, so the quotient is a field.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., 1997, Theorem 3.16, p. 89.
-/

public section

namespace Polynomial

variable {K : Type*} [Field K] {f : K[X]}

/-- A polynomial over a finite field of size `q` is primitive precisely when it is monic,
its constant coefficient is nonzero, and its order is `q ^ f.natDegree - 1`.
These conditions already imply irreducibility. -/
theorem isPrimitivePolynomial_iff_order_eq [Finite K] :
    f.IsPrimitivePolynomial ↔
      f.Monic ∧ f.coeff 0 ≠ 0 ∧ f.order = Nat.card K ^ f.natDegree - 1 := by
  refine ⟨fun hf ↦ ⟨hf.monic, hf.coeff_zero_ne_zero, ?_⟩, fun ⟨hf, _, ho⟩ ↦ ?_⟩
  · rw [order_eq_orderOf_root]
    exact (isPrimitivePolynomial_iff.mp hf).2.2
  refine isPrimitivePolynomial_iff.mpr
    ⟨hf, AdjoinRoot.isField_iff_irreducible.mp ?_, (order_eq_orderOf_root f).symm.trans ho⟩
  apply TauCeti.isField_of_orderOf_add_one_eq_natCard (x := AdjoinRoot.root f)
  rw [← order_eq_orderOf_root, ho, AdjoinRoot.natCard_eq_pow_natDegree_of_monic hf]
  exact Nat.sub_add_cancel (pow_pos Nat.card_pos _)

end Polynomial
