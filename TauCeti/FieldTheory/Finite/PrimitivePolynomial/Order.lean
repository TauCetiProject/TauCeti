/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.PrimitivePolynomial
public import TauCeti.RingTheory.Polynomial.Order
import TauCeti.RingTheory.Finite.Order

/-!
# Primitive polynomials and maximal order

A monic polynomial over a finite field is primitive if and only if its order is one less
than the size of the quotient ring. Equivalently, in an extension of the same degree,
it is the minimal polynomial of a generator of the multiplicative group.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., 1997, Definition 3.15 and
  Theorem 3.16, p. 89.
-/

public section

namespace Polynomial

variable {K : Type*} [Field K] {f : K[X]}

/-- A polynomial over a finite field is primitive precisely when it is monic and has
the largest possible order in its degree. This already implies irreducibility. -/
theorem isPrimitivePolynomial_iff_order_eq [Finite K] :
    f.IsPrimitivePolynomial ↔ f.Monic ∧ f.order = Nat.card K ^ f.natDegree - 1 := by
  rw [isPrimitivePolynomial_iff, order_eq_orderOf_root]
  refine and_congr_right fun hf ↦ ⟨And.right, fun ho ↦ ⟨?_, ho⟩⟩
  rw [← AdjoinRoot.isField_iff_irreducible]
  apply isField_of_orderOf_add_one_eq_natCard (x := AdjoinRoot.root f)
  rw [ho, Nat.sub_add_cancel (pow_pos Nat.card_pos _),
    Nat.card_congr (AdjoinRoot.powerBasis' hf).basis.equivFun.toEquiv, Nat.card_fun,
    Nat.card_fin, AdjoinRoot.powerBasis'_dim]

/-- In an extension of degree equal to the polynomial's degree, primitivity is equivalent
to being the minimal polynomial of a generator of the multiplicative group. -/
theorem isPrimitivePolynomial_iff_exists_minpoly_eq (L : Type*) [Field L] [Algebra K L]
    [Finite L] (h : Module.finrank K L = f.natDegree) :
    f.IsPrimitivePolynomial ↔ ∃ x : L, orderOf x = Nat.card L - 1 ∧ minpoly K x = f := by
  have : Finite K := Finite.of_injective (algebraMap K L) (algebraMap K L).injective
  have : FiniteDimensional K L := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := K)]
  constructor
  · intro hf
    obtain ⟨x, hx⟩ := hf.irreducible.exists_aeval_eq_zero_of_natDegree_dvd_finrank
      (L := L) (h ▸ dvd_rfl)
    refine ⟨x, ?_, (minpoly.eq_of_irreducible_of_monic hf.irreducible hx hf.monic).symm⟩
    rw [h, ((isPrimitivePolynomial_iff_orderOf_eq hx).mp hf).2.2]
  · rintro ⟨x, hx, rfl⟩
    exact (isPrimitivePolynomial_minpoly hx).1

end Polynomial
