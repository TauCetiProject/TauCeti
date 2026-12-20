/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Coinvariant.Basic
public import TauCeti.Algebra.NilHecke.Symmetries
public import TauCeti.RingTheory.MvPolynomial.Demazure.Coinvariant

/-!
# Adjointness on nilHecke coinvariants

The Poincaré pairing on polynomial coinvariants intertwines the nilHecke action with
horizontal diagram reflection. In particular dots and crossings are self-adjoint. This
allows transposition of maps between restrictions of coinvariant modules, exchanging
simple heads and simple socles.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 and Proposition 3.11.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial PolynomialCoinvariant MulOpposite

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Crossings are self-adjoint for the Poincaré pairing on coinvariants. -/
theorem longestDemazure_crossingDemazure_mul (r : Fin (n - 1))
    (p q : PolynomialCoinvariant R (Fin n)) :
    PolynomialCoinvariant.longestDemazure R n (crossingDemazure r p * q) =
      PolynomialCoinvariant.longestDemazure R n (p * crossingDemazure r q) := by
  obtain ⟨p, rfl⟩ := mk_surjective p
  obtain ⟨q, rfl⟩ := mk_surjective q
  simpa only [crossingDemazure_def, PolynomialCoinvariant.demazure_mk, ← map_mul,
    longestDemazure_mk, BraidGroup.mk_eq_strand,
    BraidGroup.mk_eq_strandSucc] using congrArg constantCoeff
      (demazurePerm_revPerm_demazure_mul (R := R) r p q)

/-- **Adjointness of the nilHecke action.** Horizontal reflection gives the adjoint of an
operator for the perfect Poincaré pairing on polynomial coinvariants. -/
theorem longestDemazure_smul_mul (a : NilHeckeAlgebra R n)
    (p q : PolynomialCoinvariant R (Fin n)) :
    PolynomialCoinvariant.longestDemazure R n ((a • p) * q) =
      PolynomialCoinvariant.longestDemazure R n (p * (unop (reverseOpEquiv R n a) • q)) := by
  have ha : a ∈ Algebra.adjoin R (Set.range (x (R := R) (n := n)) ∪ Set.range d) := by
    rw [adjoin_range_x_union_range_d]
    exact Algebra.mem_top
  induction ha using Algebra.adjoin_induction generalizing p q with
  | mem a ha =>
    rcases ha with ⟨i, rfl⟩ | ⟨r, rfl⟩
    · simp [smul_eq_coinvariantRepresentation, mul_assoc, mul_left_comm]
    · simpa only [reverseOpEquiv_d, unop_op, smul_eq_coinvariantRepresentation,
        coinvariantRepresentation_d] using longestDemazure_crossingDemazure_mul r p q
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc]
  | add a b _ _ ha hb =>
    simp only [add_smul, add_mul, mul_add, map_add, MulOpposite.unop_add, ha, hb]
  | mul a b _ _ ha hb => simp only [mul_smul, ha, hb, map_mul, unop_mul]

end TauCeti.NilHeckeAlgebra
